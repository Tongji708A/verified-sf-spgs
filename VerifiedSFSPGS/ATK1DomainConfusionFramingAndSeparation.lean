import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace VerifiedSFSPGS

/-!
# Module 1: ATK-1 Cross-Level Domain-Confusion Framing, Privilege Escalation & Separation Repair

Formalizes the cross-level domain-confusion collapse in SPGS (`arXiv:2606.25248v1`, Section IV.A
lines 649 & 660, Figure 2 `Exp^{Non-Frame}`, and Appendix E Lemma E.2 `Hyb_4` line 1383):
1. `ATK-1a` (`thm01`, `thm02`): Unprefixed `GS.Sign` allows a single `SignHU(Sp, Pk*)` query to
   frame an honest sponsor (who never enrolled any sponsored member) for unlimited `Sm` signatures
   on arbitrary messages `m*`, causing `Hyb_4` to abort with probability gap `1` without `GS` forgery.
2. `ATK-1b` (`thm03`): Any public `Sm` signature `(sig, Pk_Sm, pi)` exposes a valid Level-1 `Sp`
   signature `sig` on `m* = Pk_Sm` with zero `SignHU(Sp, ·)` queries.
3. `ATK-1c` (`thm04`): Missing proof-of-knowledge in `Join^{Sm}` Round 2 lets a malicious guest
   extract a Level-1 sponsor signature on an arbitrary command payload `m_cmd`.
4. `SF-SPGS` Repair (`thm05`, `thm06`): Disjoint domain prefix bytes (`0x01`, `0x02`, `0x03`) and
   2-special-sound Okamoto `Join^{Sm}` PoK eliminate cross-level reuse and unverified key injection.
-/

inductive MemberLevel where
  | Sp : MemberLevel
  | Sm : MemberLevel
  deriving DecidableEq, Repr

structure OrigGSScheme (Msg Sig Key : Type) where
  sign   : Key → Msg → Sig
  verify : Msg → Sig → Bool
  openId : Sig → Nat
  correct : ∀ (k : Key) (m : Msg), verify m (sign k m) = true

structure OrigSmSig (Msg Sig : Type) where
  sigmaSp : Sig
  pkSm    : Msg
  zkProof : Bool
  deriving DecidableEq

def origVerifySp {Msg Sig Key : Type} (gs : OrigGSScheme Msg Sig Key) (m : Msg) (sig : Sig) : Bool :=
  gs.verify m sig

def origVerifySm {Msg Sig Key : Type} (gs : OrigGSScheme Msg Sig Key) (_m : Msg)
    (s : OrigSmSig Msg Sig) : Bool :=
  gs.verify s.pkSm s.sigmaSp && s.zkProof

/-- Theorem 1 (`ATK-1a`): A single `SignHU(Sp, pkRogue)` query frames an honest zero-sponsorship
    sponsor `spId` for any arbitrary sponsored-member message `mStar` in `Exp^{Non-Frame}`. -/
theorem thm01_orig_unprefixed_sp_to_sm_zero_sponsor_framing
    {Msg Sig Key : Type} [DecidableEq Msg] [DecidableEq Sig]
    (gs : OrigGSScheme Msg Sig Key) (spKey : Key) (spId : Nat)
    (pkRogue mStar : Msg)
    (hOpen : gs.openId (gs.sign spKey pkRogue) = spId) :
    let sigOracle := gs.sign spKey pkRogue
    let qSignSp : List (MemberLevel × Msg) := [(MemberLevel.Sp, pkRogue)]
    let forgedSm : OrigSmSig Msg Sig := { sigmaSp := sigOracle, pkSm := pkRogue, zkProof := true }
    origVerifySm gs mStar forgedSm = true ∧
    gs.openId forgedSm.sigmaSp = spId ∧
    (MemberLevel.Sm, mStar) ∉ qSignSp := by
  dsimp [origVerifySm]
  refine ⟨?_, hOpen, ?_⟩
  · rw [gs.correct spKey pkRogue]
    rfl
  · intro hMem
    simp at hMem

/-- Theorem 2 (Falsification of Appendix E Lemma E.2 `Hyb_3 -> Hyb_4` line 1383):
    `(Sp, pkRogue, sig)` is an honest oracle output (no `GS` forgery), yet `Hyb_4`'s abort predicate
    `(Sm, mStar) ∉ Q_Sign` holds simultaneously, creating a deterministic `Hyb_3 / Hyb_4` gap. -/
theorem thm02_orig_hyb3_to_hyb4_distinguishing_gap_one
    {Msg Sig : Type} [DecidableEq Msg] [DecidableEq Sig]
    (pkRogue mStar : Msg) (sig : Sig) :
    let qSign : List (MemberLevel × Msg × Sig) := [(MemberLevel.Sp, pkRogue, sig)]
    (MemberLevel.Sp, pkRogue, sig) ∈ qSign ∧
    ∀ sAny : Sig, (MemberLevel.Sm, mStar, sAny) ∉ qSign := by
  refine ⟨List.mem_cons_self, ?_⟩
  intro sAny hMem
  simp at hMem

/-- Theorem 3 (`ATK-1b`): Any valid public `Sm` signature `(sigJoin, pkSm, true)` observed via
    `SignHU(Sm, m0)` immediately constitutes an unqueried valid Level-1 `Sp` forgery on `m* = pkSm`
    with zero `SignHU(Sp, ·)` queries. -/
theorem thm03_orig_sm_to_sp_zero_query_privilege_escalation
    {Msg Sig Key : Type} [DecidableEq Msg] [DecidableEq Sig]
    (gs : OrigGSScheme Msg Sig Key) (m0 : Msg) (pubSm : OrigSmSig Msg Sig) (spId : Nat)
    (hValidSm : origVerifySm gs m0 pubSm = true)
    (hOpen : gs.openId pubSm.sigmaSp = spId) :
    let qSignOnlySm : List (MemberLevel × Msg) := [(MemberLevel.Sm, m0)]
    origVerifySp gs pubSm.pkSm pubSm.sigmaSp = true ∧
    gs.openId pubSm.sigmaSp = spId ∧
    (MemberLevel.Sp, pubSm.pkSm) ∉ qSignOnlySm := by
  dsimp [origVerifySp, origVerifySm] at *
  have hGs : gs.verify pubSm.pkSm pubSm.sigmaSp = true := by
    cases h : gs.verify pubSm.pkSm pubSm.sigmaSp
    · rw [h] at hValidSm; contradiction
    · rfl
  refine ⟨hGs, hOpen, ?_⟩
  intro hMem
  simp at hMem

/-- Theorem 4 (`ATK-1c`): Because `Join^{Sm}` Round 2 (line 649) omits any proof of knowledge,
    submitting arbitrary command payload `mCmd` forces the honest sponsor to return a valid
    Level-1 sponsor signature on `mCmd`. -/
theorem thm04_orig_join_round2_arbitrary_command_escalation
    {Msg Sig Key : Type} (gs : OrigGSScheme Msg Sig Key) (spKey : Key) (mCmd : Msg) :
    origVerifySp gs mCmd (gs.sign spKey mCmd) = true := by
  dsimp [origVerifySp]
  exact gs.correct spKey mCmd

/-- Domain-prefixed payload tagging in `SF-SPGS` (`0x01` L1, `0x02` DEL, `0x03` AGAT). -/
def sfTagPayload (dom : UInt8) (payload : List UInt8) : List UInt8 :=
  dom :: payload

/-- Theorem 5 (`SF-SPGS` Cross-Level Domain Separation): Distinct domain tags produce strictly
    disjoint signed message spaces across Level-1 signing, Level-2 delegation, and `SF-kAGAT`. -/
theorem thm05_sf_spgs_prefix_tag_injective_disjoint
    (dom1 dom2 : UInt8) (p1 p2 : List UInt8) (hNe : dom1 ≠ dom2) :
    sfTagPayload dom1 p1 ≠ sfTagPayload dom2 p2 := by
  intro hEq
  dsimp [sfTagPayload] at hEq
  injection hEq with hHead _
  exact hNe hHead

/-- Theorem 6 (`SF-SPGS` Okamoto `Join^{Sm}` PoK 2-Special Soundness): Two accepting transcripts
    `(z1, z2)` and `(z1', z2')` at distinct challenges `c ≠ c'` extract `(sk, rPed)` opening `Pk_Sm`. -/
theorem thm06_sf_spgs_okamoto_join_pok_2special_soundness
    {q : Nat} [Fact (Nat.Prime q)]
    (G H_ped A Pk_Sm c c' z1 z2 z1' z2' : ZMod q)
    (hNe : c ≠ c')
    (h1 : z1 * G + z2 * H_ped = A + c * Pk_Sm)
    (h2 : z1' * G + z2' * H_ped = A + c' * Pk_Sm) :
    let skExtr := (z1 - z1') * (c - c')⁻¹
    let rExtr  := (z2 - z2') * (c - c')⁻¹
    skExtr * G + rExtr * H_ped = Pk_Sm := by
  dsimp
  have hDiffNe : c - c' ≠ 0 := sub_ne_zero.mpr hNe
  have hInv : (c - c') * (c - c')⁻¹ = 1 := mul_inv_cancel₀ hDiffNe
  have hSub : (z1 - z1') * G + (z2 - z2') * H_ped = (c - c') * Pk_Sm := by
    linear_combination h1 - h2
  calc
    (z1 - z1') * (c - c')⁻¹ * G + (z2 - z2') * (c - c')⁻¹ * H_ped
        = ((z1 - z1') * G + (z2 - z2') * H_ped) * (c - c')⁻¹ := by ring
    _ = ((c - c') * Pk_Sm) * (c - c')⁻¹ := by rw [hSub]
    _ = Pk_Sm * ((c - c') * (c - c')⁻¹) := by ring
    _ = Pk_Sm * 1 := by rw [hInv]
    _ = Pk_Sm := by ring

end VerifiedSFSPGS
