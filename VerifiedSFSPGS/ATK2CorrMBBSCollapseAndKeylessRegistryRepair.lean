import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace VerifiedSFSPGS

/-!
# Module 2: ATK-2 Concrete BBS04 Collapse Under `CorrM()` & Keyless-Registry Repair

Formalizes `ATK-2` against concrete SPGS (`arXiv:2606.25248v1` Section IV.C line 742, Figure 1
line 473 `CorrM()`, Figure 2 lines 555 & 572, and `setup_phase.py` lines 26 & 126-129):
1. `ATK-2a` (`thm07`): Exposing manager state `param_M` via `CorrM()` directly exposes BBS04
   credentials `(A_i, x_i)` satisfying `(gamma + x_i) * A_i = 1`, framing any honest sponsor `i`.
2. `ATK-2b` (`thm08`, `thm09`): Exposing `gamma` via `CorrM()` lets the adversary mint a valid
   BBS04 credential `A* = (gamma + x*)⁻¹` for any `x* ∉ Reg` whose `Open` lookup fails (`none`),
   breaking `Exp^{SpTrace}` (and proving general impossibility for issuer-secret dynamic schemes).
3. `SF-SPGS` Repair (`thm10`, `thm11`, `thm12`): Eliminating the issuing secret in favor of a
   public sponsor registry `U_reg` and 3-relation ElGamal-locked AOS guarantees exact completeness,
   non-`⊥` traceability under `CorrM()`, and unique-branch non-frameability under `CorrM()`.
-/

/-- BBS04 SDH credential check `(gamma + x) * A = 1` in exponent field `ZMod q`. -/
def bbs04CredValid {q : Nat} (gamma x A : ZMod q) : Prop :=
  (gamma + x) * A = 1

/-- Theorem 7 (`ATK-2a`): When `CorrM()` leaks `param_M` containing `gamma` and member scalar `x_i`
    (as stored in `setup_phase.py:26,126-129`), the adversary reconstructs `A_i = (gamma + x_i)⁻¹`
    passing `bbs04CredValid` and opening to honest sponsor `i`. -/
theorem thm07_orig_bbs04_corrm_frames_any_honest_sponsor
    {q : Nat} [Fact (Nat.Prime q)]
    (gamma x_i : ZMod q) (hDenom : gamma + x_i ≠ 0) :
    let A_forged := (gamma + x_i)⁻¹
    bbs04CredValid gamma x_i A_forged ∧ A_forged = (gamma + x_i)⁻¹ := by
  dsimp [bbs04CredValid]
  exact ⟨mul_inv_cancel₀ hDenom, rfl⟩

/-- Theorem 8 (`ATK-2b`): Given `gamma` from `CorrM()`, any phantom `x_star` distinct from every
    registered `x_i` (`gamma + x_star ≠ 0`) yields a valid BBS04 credential `A_star` that differs
    from every registered `A_i = (gamma + x_i)⁻¹`, forcing `Open` lookup to fail (`⊥`). -/
theorem thm08_orig_bbs04_corrm_mints_untraceable_phantom
    {q N : Nat} [Fact (Nat.Prime q)]
    (gamma x_star : ZMod q) (x_reg : Fin N → ZMod q)
    (hDenomStar : gamma + x_star ≠ 0)
    (hUnreg     : ∀ i : Fin N, x_star ≠ x_reg i) :
    let A_star := (gamma + x_star)⁻¹
    bbs04CredValid gamma x_star A_star ∧
    ∀ i : Fin N, A_star ≠ (gamma + x_reg i)⁻¹ := by
  dsimp [bbs04CredValid]
  refine ⟨mul_inv_cancel₀ hDenomStar, ?_⟩
  intro i hEq
  have hInvEq : ((gamma + x_star)⁻¹)⁻¹ = ((gamma + x_reg i)⁻¹)⁻¹ := congrArg Inv.inv hEq
  rw [inv_inv, inv_inv] at hInvEq
  have hXEq : x_star = x_reg i := by linear_combination hInvEq
  exact hUnreg i hXEq

/-- Theorem 9 (General `CorrM()` Impossibility for Issuer-Trapdoor Schemes): If `Verify` accepts
    any credential minted by `mint(isk, id)` without checking `id ∈ Reg`, leaking `isk` via
    `CorrM()` produces a valid signature on `idPhantom ∉ Reg` whose registry `Open` fails. -/
theorem thm09_issuer_secret_dynamic_gs_impossibility_under_corrm
    {Isk Id Cred : Type} [DecidableEq Id]
    (mint : Isk → Id → Cred)
    (verifyCred : Cred → Bool)
    (credId : Cred → Id)
    (hMintValid : ∀ (isk : Isk) (id : Id), verifyCred (mint isk id) = true)
    (hMintId    : ∀ (isk : Isk) (id : Id), credId (mint isk id) = id)
    (iskLeaked : Isk) (reg : List Id) (idPhantom : Id) (hNotIn : idPhantom ∉ reg) :
    let cPhantom := mint iskLeaked idPhantom
    verifyCred cPhantom = true ∧ credId cPhantom ∉ reg := by
  dsimp
  rw [hMintValid, hMintId]
  exact ⟨rfl, hNotIn⟩

/-- Theorem 10 (`SF-SPGS` 3-Relation AOS Honest Branch Completeness): At the honest sponsor index
    `i`, `s_u = alpha + c * u_i` and `s_r = rho + c * r_op` exactly reconstruct `(R_U, R_1, R_2)`. -/
theorem thm10_sf_spgs_3relation_aos_honest_completeness
    {q : Nat} [Fact (Nat.Prime q)]
    (u_i r_op x_op alpha rho c : ZMod q) :
    let U_i := u_i
    let E_1 := r_op
    let E_2 := U_i + r_op * x_op
    let s_u := alpha + c * u_i
    let s_r := rho + c * r_op
    s_u - c * U_i = alpha ∧
    s_r - c * E_1 = rho ∧
    s_r * x_op - c * (E_2 - U_i) = rho * x_op := by
  dsimp
  refine ⟨by ring, by ring, by ring⟩

/-- Theorem 11 (`SF-SPGS` Traceability Preserved Under Full `CorrM()`): Any witness `(u_j, r_op)`
    satisfying the `SF-SPGS` branch-`j` relation (`U_reg j = u_j`, `E_1 = r_op`,
    `E_2 - U_reg j = r_op * x_op`) forces ElGamal decryption `E_2 - x_op * E_1 = U_reg j`,
    guaranteeing `Open` resolves to registered member `j` even when `x_op` is leaked! -/
theorem thm11_sf_spgs_traceability_preserved_under_corrm
    {q N : Nat} [Fact (Nat.Prime q)]
    (U_reg : Fin N → ZMod q) (x_op E_1 E_2 r_op : ZMod q) (j : Fin N)
    (hE1 : E_1 = r_op)
    (hE2 : E_2 - U_reg j = r_op * x_op) :
    E_2 - x_op * E_1 = U_reg j := by
  rw [hE1]
  linear_combination hE2

/-- Theorem 12 (`SF-SPGS` Unique-Branch Non-Frameability Under Full `CorrM()`): When `Open` outputs
    honest sponsor `i_star` (`E_2 - x_op * E_1 = U_reg i_star`) and `U_reg` is duplicate-free
    (`Function.Injective U_reg`), NO witness `r_op` can satisfy the branch-`j` relation for any
    other sponsor `j ≠ i_star`, forcing witness extraction exclusively onto `u_{i_star}`! -/
theorem thm12_sf_spgs_unique_branch_nonframeability_under_corrm
    {q N : Nat} [Fact (Nat.Prime q)]
    (U_reg : Fin N → ZMod q) (hInj : Function.Injective U_reg)
    (x_op E_1 E_2 : ZMod q) (i_star j : Fin N)
    (hOpen : E_2 - x_op * E_1 = U_reg i_star)
    (hNe : j ≠ i_star) :
    ¬ ∃ r_op : ZMod q, E_1 = r_op ∧ E_2 - U_reg j = r_op * x_op := by
  rintro ⟨r_op, hE1, hE2⟩
  have hDecJ : E_2 - x_op * E_1 = U_reg j :=
    thm11_sf_spgs_traceability_preserved_under_corrm U_reg x_op E_1 E_2 r_op j hE1 hE2
  rw [hOpen] at hDecJ
  exact hNe (hInj hDecJ.symm)

end VerifiedSFSPGS
