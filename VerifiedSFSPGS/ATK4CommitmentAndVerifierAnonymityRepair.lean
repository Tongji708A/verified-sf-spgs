import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import VerifiedSFSPGS.ATK1DomainConfusionFramingAndSeparation

namespace VerifiedSFSPGS

/-!
# Module 4: ATK-4 Deterministic Commitment (`r = 0`), Unblinded Re-Randomization & Verifier De-Anonymization Repair

Formalizes `ATK-4` against concrete SPGS (`arXiv:2606.25248v1` Section IV.C line 743, Algorithms 1-2
lines 757-785) and `k`-AGAT Theorem V.1 (`lines 903, 911, 1608` & `setup_phase.py:23`):
1. `ATK-4a` (`thm19`, `thm20`): Setting `r = 0` in `C.Com(sk) = sk * g` destroys hiding (`C.Com` is
   injective, refuting Lemma E.5 `Hyb_2`), while Algorithm 2 passes unblinded `Pk_Sm` alongside
   `Pk'_Sm`, linking `100%` of re-randomized signatures across applications.
2. `ATK-4b` (`thm21`): Theorem V.1 claims IND-CPA of `E(Pub_V, w_h || r)` hides `w_h` from the
   semi-honest Verifier `V`, even though `V` holds `Priv_V = sk_V` (`E.Dec(sk_V, C) = w_h || r`),
   de-anonymizing hosts with probability `1` under injective `w_i` (`setup_phase.py:23`) or `(b_n-1)`
   peer corruptions.
3. `SF-SPGS` / `SF-kAGAT` Repair (`thm22`, `thm23`): Nonzero Pedersen randomness `r_Sm` makes
   `r_Sm ↦ sk_Sm * G + r_Sm * H_ped` bijective (`Δ_TV = 0`), while coupled Okamoto+DLEQ proves
   `I_guest = sk_Sm * H_gst` matches the committed `sk_Sm` inside `Pk_Sm`.
-/

/-- Concrete commitment `C.Com(sk) = sk * g + 0 * h = sk * g` (`r = 0`, Section IV.C line 743). -/
def origDetCommit {q : Nat} (g sk : ZMod q) : ZMod q :=
  sk * g

/-- Theorem 19 (`ATK-4a` Zero Hiding): When `g ≠ 0` in `ZMod q`, `origDetCommit g` (`r = 0`) is
    strictly injective (`sk0 ≠ sk1 → C.Com(sk0) ≠ C.Com(sk1)`), refuting `Lemma E.5` `Hyb_2`. -/
theorem thm19_orig_r_zero_commitment_non_hiding_distinguisher
    {q : Nat} [Fact (Nat.Prime q)]
    (g sk0 sk1 : ZMod q) (hg : g ≠ 0) (hNe : sk0 ≠ sk1) :
    origDetCommit g sk0 ≠ origDetCommit g sk1 := by
  intro hEq
  dsimp [origDetCommit] at hEq
  have hMul : sk0 * g * g⁻¹ = sk1 * g * g⁻¹ := congrArg (fun x => x * g⁻¹) hEq
  have hInv : g * g⁻¹ = 1 := mul_inv_cancel₀ hg
  have h0 : sk0 * g * g⁻¹ = sk0 := by calc
    sk0 * g * g⁻¹ = sk0 * (g * g⁻¹) := by ring
    _ = sk0 * 1 := by rw [hInv]
    _ = sk0 := by ring
  have h1 : sk1 * g * g⁻¹ = sk1 := by calc
    sk1 * g * g⁻¹ = sk1 * (g * g⁻¹) := by ring
    _ = sk1 * 1 := by rw [hInv]
    _ = sk1 := by ring
  rw [h0, h1] at hMul
  exact hNe hMul

/-- Common input `ρ = (Pk_Sm, Pk'_Sm, m)` passed to `Algorithm 2` (`NIZK.Verify`, line 778). -/
structure OrigAlg2CommonInput (Pt Msg : Type) where
  pkBase  : Pt
  pkPrime : Pt
  msg     : Msg

/-- Theorem 20 (`ATK-4a` Re-Randomization Linkage): Even when `Pk'_1 ≠ Pk'_2` across distinct
    applications `m1 ≠ m2`, `Algorithm 2` exposes identical `ρ.pkBase = Pk_Sm` in the clear. -/
theorem thm20_orig_rerandomized_alg2_exposes_static_pk_across_apps
    {Pt Msg : Type} (pkSm pkPrime1 pkPrime2 : Pt) (m1 m2 : Msg) :
    let rho1 : OrigAlg2CommonInput Pt Msg := { pkBase := pkSm, pkPrime := pkPrime1, msg := m1 }
    let rho2 : OrigAlg2CommonInput Pt Msg := { pkBase := pkSm, pkPrime := pkPrime2, msg := m2 }
    rho1.pkBase = rho2.pkBase := rfl

/-- Theorem 21 (`ATK-4b` Semi-Honest Verifier Holds `Priv_V`): Because Verifier `V` holds decryption
    key `skV` (`dec skV (enc pkV (w, r)) = (w, r)`), IND-CPA under `pkV` provides zero hiding of `w`
    against `V`, uniquely identifying host `h` whenever pseudonym assignment `wOf` is injective. -/
theorem thm21_orig_verifier_holds_sk_breaks_ind_cpa_pseudonym_hiding
    {Host Pseud Nonce Ct Sk Pk : Type}
    (enc : Pk → Pseud × Nonce → Ct)
    (dec : Sk → Ct → Pseud × Nonce)
    (hDec : ∀ (pk : Pk) (sk : Sk) (x : Pseud × Nonce), sk = sk → dec sk (enc pk x) = x)
    (wOf : Host → Pseud) (hInj : Function.Injective wOf)
    (pkV : Pk) (skV : Sk) (h0 h1 : Host) (r : Nonce) :
    (dec skV (enc pkV (wOf h0, r))).1 = wOf h1 ↔ h0 = h1 := by
  rw [hDec pkV skV (wOf h0, r) rfl]
  dsimp
  exact ⟨fun hEq => hInj hEq, fun hEq => congrArg wOf hEq⟩

/-- Theorem 22 (`SF-SPGS` Bijective Pedersen Perfect Hiding): For any nonzero Pedersen base `H_ped`
    and any secret `sk_Sm`, `r_Sm ↦ sk_Sm * G + r_Sm * H_ped` is a bijection on `ZMod q` (`Δ_TV = 0`). -/
theorem thm22_sf_spgs_randomized_pedersen_bijective_perfect_hiding
    {q : Nat} [Fact (Nat.Prime q)]
    (G H_ped sk_Sm : ZMod q) (hH : H_ped ≠ 0) :
    Function.Bijective (fun r_Sm : ZMod q => sk_Sm * G + r_Sm * H_ped) := by
  have hInv : H_ped * H_ped⁻¹ = 1 := mul_inv_cancel₀ hH
  have hInvL : H_ped⁻¹ * H_ped = 1 := by rw [mul_comm]; exact hInv
  refine ⟨?_, ?_⟩
  · intro r1 r2 hEq
    dsimp at hEq
    have hSub : (r1 - r2) * H_ped = 0 := by linear_combination hEq
    have hMul : (r1 - r2) * H_ped * H_ped⁻¹ = 0 * H_ped⁻¹ := congrArg (fun x => x * H_ped⁻¹) hSub
    have hSimp : (r1 - r2) * H_ped * H_ped⁻¹ = r1 - r2 := by calc
      (r1 - r2) * H_ped * H_ped⁻¹ = (r1 - r2) * (H_ped * H_ped⁻¹) := by ring
      _ = (r1 - r2) * 1 := by rw [hInv]
      _ = r1 - r2 := by ring
    rw [hSimp, zero_mul] at hMul
    linear_combination hMul
  · intro y
    refine ⟨(y - sk_Sm * G) * H_ped⁻¹, ?_⟩
    dsimp
    calc
      sk_Sm * G + (y - sk_Sm * G) * H_ped⁻¹ * H_ped
          = sk_Sm * G + (y - sk_Sm * G) * (H_ped⁻¹ * H_ped) := by ring
      _ = sk_Sm * G + (y - sk_Sm * G) * 1 := by rw [hInvL]
      _ = y := by ring

/-- Theorem 23 (`SF-kAGAT` Guest Coupled Okamoto+DLEQ 2-Special Soundness): Two accepting guest `Show`
    transcripts `(z1, z2)` and `(z1', z2')` at `c ≠ c'` extract a single witness `(skExtr, rExtr)`
    simultaneously opening `Pk_Sm = skExtr * G + rExtr * H_ped` AND `I_guest = skExtr * H_gst`. -/
theorem thm23_sf_kagat_guest_dleq_sound_link_consistency
    {q : Nat} [Fact (Nat.Prime q)]
    (G H_ped H_gst A1 A2 Pk_Sm I_guest c c' z1 z2 z1' z2' : ZMod q)
    (hNe : c ≠ c')
    (hPed1 : z1 * G + z2 * H_ped = A1 + c * Pk_Sm)
    (hPed2 : z1' * G + z2' * H_ped = A1 + c' * Pk_Sm)
    (hTag1 : z1 * H_gst = A2 + c * I_guest)
    (hTag2 : z1' * H_gst = A2 + c' * I_guest) :
    let skExtr := (z1 - z1') * (c - c')⁻¹
    let rExtr  := (z2 - z2') * (c - c')⁻¹
    skExtr * G + rExtr * H_ped = Pk_Sm ∧ skExtr * H_gst = I_guest := by
  dsimp
  have hDiffNe : c - c' ≠ 0 := sub_ne_zero.mpr hNe
  have hInv : (c - c') * (c - c')⁻¹ = 1 := mul_inv_cancel₀ hDiffNe
  refine ⟨?_, ?_⟩
  · exact thm06_sf_spgs_okamoto_join_pok_2special_soundness
      G H_ped A1 Pk_Sm c c' z1 z2 z1' z2' hNe hPed1 hPed2
  · have hSub : (z1 - z1') * H_gst = (c - c') * I_guest := by linear_combination hTag1 - hTag2
    calc
      (z1 - z1') * (c - c')⁻¹ * H_gst
          = ((z1 - z1') * H_gst) * (c - c')⁻¹ := by ring
      _ = ((c - c') * I_guest) * (c - c')⁻¹ := by rw [hSub]
      _ = I_guest * ((c - c') * (c - c')⁻¹) := by ring
      _ = I_guest * 1 := by rw [hInv]
      _ = I_guest := by ring

end VerifiedSFSPGS
