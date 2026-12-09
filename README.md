# [Preliminary Work] `verified-sf-spgs`: A Preliminary Analysis of Sponsored Group Signatures (`SPGS` and `k-AGAT`) and a Candidate Pairing-Free Repair

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, threat-model interpretations, and benchmark figures remain subject to revision; the C11 baseline is a local `secp256k1` structural simulation rather than an execution of the original pairing-based artifact, and the Lean 4.31.0 files verify simplified algebraic and finite-record lemmas rather than the full cryptographic protocol. Corrections from the original authors and the community are welcome via GitHub issues.

> [!NOTE]
> **Preliminary Work, `"AS IS"` Disclaimer & Original Authors' Rights Notice**
> 1. **Preliminary Academic Research (`"AS IS"`)**: This repository archives an unreviewed preliminary working draft ([`paper/main.pdf`](paper/main.pdf)), standalone 256-bit `secp256k1` C11 simulation and benchmark code ([`experiments/sf_spgs_eval.c`](experiments/sf_spgs_eval.c)), and 28 zero-`sorry` Lean 4.31.0 supporting algebraic lemmas ([`VerifiedSFSPGS/`](VerifiedSFSPGS/)). All materials are provided strictly **"AS IS"**, without warranty of any kind, solely for non-commercial academic discussion.
> 2. **Original Authors' Rights**: All intellectual property, authorship, and academic credit for **SPGS** and **k-AGAT** (*Sponsored Group Signature and its Application to Privacy-preserving Guest Access in Smart Environments*, `arXiv:2606.25248v1`, and the companion repository `shwdsun/GuestOnBoarding`) belong exclusively to their original authors (**Sepideh Avizheh, Reihaneh Safavi-Naini, and Shiwei Sun**).

---

## Overview

This repository accompanies our revised preliminary note examining the **Sponsored Group Signature (`SPGS`)** scheme, its **$k$-times Anonymous Guest Access Token (`k-AGAT`)** application (`arXiv:2606.25248v1`), and the companion Python prototype (`shwdsun/GuestOnBoarding`). Following an internal second review of our initial December 2026 draft, we separated three confirmed specification or prototype issues from seven narrower proof-sketch, model-alignment, or benchmark-scaffolding observations, withdrew one refuted claim (`ATK-2b`), and documented the linear $O(N)$ token-size and verification-time trade-off of our candidate pairing-free `secp256k1` construction (`SF-SPGS` / `SF-kAGAT`).

---

## Claim Status After Second Review

| Claim | Status after second review | True scope |
| :--- | :--- | :--- |
| **`ATK-1a`** | **`CONFIRMED`** | **Generic `SPGS` specification & Appendix E `Hyb_4` reduction (`Section IV-A`, `Appendix E Lemma E.2`):** `Join^{Sm}` Round 2 and `Sign^{Sp}` invoke the same unprefixed `GS.Sign(m, param_{Sp})` call. In `Exp^{Non-Frame}_{SPGS}`, one `SignHU(Sp, Pk*, param_{Sp})` query lets an adversary who chose `sk*` produce valid `Sm` signatures on arbitrary messages `m*` opening to an honest zero-sponsorship sponsor, invalidating the `Hyb_4` reduction to `GS` non-frameability. |
| **`ATK-1b`** | **`OVERSTATED` (narrowed)** | **Formal game-bookkeeping artifact on fixed key bytes `Pk_{Sm}`:** Stripping `sigma` from a public `Sm` signature `(sigma, Pk_{Sm}, pi)` passes `Verify^{Sp}(Pk_{Sm}, sigma)` outside `Q_{Sign}` (noting an omitted case in `Lemma E.2(i)`), because `sigma` *is* the enrollment certificate on `Pk_{Sm}`. It signs only the guest public key that the sponsor intentionally endorsed, not an attacker-chosen command or privilege escalation. |
| **`ATK-1c`** | **`OVERSTATED` (narrowed)** | **Out-of-game trust relaxation:** `Join^{Sm}` Round 2 lacks a proof of knowledge of `sk_{Sm}` and a domain prefix, so a deviating joiner could submit arbitrary bytes as `Pk_{Sm}`. However, `Exp^{Non-Frame}_{SPGS}` excludes malicious joins (`AddCU`), and the original authors explicitly assume mutual host–guest trust in cryptographic execution (`Sections IV` and `V-A`). |
| **`ATK-2a`** | **`OVERSTATED` (narrowed)** | **Model-vs.-instantiation tension (not a leakage of `\gamma`):** `Section IV` requires non-frameability under `CorrM()` with user-only private keys, whereas `Section IV-C` instantiates `GS` with static `BBS04` whose centralized keygen outputs all host keys `gsk[0..n-1]`. As the original authors explicitly disclosed (`Section V-D` and `setup_phase.py`), the server retains `gsk[0..n-1]` while `Section V-A` assumes a trusted token authority. Static `BBS04` `gmsk` contains only opener keys `(xi1, xi2)` and does not contain `\gamma`. |
| **`ATK-2b`** | **`REFUTED` (withdrawn)** | **Withdrawn:** Our initial draft claimed `CorrM()` leaks `BBS04` trapdoor `\gamma` in `setup_phase.py` to mint untraceable phantom credentials (`Open = perp`). In reality, both static `BBS04` and Charm's `ShortSig.keygen` discard `\gamma` during setup, preserving full traceability under $q$-SDH; our earlier C11 test had injected a rogue certificate into a custom dynamic ring struct. |
| **`ATK-3a`** | **`CONFIRMED`** | **Formal specification gap in `Appendix F` `k-AGAT`:** Although `Sections I` and `V-B` state in prose that the host signs token content `m` including the guest public key, `Appendix F`'s formal `AGAT.Issue` takes `m` prior to `Join^{Sm}` without appending `Pk_{Sm}`, and neither `Section V-B` nor `Appendix F`'s `AGAT.Verify` checks that `Pk_{Sm}` inside `sigma'` matches any key bound to `sigma`. An enrolled guest of host `H_2` can attach a fresh `Sm` signature to an observed token from host `H_1`, passing `AGAT.Verify` with `Open^{Sm}(sigma') = H_2 != H_1 = Open^{Sp}(sigma)`. |
| **`ATK-3b`** | **`OVERSTATED` (narrowed)** | **Pseudocode deduplication omission:** `Appendix F` `AGAT.Verify` stores `(w', r', T')` upon decryption without writing an explicit duplicate-rejection check before incrementing `NToken[w']`. Under a literal reading, repeated presentations advance `NToken[w']`; our earlier `1000/1000` figure merely iterated a local C counter without deduplication. |
| **`ATK-3c`** | **`CONFIRMED`** | **Prototype implementation bug in `schnorr_zkp.py` (absent from the paper's Algorithms 1–2):** Unlike `Algorithms 1–2` in `Section IV-C` of the paper—which hash `(A, B, Pk_{Sm}, Pk'_{Sm}, m)`—`secure_iot_onboarding/schemes/schnorr_zkp.py` defines `prove()` and `verify(proof)` with no message parameter and hashes only `(G, pk, pk_prime, A, B)`, allowing cross-request proof reuse within that Python module. |
| **`ATK-3d`** | **`OVERSTATED` (narrowed)** | **Cost-benchmark scaffolding omissions:** `analysis/privacy_enhanced_scheme/onboarding_phase.py` signs `PASS_GRANTED` under `if is_valid_sig:` before `zkp.verify(pi)`, ignores `is_valid_zkp`, and tracks no quota counter (`ec_elgamel.py` also uses `rstrip(b'\0')`, and `setup_phase.py` has `[secret]*n` marked `# additive shares (placeholder)`). Because the authors' README documents `analysis/` as cost-measurement code rather than a stateful server, calling this an empirical rate-limit bypass was overstated. |
| **`ATK-4a`** | **`OVERSTATED` (narrowed)** | **Commitment-hiding proof assumption mismatch:** `Section IV-C` sets `r = 0` in `C.Com(x) = g^x h^r` "for simplicity," which is deterministic and fails the commitment-hiding hypothesis invoked in `Appendix E Lemma E.5` (`Hyb_2`). However, `Exp^{SmPriv-b}_{SPGS}` is not broken because `sk_{Sm_b}` is uniform and hidden from the adversary, `r = 0` never exposes hosts, and guest-signature linkability via `Pk_{Sm}` is an explicit design goal documented by the original authors. |
| **`ATK-4b`** | **`OVERSTATED` (narrowed)** | **Proof-sketch IND-CPA contradiction & deterministic prototype pseudonyms:** `Theorem V.1`'s proof sketch (clause iii) erroneously invokes IND-CPA of `E.Enc(Pub_V, w_h || r)` against verifier `V` who holds `Priv_V`, and `setup_phase.py` computes deterministic `w_i = H(str(i))` rather than random pseudonyms. However, verifier decryption of `w_h` is an intentional design choice in `Section V-B` and `Appendix F` with an explicitly stated `1/b_n` batch-anonymity bound. |

---

## Actual Scope of the C11 Harness and Lean 4.31.0 Files

### 1. Local C11 `secp256k1` Harness (`experiments/sf_spgs_eval.c`)

- **What it actually runs:** Standalone C11 implementation of 256-bit `secp256k1` field/group arithmetic, SHA-256, and our candidate pairing-free construction `SF-SPGS` / `SF-kAGAT` (`Clang 22.1.0 -O3 -std=c11 -Wall -Wextra -Werror`).
- **Baseline limitation:** The harness does **not** run Charm-Crypto, PBC pairings, `MNT224` static `BBS04`, or the Python scripts in `GuestOnBoarding`. For the 1,000-trial comparative checks (`N = 16` hosts, quota `k = 5`), it models the generic `SPGS` / `k-AGAT` composition using a local `secp256k1` unprefixed traceable ring-certificate substitute (`orig_gs_*`) to exercise group-signature-independent composition logic (`ATK-1a` and `ATK-3a`) and reimplements the message-omitted challenge hash equation from `schnorr_zkp.py` (`ATK-3c`).
- **Asymptotic trade-off of candidate `SF-SPGS` / `SF-kAGAT`:** Replacing pairing-based `BBS04` with a public host registry `U_reg[1..N]` (`32 B` opener key `x_op`, zero server-stored host signing keys), randomized Pedersen guest commitments `Pk_{Sm} = sk_{Sm} G + r_{Sm} H_{ped}`, and 4-relation AOS ring proofs with slot-indexed quota tags `T_{host} = u_h B_{slot}` (`s in {0..k-1}`) removes pairings and eliminates server-retained host keys, **at the cost of linear $O(N)$ issued token size and $O(N)$ issue/verify latency**:

| Registered Hosts $N$ | Host `Issue` (`4`-rel. AOS) | Guest `Show` (`129 B` proof) | Verifier `Check` (`0` pairings) | Opener `Open` (`ElGamal`) | Issued Host Ring Token Size |
| :---: | :---: | :---: | :---: | :---: | :---: |
| **`N = 16`** | `7.755 ms` | `0.266 ms` | `7.950 ms` | `0.060 ms` | `1,260 B` |
| **`N = 32`** | `15.363 ms` | `0.266 ms` | `15.486 ms` | `0.060 ms` | `2,284 B` |
| **`N = 64`** | `30.426 ms` | `0.262 ms` | `30.589 ms` | `0.060 ms` | `4,332 B` |
| **`N = 100`** | `47.543 ms` | `0.263 ms` | `47.675 ms` | `0.062 ms` | `6,636 B` |

*(Note: `Guest Show` `129 B` is the incremental coupled Okamoto–DLEQ presentation proof `(I_guest, c, z1, z2)`, analogous to the `230 B` guest NIZK + re-randomized key in Table II of `arXiv:2606.25248v1`; a full guest presentation also carries the `236 + 64 N` byte issued ring token, compared with `1,605 B` JSON in the original $O(1)$ pairing-based prototype. Likewise, the original paper's `14,438 B` server setup figure includes Charm-serialized public keys, verifier keys, VRF keys, and 100 host keys, whereas `3,332 B` in `SF-kAGAT` at `N = 100` counts raw compressed binary bytes for `x_op` plus 100 host public keys.)*

### 2. Lean 4.31.0 Algebraic & Finite-Model Lemmas (`VerifiedSFSPGS/`)

All 28 theorems across the five Lean 4.31.0 files compile with zero `sorry` and zero custom axioms (`VerifiedSFSPGS/Audit/Axioms.lean`), **but they verify simplified algebraic identities and abstract finite-record models, not the full cryptographic protocol, elliptic-curve pairings, random-oracle reductions, or Python source code**:

- **`ATK1DomainConfusionFramingAndSeparation.lean` (`thm01`–`thm06`):** Abstract `(sign, verify, openId)` record/list checks where `zkProof` is modeled as a `Bool` (`thm01`–`thm04`), `UInt8` list-head prefix inequality (`thm05`), and 2-point linear witness extraction in `ZMod q` (`thm06`). *(Historical note: `thm03` and `thm04` correspond to the narrowed `ATK-1b` and `ATK-1c` observations.)*
- **`ATK2CorrMBBSCollapseAndKeylessRegistryRepair.lean` (`thm07`–`thm12`):** Scalar-field inversion identities `(gamma + x) * (gamma + x)⁻¹ = 1` in `ZMod q` (`thm07`–`thm08`), abstract `mint`/`reg` membership (`thm09`), and linear `ZMod q` opening consistency `E_2 - x_op * E_1 = U_reg j` (`thm10`–`thm12`). *(Historical note: `thm07`–`thm09` take a hypothetical leaked `gamma`/`isk` parameter as an explicit premise and do **not** apply to static `BBS04` where `\gamma` is discarded during setup; `ATK-2b` was withdrawn.)*
- **`ATK3KAGATGraftingAndQuotaBypassRepair.lean` (`thm13`–`thm18`):** Boolean record conjunction for `Open^{Sm} != Open^{Sp}` (`thm13`), bounded counter iteration without deduplication (`thm14`), invariance of a challenge function that ignores `_reqMsg` (`thm15`), conditional branch evaluation (`thm16`), `SfAgatPayload` struct inequality (`thm17`), and `Finset.card_image_le` over `Fin k` (`thm18`). *(Historical note: `thm14` and `thm16` correspond to the narrowed `ATK-3b` and `ATK-3d` observations.)*
- **`ATK4CommitmentAndVerifierAnonymityRepair.lean` (`thm19`–`thm23`):** Injectivity of `sk ↦ sk * g` in `ZMod q` (`thm19`), record field projection `rho1.pkBase = rho2.pkBase` (`thm20`), decryption composition with an injective map `wOf` (`thm21`), bijectivity of `r_Sm ↦ sk_Sm * G + r_Sm * H_ped` on `ZMod q` (`thm22`), and coupled 2-point linear extraction in `ZMod q` (`thm23`). *(Historical note: `thm19`–`thm21` correspond to the narrowed `ATK-4a` and `ATK-4b` observations; guest linkability in `thm20` and verifier decryption in `thm21` are intentional design features in the original paper.)*
- **`SFSPGSProtocolComplete.lean` (`thm24`–`thm28`):** List-length check for trailing-zero stripping (`thm24`), constant-share projection (`thm25`), integer byte-count inequalities (`thm26`), linear polynomial monotonicity (`thm27`), and the conjunction of `thm05`, `thm12`, `thm18`, and `thm22` (`thm28`).

---

## Revision Note (Changes from Initial December 2026 Draft)

1. **Retitled and recalibrated tone:** Replaced sensational phrasing ("complete breaks," "collapse," "refute all four claims") with calm, accurate descriptions of the surviving and narrowed observations.
2. **Withdrew `ATK-2b`:** Removed the claim that `CorrM()` leaks `BBS04` trapdoor `\gamma` in static `BBS04` / `setup_phase.py` to mint untraceable phantom tokens, and removed the corresponding custom rogue-ring C11 test.
3. **Narrowed `ATK-1b`, `ATK-1c`, `ATK-2a`, `ATK-3b`, `ATK-3d`, `ATK-4a`, and `ATK-4b`:** Scoped each item to game-bookkeeping, out-of-model trust relaxation, model-vs.-instantiation tension, pseudocode/proof-sketch gaps, or cost-benchmark stubs, explicitly crediting design choices and disclosures made by Avizheh, Safavi-Naini, and Sun.
4. **Fixed citations, construction alignment, and C11 / Lean scope:** Removed non-existent citations ("Algorithm 3," `\mathsf{SponKeys}`, Shamir sharing of `w_h`), corrected security-game labels, aligned `paper/main.tex` Section IV directly with `experiments/sf_spgs_eval.c`, reported the $O(N)$ ring token trade-off (`6,636 B` and `47.7 ms` verify at `N = 100`), and documented the exact simplified algebraic scope of the 28 Lean 4.31.0 theorems (retaining existing theorem identifiers so CI remains unbroken).

---

## Repository Structure

```text
verified-sf-spgs/
├── VerifiedSFSPGS.lean                                             # Root Lean 4.31.0 library import
├── VerifiedSFSPGS/
│   ├── ATK1DomainConfusionFramingAndSeparation.lean                # thm01-thm06: prefix separation & 2-point linear extraction
│   ├── ATK2CorrMBBSCollapseAndKeylessRegistryRepair.lean           # thm07-thm12: ZMod q identities & linear escrow consistency
│   ├── ATK3KAGATGraftingAndQuotaBypassRepair.lean                  # thm13-thm18: payload binding & Fin k cardinality
│   ├── ATK4CommitmentAndVerifierAnonymityRepair.lean               # thm19-thm23: Pedersen bijectivity & coupled linear extraction
│   ├── SFSPGSProtocolComplete.lean                                 # thm24-thm28: helper checks & combined algebraic summary
│   └── Audit/Axioms.lean                                           # #print axioms zero-sorry check across all 28 theorems
├── paper/
│   ├── main.pdf                                                    # Revised IEEEtran preliminary working paper
│   ├── main.tex                                                    # LaTeX manuscript source
│   ├── refs.bib                                                    # Bibliography
│   └── figures/fig_spgs_evaluation.pdf                             # 3-panel C11 simulation & trade-off figure
└── experiments/
    ├── sf_spgs_eval.c                                              # Standalone C11 secp256k1 simulation & benchmark harness
    ├── build_c11.bat                                               # Portable Clang -O3 -std=c11 build script
    ├── benchmark_results.json                                      # Raw JSON simulation & benchmark results
    └── plot_spgs_figures.py                                        # Figure generator
```

---

## Author & Contact

- **Hao Xu** — College of Electronic and Information Engineering, Tongji University (`hxu@tongji.edu.cn`)
