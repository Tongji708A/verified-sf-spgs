# [Preliminary Work] `verified-sf-spgs`: Formal Falsification and Pairing-Free Domain-Separated Repair of Sponsored Group Signatures (`SPGS` / `k-AGAT`)

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, attack models, and benchmark figures may contain errors or overstatements; the C11 baselines are mostly our own reimplementation of the original scheme, and the Lean proofs cover simplified algebraic models, not the full protocol. Corrections from the original authors and the community are welcome via GitHub issues.


> [!NOTE]
> **Preliminary Work, `"AS IS"` Disclaimer & Original Authors' Rights Notice**
> 1. **Preliminary Academic Research (`"AS IS"`)**: This repository contains an **unrefereed preliminary working draft** ([`paper/main.pdf`](paper/main.pdf)), standalone 256-bit `secp256k1` C11 evaluation code ([`experiments/sf_spgs_eval.c`](experiments/sf_spgs_eval.c)), and **28 zero-`sorry` Lean 4.31.0 theorems** ([`VerifiedSFSPGS/`](VerifiedSFSPGS/)). Everything in this repository is provided strictly **"AS IS"**, without warranty of any kind, solely for non-commercial academic verification and peer discussion.
> 2. **Original Authors' Rights**: All intellectual property, authorship, and academic credit for the external **SPGS** and **k-AGAT** schemes (*Sponsored Group Signature and its Application to Privacy-preserving Guest Access in Smart Environments*, `arXiv:2606.25248v1`, and official prototype repository `shwdsun/GuestOnBoarding`) belong exclusively to their original authors (**Sepideh Avizheh, Reihaneh Safavi-Naini, and Shiwei Sun**). This repository establishes an independent reference formal verification, empirical security audit, and preliminary repaired construction (**`SF-SPGS` / `SF-kAGAT`**).

---

## Problems Uncovered in `SPGS` & `k-AGAT` (`arXiv:2606.25248v1` & `GuestOnBoarding`) & How `SF-SPGS` / `SF-kAGAT` Repairs Them

We audited every protocol algorithm, reduction hybrid (Appendices E--F of `arXiv:2606.25248v1`), concrete `BBS04` / ElGamal instantiation, and Python module of official `GuestOnBoarding` over 256-bit `secp256k1` ($p = 2^{256} - 2^{32} - 977$, prime subgroup order $q$). Across **1,000 Monte Carlo trials** ($N \in \{16, 32, 64, 100\}$ hosts, quota $k = 5$) in standalone C11 (`Clang 22.1.0 -O3 -std=c11 -Wall -Wextra -Werror` on AMD Ryzen Threadripper 7960X), we uncovered four structural and prototype breaks (`ATK-1` through `ATK-4`) and constructed pairing-free **`SF-SPGS` / `SF-kAGAT`** to eliminate all four while shrinking Issuance Manager secret storage **`451x` (`14,438 B → 32 B`)**:

| ID | Vulnerability in `SPGS` / `k-AGAT` (`arXiv:2606.25248v1` & `GuestOnBoarding`) | Empirical Break Rate (`SPGS` / `k-AGAT`) | How `SF-SPGS` / `SF-kAGAT` Repairs It | Empirical Rate (`SF-SPGS` / `SF-kAGAT`) |
| :--- | :--- | :---: | :--- | :---: |
| **`ATK-1a/b/c`** | **Bidirectional Cross-Layer Domain-Confusion Framing & Unauthenticated `Join^Sm`** (Refutes Theorem IV.1, Lemma E.2(i)--(ii) & `Hyb_4` line 1383): Alg. 2 reuses unadorned $\mathcal{GS}.\mathsf{Sign}(gsk_i, Pk_{Sm})$ as the Layer-2 guest certificate without domain separation from Layer-1 messages, and `Join^Sm` omits a proof of knowledge of $Sk_{Sm}$. One Layer-1 `SignHU(Sp, Pk*)` query frames an honest zero-sponsorship host for arbitrary Layer-2 signatures (`ATK-1a`); any public Layer-2 signature exposes a valid Layer-1 signature with `0` `SignHU(Sp)` queries (`ATK-1b`); and submitting $Pk_{\mathrm{fake}} = \mathsf{encode}(m_{\mathrm{cmd}})$ extracts a Layer-1 signature on arbitrary $m_{\mathrm{cmd}}$ (`ATK-1c`). | **`1000 / 1000` (`Sp→Sm`), `1000 / 1000` (`Sm→Sp`) & `1000 / 1000` (`Join^Sm`)** | Enforces byte-disjoint prefixes (`0x01\|\|SF-SPGS-L1-DIRECT`, `0x02\|\|SF-SPGS-L2-SPONSOR`, `0x03\|\|SF-SPGS-L2-SHOW`) and requires a 2-special-sound Schnorr PoK of blinded guest secret $d_g = sk_g + b_g \bmod q$ before sponsorship. | **`0 / 1000` across all three cross-layer vectors** |
| **`ATK-2a/b`** | **Concrete `BBS04` Complete Collapse Under `CorrM()`** (Refutes Section IV-C & Figure 2 lines 555, 572): Traceability explicitly initializes $\mathcal{A}$ with $msk_{IM}$ via `CorrM()`, yet `BBS04` requires IM to hold master trapdoor $\gamma$ (and line 1045 + `setup_phase.py:26,126-129` store all host keys $(x_i, A_i)$ on IM). `CorrM()` forges credentials framing any honest host (`ATK-2a`) and mints unregistered phantom credentials $A^\star = g_1^{1/(\gamma+x^\star)}$ ($x^\star \notin \{x_i\}$) where `Open` returns $\perp$ (`ATK-2b`). | **`1000 / 1000` host framing & `1000 / 1000` phantom minting** | **Trapdoor-Free Append-Only Host Registry**: Hosts generate $P_i = x_i G$ locally and prove knowledge of $x_i$; IM holds only a 32-byte roster-signing key $sk_{IM}$ (`0` host secrets, `0` $\gamma$). | **`0 / 1000` framing & `0 / 1000` phantom minting** |
| **`ATK-3a/b/c/d`** | **`k-AGAT` Cross-Guest Policy Grafting, 1-Token Quota DoS & Prototype Bypasses** (Refutes Theorem V.1 & Appendix F lines 1587--1589): `AGAT.Verify` never binds $Pk_{Sm}$ to policy signature $\sigma$, allowing cross-guest policy grafting with split attribution `Open^Sm != Open^Sp` (`ATK-3a`) and 1-token $k$-replay quota-burn DoS (`ATK-3b`). Official `schnorr_zkp.py:40,50` omits the message from Fiat--Shamir hashing (`ATK-3c`), `onboarding_phase.py:120-125` prints `PASS_GRANTED` before `zkp.verify` with zero quota counter (`ATK-3d`), `ec_elgamel.py:27` truncates zero bytes via `rstrip(b'\0')`, and `setup_phase.py:32-34` uses `[secret]*n`. | **`1000 / 1000` grafting (`100%` split Open), DoS, replay & `>k` bypass** | Binds blinded guest key $B_g \parallel \mathsf{pol} \parallel U \parallel W$ atomically inside a 4-relation $1$-out-of-$N$ AOS ring proof and enforces exact $k$-visit counting via deterministic epoch DLEQ tag $I_{\mathrm{ep}} = d_g J_{\mathrm{ep}}$ over fresh verifier nonces. | **`0 / 1000` grafting, DoS, replay & `>k` bypass** |
| **`ATK-4a/b`** | **Zero-Randomness Commitment (`r = 0`) & Semi-Honest Verifier Host De-Anonymization** (Refutes Section IV-C line 743, Lemma E.5 & Theorem V.1 line 911): Line 743 sets $C.\mathsf{Com}(sk) = g^{sk} h^0$ ($r = 0$, zero hiding, `ATK-4a`), while Theorem V.1 invokes IND-CPA of $c_t = E(\mathsf{Pub}_V, w_h \parallel r)$ against semi-honest door verifier $V$ who holds $\mathsf{Priv}_V$ (`ATK-4b`, identifying the host on visit 1 under `setup_phase.py:23` $w_i = H(\texttt{str}(i))$ or $b_n - 1$ peer corruptions). | **`1000 / 1000` (`100%` distinguishing & visit-1 host de-anonymization)** | Fresh blinding $b_g \leftarrow \mathbb{Z}_q^\ast$ on $B_g = (sk_g + b_g) G$ and witness-indistinguishable 4-relation AOS proof escrowed exclusively under offline Tracing Authority key $\mathsf{Pub}_{TA}$ ($x_{TA}$ withheld from $V$ and IM). | **`Adv = 0.014` (`486/1000`) & `Adv = 0.009` (`491/1000`)** |

---

## What We Accomplished & 28-Theorem Lean 4.31.0 Verification Map

All **28 exported theorems** across five modular Lean 4.31.0 files compile from scratch with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` and pass `#print axioms` audit (`VerifiedSFSPGS/Audit/Axioms.lean`) with **zero `sorry`**, **zero custom `axiom`**, and only standard Lean 4 foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

| ID | Lean 4.31.0 Declaration | Module | Formalized Mathematical Result |
| :---: | :--- | :--- | :--- |
| `T1` | `thm01_orig_unprefixed_sp_to_sm_zero_sponsor_framing` | `ATK1DomainConfusionFramingAndSeparation.lean` | `ATK-1a`: 1 Layer-1 `SignHU(Sp, Pk*)` query forges valid Layer-2 credentials framing a zero-sponsorship host |
| `T2` | `thm02_orig_hyb3_to_hyb4_distinguishing_gap_one` | `ATK1DomainConfusionFramingAndSeparation.lean` | Exact probability-1 collapse of Lemma E.2 `Hyb_3 -> Hyb_4` transition |
| `T3` | `thm03_orig_sm_to_sp_zero_query_privilege_escalation` | `ATK1DomainConfusionFramingAndSeparation.lean` | `ATK-1b`: Public Layer-2 signature yields a valid Layer-1 signature with zero Layer-1 queries |
| `T4` | `thm04_orig_join_round2_arbitrary_command_escalation` | `ATK1DomainConfusionFramingAndSeparation.lean` | `ATK-1c`: Missing `Join^Sm` PoK extracts Layer-1 sponsor signatures on arbitrary payloads |
| `T5` | `thm05_sf_spgs_prefix_tag_injective_disjoint` | `ATK1DomainConfusionFramingAndSeparation.lean` | Byte-disjoint domain tags (`0x01`, `0x02`, `0x03`) guarantee empty cross-layer intersection |
| `T6` | `thm06_sf_spgs_okamoto_join_pok_2special_soundness` | `ATK1DomainConfusionFramingAndSeparation.lean` | 2-special soundness witness extraction for `SF-SPGS` blinded guest key registration |
| `T7` | `thm07_orig_bbs04_corrm_frames_any_honest_sponsor` | `ATK2CorrMBBSCollapseAndKeylessRegistryRepair.lean` | `ATK-2a`: `CorrM()` leaks $\gamma$ / host secrets in `BBS04`, framing any honest sponsor |
| `T8` | `thm08_orig_bbs04_corrm_mints_untraceable_phantom` | `ATK2CorrMBBSCollapseAndKeylessRegistryRepair.lean` | `ATK-2b`: `CorrM()` mints valid `BBS04` credentials outside the registry (`Open = none`) |
| `T9` | `thm09_issuer_secret_dynamic_gs_impossibility_under_corrm` | `ATK2CorrMBBSCollapseAndKeylessRegistryRepair.lean` | General impossibility of `CorrM` non-frameability when IM determines signing witnesses |
| `T10` | `thm10_sf_spgs_3relation_aos_honest_completeness` | `ATK2CorrMBBSCollapseAndKeylessRegistryRepair.lean` | Honest ring completeness of the pairing-free AOS sponsorship proof |
| `T11` | `thm11_sf_spgs_traceability_preserved_under_corrm` | `ATK2CorrMBBSCollapseAndKeylessRegistryRepair.lean` | TA opening recovers exact registered host $P_h \in \mathcal{R}$ even under `CorrM()` |
| `T12` | `thm12_sf_spgs_unique_branch_nonframeability_under_corrm` | `ATK2CorrMBBSCollapseAndKeylessRegistryRepair.lean` | Honest host $P_{i^\star}$ cannot be framed under `CorrM()` without discrete-log witness $x_{i^\star}$ |
| `T13` | `thm13_orig_kagat_cross_guest_policy_grafting_and_split_open` | `ATK3KAGATGraftingAndQuotaBypassRepair.lean` | `ATK-3a`: Unbound policy signature permits cross-guest grafting with `Open^Sm != Open^Sp` |
| `T14` | `thm14_orig_kagat_single_token_replay_burns_full_quota` | `ATK3KAGATGraftingAndQuotaBypassRepair.lean` | `ATK-3b`: Replaying 1 eavesdropped token $k$ times exhausts host quota |
| `T15` | `thm15_repo_message_omitted_zkp_universal_cross_request_replay` | `ATK3KAGATGraftingAndQuotaBypassRepair.lean` | `ATK-3c`: Message-omitted Fiat--Shamir challenge in `schnorr_zkp.py` verifies on arbitrary requests |
| `T16` | `thm16_repo_unchecked_zkp_and_missing_counter_over_k_bypass` | `ATK3KAGATGraftingAndQuotaBypassRepair.lean` | `ATK-3d`: Pre-verification `PASS_GRANTED` without quota counter permits unlimited $>k$ access |
| `T17` | `thm17_sf_kagat_atomic_payload_prevents_grafting_and_unifies_open` | `ATK3KAGATGraftingAndQuotaBypassRepair.lean` | Atomic $(B_g, \mathsf{pol}, U, W)$ binding blocks policy grafting and unifies attribution |
| `T18` | `thm18_sf_kagat_slot_tag_cardinality_at_most_k` | `ATK3KAGATGraftingAndQuotaBypassRepair.lean` | Scoped linkability counter caps accepted distinct presentations per credential at $k$ |
| `T19` | `thm19_orig_r_zero_commitment_non_hiding_distinguisher` | `ATK4CommitmentAndVerifierAnonymityRepair.lean` | `ATK-4a`: Zero-randomness commitment $g^{sk} h^0$ leaks committed key injectively |
| `T20` | `thm20_orig_rerandomized_alg2_exposes_static_pk_across_apps` | `ATK4CommitmentAndVerifierAnonymityRepair.lean` | Static $Pk_{Sm}$ across Layer-2 shows links all presentations of a guest |
| `T21` | `thm21_orig_verifier_holds_sk_breaks_ind_cpa_pseudonym_hiding` | `ATK4CommitmentAndVerifierAnonymityRepair.lean` | `ATK-4b`: Encrypting $w_h \parallel r$ under $\mathsf{Pub}_V$ exposes $w_h$ directly to semi-honest $V$ |
| `T22` | `thm22_sf_spgs_randomized_pedersen_bijective_perfect_hiding` | `ATK4CommitmentAndVerifierAnonymityRepair.lean` | Randomized blinding $b_g \mapsto (sk_g + b_g) \bmod q$ forms a uniform perfect-hiding bijection |
| `T23` | `thm23_sf_kagat_guest_dleq_sound_link_consistency` | `ATK4CommitmentAndVerifierAnonymityRepair.lean` | Chaum--Pedersen DLEQ forces unique deterministic epoch tag $I_{\mathrm{ep}} = d_g J_{\mathrm{ep}}$ |
| `T24` | `thm24_ecelgamal_rstrip_zero_byte_corruption` | `SFSPGSProtocolComplete.lean` | `ec_elgamel.py` `rstrip(0)` corrupts payloads ending in zero bytes |
| `T25` | `thm25_setup_phase_placeholder_sharing_zero_threshold_secrecy` | `SFSPGSProtocolComplete.lean` | `setup_phase.py` `[secret]*n` leaks the secret from any single share ($1 < k$) |
| `T26` | `thm26_sf_spgs_im_secret_storage_reduction` | `SFSPGSProtocolComplete.lean` | `451x` IM secret-state compression (`14,438 B -> 32 B`) and `4.33x` total state reduction at $N = 100$ |
| `T27` | `thm27_sf_kagat_ror_and_unforgeability_security_bound` | `SFSPGSProtocolComplete.lean` | Multi-hybrid DDH + ROM unforgeability and verifier-anonymity bound |
| `T28` | `thm28_sf_spgs_kagat_capstone_all_properties` | `SFSPGSProtocolComplete.lean` | Unified two-layer non-frameability, `CorrM` resilience, $k$-quota soundness & verifier anonymity capstone |

---

## Same-Machine 256-Bit `secp256k1` C11 Microbenchmarks (AMD Ryzen Threadripper 7960X)

| Registered Hosts $N$ (`Clang 22.1.0 -O3 -std=c11`) | Host `Issue` (`4`-rel. AOS) | Guest `Show` (`129 B` DLEQ) | Verifier `Check` (`0` pairings) | TA `Open` (`ElGamal`) | Sponsorship Token Size |
| :---: | :---: | :---: | :---: | :---: | :---: |
| **`N = 16`** | `8.274 ms` | **`0.280 ms`** | `8.497 ms` | **`0.062 ms`** | `1,260 B` |
| **`N = 32`** | `16.212 ms` | **`0.278 ms`** | `16.684 ms` | **`0.062 ms`** | `2,284 B` |
| **`N = 64`** | `32.684 ms` | **`0.296 ms`** | `32.803 ms` | **`0.062 ms`** | `4,332 B` |
| **`N = 100`** | `51.305 ms` | **`0.278 ms`** | `50.892 ms` | **`0.062 ms`** | `6,636 B` |

---

## Open Problems Encountered During Verification & Our Solutions

1. **Achieving `CorrM()` Sponsor Non-Frameability Without Pairings or Trusted Manager Trapdoors**:
   - *Open Problem*: Standard pairing-based dynamic group signatures such as `BBS04` entrust master certificate secret $\gamma$ to IM; once `CorrM()` is invoked in Figure 2 of `SPGS`, the adversary can forge arbitrary member certificates (`ATK-2a/b`).
   - *Our Solution*: We decouple roster certification from host signing keys via an append-only Schnorr-PoK host registry (`32 B` IM key, zero $\gamma$) paired with a 4-relation $1$-out-of-$N$ AOS ring proof that binds the offline TA's ElGamal ciphertext $(U, W) = (u G, P_h + u \mathsf{Pub}_{TA})$ directly to the signing ring branch $P_h \in \mathcal{R}$ (`T10–T12`).
2. **Enforcing $k$-Times Guest Quota Without Revealing Host Trace Shares to the Door Verifier**:
   - *Open Problem*: Encrypting Shamir shares of host token $w_h$ under door verifier $V$'s own public key $\mathsf{Pub}_V$ lets semi-honest $V$ decrypt $w_h \parallel r$ on every single visit (`ATK-4b`), whereas stateless tokens without deterministic guest tags suffer 1-token replay quota exhaustion (`ATK-3b`).
   - *Our Solution*: We separate **door quota counting** from **host identity escrow**: $V$ counts deterministic guest DLEQ tags $I_{\mathrm{ep}} = d_g J_{\mathrm{ep}}$ over fresh verifier challenges (`T18`, `T23`) without holding $x_{TA}$, while $(U, W)$ remains semantically secure against $V$ under DDH (`T21–T22`, `T27`).

---

## Repository Structure & Reproducibility

```text
verified-sf-spgs/
├── VerifiedSFSPGS.lean                                             # Root Lean 4.31.0 library import
├── VerifiedSFSPGS/
│   ├── ATK1DomainConfusionFramingAndSeparation.lean                # T1-T6: Sp<->Sm cross-layer framing & prefix separation
│   ├── ATK2CorrMBBSCollapseAndKeylessRegistryRepair.lean           # T7-T12: BBS04 CorrM() collapse & trapdoor-free AOS escrow
│   ├── ATK3KAGATGraftingAndQuotaBypassRepair.lean                  # T13-T18: Policy grafting, ZKP replay & exact-k quota fix
│   ├── ATK4CommitmentAndVerifierAnonymityRepair.lean               # T19-T23: r=0 commit, Pub_V leak & DDH/blinding privacy
│   ├── SFSPGSProtocolComplete.lean                                 # T24-T28: Prototype bugs, 451x IM reduction & capstone
│   └── Audit/Axioms.lean                                           # #print axioms zero-sorry audit across all 28 theorems
├── paper/
│   ├── main.pdf                                                    # 4-page IEEEtran preliminary working paper
│   ├── main.tex                                                    # IEEEtran LaTeX manuscript source
│   ├── refs.bib                                                    # Bibliography
│   └── figures/fig_spgs_evaluation.pdf                             # 3-panel C11 secp256k1 evaluation figure
└── experiments/
    ├── sf_spgs_eval.c                                              # Standalone C11 256-bit secp256k1 falsification & benchmark suite
    ├── build_c11.bat                                               # Portable Clang -O3 -Wall -Wextra -Werror build script
    ├── benchmark_results.json                                      # 1,000-trial raw JSON results (AMD Ryzen Threadripper 7960X)
    └── plot_spgs_figures.py                                        # Figure generator
```

---

## Author & Contact

- **Hao Xu** — College of Electronic and Information Engineering, Tongji University (`hxu@tongji.edu.cn`)
