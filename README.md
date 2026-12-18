# Sub-800 Logical-Qubit `secp256k1` Resource Estimates & Lean 4.35.0 Proofs

**Author:** Arif Kaan Aktaş (TEYGU Security Research, Ankara, Türkiye)  
**Preprint PDF:** [`TEYGU_secp256k1_Sub800_HighNoise_Distributed_ePrint2026.pdf`](./TEYGU_secp256k1_Sub800_HighNoise_Distributed_ePrint2026.pdf) (17 pages: 10 main pages + 7-page Appendix A)  
**Formal Proof Script:** [`TeyguSecp256k1PublicVerified.lean`](./TeyguSecp256k1PublicVerified.lean) (`22/22` theorems, `0` axioms, zero external dependencies)  
**Research Overview:** [teygu.com/en/research](https://teygu.com/en/research)

---

## Scope and Boundaries

This repository hosts the self-contained 17-page preprint PDF and the standalone, machine-checked Lean 4.35.0 verification script for full 256-bit `secp256k1` elliptic-curve discrete logarithm (`Q = [d]G`) resource accounting and post-processing.

What this artifact establishes and where its experimental boundaries lie:

- No physical quantum computer today has `797+` fault-tolerant logical qubits; we did not execute a full 256-bit quantum attack or run a geographically distributed quantum fleet.
- Logical widths, full-shot Toffoli counts, and physical qubit allocations correspond to distinct circuit configurations and hardware models (`Table 1A`, `Table 1B`, `Table 1`, and `Table 2` in the PDF). Only the `797`-qubit core and its `798`-qubit chunked layout fall below 800 logical qubits; adding a window increases width to `808` (`15-U`) or `823` (`15-F`), while the lowest gate count (`29.83M` Toffolis/shot) belongs to a separate `1,439`-qubit profile (`Stage 11`).
- Classical post-processing and multi-node coordinator benchmarks (`Table 3` and `Table 4`) ran on a single Apple M4 Pro using simulated 256-bit phase inputs; network transport and quantum execution are excluded.
- Physical superconducting hardware measurements (`65,536` shots on IBM's 156-qubit Heron r2 processor `ibm_fez`) evaluated small reversible building blocks (including the 4-gate hybrid `UMA` adder cell) and a reduced curve over `F_13`.
- The Lean 4.35.0 script proves all 22 algebraic identities, wire-by-wire register budgets, global termination potential bounds, sub-primitive Toffoli sums, exhaustive gate-level reversible cell checks (`42`-gate `5-trit -> 8-bit` compressor and `4`-gate `UMA` cell), CSS ring commutativity, combinatorial bounds, and negative error-budget thresholds with zero axioms.

---

## Summary of Audited Numbers (Full 256-Bit `secp256k1`)

| Axis | Configuration / Model | Audited Result |
| --- | --- | --- |
| Compact logical width (`15-U`) | Core / Chunked / Windowed (`w=11`) | `797` / `798` / `808` logical qubits (`1,642,265,186`/add; `39,414.46M` Toffolis/windowed shot) |
| Companion compact width (`15-F`) | Core / Chunked / Windowed (`w=17`) | `806` / `807` / `823` logical qubits (`360.95M`/add; `5,417.33M` Toffolis/windowed shot) |
| Shallow fast profile (`Stage 11`) | Separate split-EEA design | `1,439` logical qubits (`29.83M` Toffolis/shot low-count; `39.56M` high-noise setting) |
| Physical layout models (`Table 2`) | Neutral-atom LP-qLDPC / IBM Gross / Iceberg Pinnacle (`d=10`) | `5,633` atoms (`798-808q`, `[[2842,808]]`) or `5,712` (`823q`, `[[2900,824]]`); `30,001-30,801` Gross; `32,091-32,995` Pinnacle |
| Fault injection (`Stage 11`) | `320.9M`-gate simulation (`1,280` fault trials, `128` clean controls) | `1,268/1,268` corrupting faults caught (`1,271/1,280` flagged, `0/128` false positives) |
| High-noise classical recovery | Apple M4 Pro (`20` simulated 256-bit keys per regime) | `20/20` at `85%` pure-`Z` (`52.82 ms` CPU/LLL) and `95%` raw depolarizing (`120.70 ms` CPU/LLL); `2`-shot `40`-bit deficit `20/20` (`206.88 ms` GPU / `285.37 ms` wall) |
| Single-coordinator simulation | Apple M4 Pro (`D1`, `D2`, `D3`, `0` quantum links) | `D1` (`13` nodes, `35 B` raw, `3.36M`/node = `10.70%`, `202.89 ms` mean); `D2` (`2` nodes, `46 B` raw, `13.09M`/node = `31.82%`, `274.48 ms` mean); `D3` (`10/13 = 76.92%` faulty, `20/20` in `18.92 ms` mean, `20.53 ms` max) |
| Live 156-qubit QPU primitives | IBM Heron r2 `ibm_fez` (`16 x 4,096 = 65,536` shots) | `329 -> 122 CZ` (`2.70x` at 2-bit), `542 -> 205 CZ` (`2.64x` at 3-bit), `F_B: 0.3312 -> 0.4946`; mid-circuit reset peak `6.59% -> 69.31%` all-shot (`71.30%` clean-conditioned); `6/6` `E(F_13)` targets recovered |
| Modeled runtime bound | Pinnacle `d=24` (`16` serial shots, `1 us` code round) | `22.4 to 28.9 hours` (`< 29 h` verified in `thm13`; model estimate only) |

---

## Verify All 22 Theorems Locally (Lean 4.35.0)

`TeyguSecp256k1PublicVerified.lean` requires no Mathlib and no external libraries. Install Lean 4.35.0 via [elan](https://github.com/leanprover/elan) and run:

```bash
lean TeyguSecp256k1PublicVerified.lean
```

The script executes explicit `#print axioms` checks on all 22 theorems (`thm01` through `thm22`). Every theorem prints:

```text
'TeyguSecp256k1PublicVerified.thm01_secp256k1_field_and_order_bounds' does not depend on any axioms
...
'TeyguSecp256k1PublicVerified.thm22_reversible_5trit_42gate_and_4gate_uma_verified' does not depend on any axioms
```

That confirms `0 sorryAx`, `0 Classical.choice`, `0 propext`, and `0 Quot.sound`.

### List of Formalized Theorems

1. `thm01_secp256k1_field_and_order_bounds`: Exact 256-bit odd prime `p = 2^256 - 2^32 - 977`, group order `n`, and Hasse gap `2^256 - n < 2^129`.
2. `thm02_stage15_register_map_and_mul_pool17`: Wire-by-wire Stage 15 register sum (`797` / `806` core, `798` / `807` chunked, `808` / `823` windowed), disjoint `MUL_POOL17` (`797 - 780 = 17` clean wires), and module ceilings.
3. `thm03_dual_end_258_non_overlap_and_tick_bound`: Universal dual-end `258`-wire non-overlap invariant (`len_u + tcap <= 257 -> len_u + (tcap + 1) <= 258`) and `11`-bit `IDLE_VIRT` tick capacity (`1,756 < 2^11`).
4. `thm04_odd_sentinel_jcnt_elimination`: Universal constructive induction proof of `(2 * top1 + 1) * 2^S - 2^S = top1 * 2^(S + 1)` eliminating the 8-wire `JCNT` register.
5. `thm05_branch2_leading_quotient_one_and_stepc_disjoint`: Universal proof of Branch-2 leading quotient (`v <= u < 2v -> u - v < v`) and Step-C Branch 6 vs. Branch 7 disjointness.
6. `thm06_state4_nine_branch_inplace_bijection`: Exhaustive `Fin 9` proof of the 4-bit `STATE4` nine-branch bijection (`s3 = 1 <-> branch in {5, 6}`, freeing `s1, s2 = 0` as clean scratch) and Step-A close masks.
7. `thm07_stage15_exact_ec_add_and_windowed_shot_toffolis`: Exact 27-step point-addition (`1,642,265,186` for `15-U`, `360,954,130` for `15-F`) and windowed full-shot (`39,414.46M`, `5,417.33M`) Toffoli summations.
8. `thm08_stage11_split_eea_width_and_shot_toffolis`: Separate Stage 11 split-EEA register width (`1,439q` and `1,183q`), universal Hasse zero-padding preimage uniqueness, and shot totals (`29.83M`, `29.90M`, `39.56M`, `41.12M`).
9. `thm09_pseudo_mersenne_double_parity_zero_toffoli`: Universal parity proof for odd-modulus doubling (`0`-Toffoli single-CNOT overflow uncomputation).
10. `thm10_lifted_product_ring_commutation_and_blocklengths`: Circulant ring commutativity in `F_2[x]/(x^ell + 1)` and lifted-product CSS blocklengths (`2,842`, `2,900`, `2,958`, `4,140`).
11. `thm11_neutral_atom_physical_qubit_thresholds`: Neutral-atom 4-zone physical counts (`5,633`, `5,712`, `5,791`, `9,742`, `9,909`, `11,203`, `13,255`).
12. `thm12_ibm_bicycle_superconducting_physical_qubits`: IBM *Tour de gross* (`arXiv:2506.03094`) module and physical qubit totals (`30,001` to `119,223`).
13. `thm13_pinnacle_gb_physical_qubits_and_sub29h_runtime`: Iceberg *Pinnacle* (`arXiv:2602.11457v2`) totals (`32,091`, `51,687`, `86,430`) and `< 29 h` upper modeled timing scenario (`16` serial shots at `d = 24`, `t_c = 1 us`).
14. `thm14_hadamard_pauli_conjugation_exact`: Exact integer matrix verification of `H Z H = 2 X`, `H X H = 2 Z`, and `H^2 = 2 I`.
15. `thm15_weierstrass_curve_filter_sparsity`: Zero-qubit Weierstrass curve-membership filter sparsity (`y^2 = x^3 + 7 mod p`) verified constructively over `F_61` (`< 1/45`) alongside `2^255 < SECP_P`.
16. `thm16_high_noise_outlier_subset_reduction`: `dim = 4` (`3 * 96 = 288 > 256`) subset combinatorics (`494` subsets, `221x` reduction at `85%` pure-`Z`, `561x` at `95%` raw corruption).
17. `thm17_subshor_deficit_and_shared_spine_geometry`: `2`-shot `216`-bit (`40`-bit deficit) geometry, `ht26` table capacity (`33,062,337 <= 2^25`), and `32`-center shared-spine step reduction (`33` vs. `1,024`).
18. `thm18_distributed_prekey_split_and_consensus`: Offline/online pre-key Toffoli split (`28,042,904` offline vs. `3,360,596` `D1` `< 11%` and `13,085,688` `D2`), node-count ratios, and `C(13, 3) = 286` consensus triples.
19. `thm19_ibm_heron_live_gate_reduction_ratios`: Transpiled `ibm_fez` (`65,536` shots) native `CZ` gate reduction ratios (`> 2.69x` at 2-bit, `> 2.64x` at 3-bit).
20. `thm20_honest_negative_error_and_threshold_bounds`: Unmitigated Two-Gross `p = 10^-3` T-factory budget overflow and above-threshold `p = 5 * 10^-3` fault saturation (`> 1,146` faults/shot).
21. `thm21_potential_1756_and_modmul_decomposition`: Global Euclidean-continuant termination potential (`2 * 3^439 > 2^439 * 3*p`, certifying `T_MAX = 4 * 439 = 1,756 < 2^11`) and exact `OutOfPlaceModMul` decomposition (`256 * 7,858 + 255 * 6,512 = 3,672,208`).
22. `thm22_reversible_5trit_42gate_and_4gate_uma_verified`: Exhaustive gate-level verification of the 42-gate zero-ancilla `5-trit -> 8-bit` compressor across all `1,024` 10-qubit states (exact bijection and zeroed output wires `8..9` on all `243` valid inputs) and the 4-gate hybrid `UMA` adder cell (`ibm_fez`) across all `16` 4-qubit basis states.

---

## SHA-256 Artifact Commitments

| File | Location | SHA-256 Digest |
| --- | --- | --- |
| `TeyguSecp256k1PublicVerified.lean` (`22/22` zero-axiom) | This repo & PDF Appendix A | `28cf8774aa5b9d74094077e6e24cc90acf462b3838c0e4e0bd3302683d322a0f` |
| `TEYGU_secp256k1_Sub800_HighNoise_Distributed_ePrint2026.pdf` (17 pages) | This repo | `2b0c178b2f98e29549af0d7c9054d7c581cc5d086c609d78c824a60f889aefa1` |

## License

Licensed under Creative Commons Attribution-NonCommercial 4.0 International (`CC BY-NC 4.0`), matching our IACR ePrint submission.
