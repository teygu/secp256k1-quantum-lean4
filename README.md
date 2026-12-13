# Sub-800 Logical-Qubit `secp256k1` Resource Estimates & Lean 4.35.0 Proofs

**Author:** Arif Kaan Aktaş (TEYGU Security Research, Ankara, Türkiye)  
**Preprint PDF:** [`TEYGU_secp256k1_Sub800_HighNoise_Distributed_ePrint2026.pdf`](./TEYGU_secp256k1_Sub800_HighNoise_Distributed_ePrint2026.pdf) (8 pages: 4 main pages + 4-page Appendix A)  
**Formal Proof Script:** [`TeyguSecp256k1PublicVerified.lean`](./TeyguSecp256k1PublicVerified.lean) (312 lines, `14/14` theorems, `0` axioms, zero external dependencies)  
**Research Overview:** [teygu.com/en/research](https://teygu.com/en/research)

---

## Scope and Boundaries

This repository hosts the public 8-page preprint PDF and the standalone, machine-checked Lean 4.35.0 verification script for full 256-bit `secp256k1` elliptic-curve discrete logarithm (`Q = [d]G`) resource accounting.

What this artifact shows and what it does not claim:

- No physical quantum computer today has `797+` fault-tolerant logical qubits; we did not execute a full 256-bit quantum attack or run a geographically distributed quantum fleet.
- Logical widths, full-shot Toffoli counts, and physical qubit allocations correspond to distinct circuit configurations and hardware models (`Table 1` and `Table 2` in the PDF). Only the `797`-qubit core and its `798`-qubit chunked layout fall below 800 logical qubits; adding a window increases width to `808` (`15-U`) or `823` (`15-F`), while the lowest gate count (`29.83M` Toffolis/shot) belongs to a separate `1,439`-qubit profile (`Stage 11`).
- Classical post-processing and multi-node coordinator benchmarks (`Table 3` and `Table 4`) ran on a single Apple M4 Pro using simulated 256-bit phase inputs; network transport and quantum execution are excluded.
- Physical superconducting hardware measurements (`65,536` shots on IBM's 156-qubit Heron r2 processor `ibm_fez`) evaluated small reversible building blocks and a reduced curve over `F_13`.
- The Lean 4.35.0 script checks selected integer identities, inequalities, and algebraic properties; gate schedules and raw hardware noise behavior remain outside those formal proofs.

---

## Summary of Audited Numbers (Full 256-Bit `secp256k1`)

| Axis | Configuration / Model | Audited Result |
| --- | --- | --- |
| Compact logical width (`15-U`) | Core / Chunked / Windowed (`w=11`) | `797` / `798` / `808` logical qubits (`39,414.46M` Toffolis/windowed shot) |
| Companion compact width (`15-F`) | Core / Chunked / Windowed (`w=17`) | `806` / `807` / `823` logical qubits (`5,417.33M` Toffolis/windowed shot; `360.95M`/add) |
| Shallow fast profile (`Stage 11`) | Separate split-EEA design | `1,439` logical qubits (`29.83M` Toffolis/shot low-count; `39.56M` high-noise setting) |
| Physical layout models (`Table 2`) | Neutral-atom LP-qLDPC / IBM Gross / Iceberg Pinnacle (`d=10`) | `5,633` atoms (`798–808q`, `[[2842,808]]`) or `5,712` (`823q`, `[[2900,824]]`); `30,001–30,801` Gross; `32,091–32,995` Pinnacle |
| Fault injection (`Stage 11`) | `320.9M`-gate simulation (`1,280` fault trials, `128` clean controls) | `1,268/1,268` corrupting faults caught (`1,271/1,280` flagged, `0/128` false positives) |
| High-noise classical recovery | Apple M4 Pro (`20` simulated 256-bit keys per regime) | `20/20` at `85%` pure-`Z` (`52.82 ms` CPU/LLL) and `95%` raw depolarizing (`120.70 ms` CPU/LLL); `2`-shot `40`-bit deficit `20/20` (`206.88 ms` GPU / `285.37 ms` wall) |
| Single-coordinator simulation | Apple M4 Pro (`D1`, `D2`, `D3`, `0` quantum links) | `D1` (`13` nodes, `35 B` raw, `3.36M`/node = `10.70%`, `202.89 ms` mean); `D2` (`2` nodes, `46 B` raw, `13.09M`/node = `31.82%`, `274.48 ms` mean); `D3` (`10/13 = 76.92%` faulty, `20/20` in `18.92 ms` mean, `20.53 ms` max) |
| Live 156-qubit QPU primitives | IBM Heron r2 `ibm_fez` (`16 x 4,096 = 65,536` shots) | `329 -> 122 CZ` (`2.70x` at 2-bit), `542 -> 205 CZ` (`2.64x` at 3-bit), `F_B: 0.3312 -> 0.4946`; mid-circuit reset peak `6.59% -> 69.31%` all-shot (`71.30%` clean-conditioned); `6/6` `E(F_13)` targets recovered |
| Modeled runtime bound | Pinnacle `d=24` (`16` serial shots, `1 us` code round) | `22.4 to 28.9 hours` (`< 29 h` verified in `thm06`; model estimate only) |

---

## Verify All 14 Theorems Locally (Lean 4.35.0)

`TeyguSecp256k1PublicVerified.lean` requires no Mathlib and no external libraries. Install Lean 4.35.0 via [elan](https://github.com/leanprover/elan) and run:

```bash
lean TeyguSecp256k1PublicVerified.lean
```

The script executes explicit `#print axioms` checks on all 14 theorems (`thm01` through `thm14`). Every theorem prints:

```text
'TeyguSecp256k1PublicVerified.thm01_secp256k1_field_and_order_bounds' does not depend on any axioms
...
'TeyguSecp256k1PublicVerified.thm14_above_threshold_995_modeled_saturation_bound' does not depend on any axioms
```

That confirms `0 sorryAx`, `0 Classical.choice`, `0 propext`, and `0 Quot.sound`.

### List of Formalized Theorems

1. `thm01_secp256k1_field_and_order_bounds`: Exact 256-bit prime `p = 2^256 - 2^32 - 977`, group order `n`, and interval bound `2^256 - n < 2^129`.
2. `thm02_sub800_logical_qubit_width_hierarchy`: Logical widths (`797/798/808`, `806/807/823`) and corresponding module ceiling counts (`ceilDiv`).
3. `thm03_lifted_product_ring_commutation_and_blocklengths`: Scalar ring commutativity in `F_2[x]/(x^ell + 1)` and lifted-product CSS blocklengths (`2,842`, `2,900`, `2,958`, `4,140`).
4. `thm04_neutral_atom_physical_qubit_thresholds`: Neutral-atom 4-zone physical counts (`5,633`, `5,712`, `5,791`, `9,742`, `9,909`, `11,203`, `13,255`).
5. `thm05_ibm_bicycle_superconducting_physical_qubits`: IBM *Tour de gross* (`arXiv:2506.03094`) module and physical qubit totals (`30,001` to `119,223`).
6. `thm06_pinnacle_gb_physical_qubits_and_sub29h_runtime`: Iceberg *Pinnacle* (`arXiv:2602.11457v2`) totals (`32,091`, `51,687`, `86,430`) and `< 29 h` upper modeled bound at `t_c = 1 us` (`16` serial shots).
7. `thm07_hadamard_pauli_conjugation_exact`: Exact integer matrix verification of `H Z H = 2 X`, `H X H = 2 Z`, and `H^2 = 2 I`.
8. `thm08_weierstrass_curve_filter_sparsity`: Zero-qubit Weierstrass curve-membership filter sparsity (`y^2 = x^3 + 7 mod p`) verified constructively over `F_61` (`< 1/45`) alongside `2^255 < SECP_P`.
9. `thm09_high_noise_outlier_subset_reduction`: Combinatorial subset reduction (`221x` at `85%` pure-`Z`, `561x` at `95%` raw corruption).
10. `thm10_distributed_classical_internet_fleet_scaling`: Modeled multi-node payload share (`10.70% < 11%`) and node-count ratios against `37` and `13`.
11. `thm11_distributed_faulty_fleet_consensus`: `C(13, 3) = 286` candidate triples under `10/13` (`76.92%`) faulty modeled nodes.
12. `thm12_ibm_heron_live_gate_reduction_ratios`: Transpiled `ibm_fez` (`65,536` shots) native `CZ` gate reduction ratios (`> 2.69x` at 2-bit, `> 2.64x` at 3-bit).
13. `thm13_unmitigated_twogross_p1e3_exceeds_unit_budget`: Modeled negative bound showing unmitigated `p = 10^-3` Two-Gross T-factories exceed the unit single-shot error budget without post-selection.
14. `thm14_above_threshold_995_modeled_saturation_bound`: Modeled negative bound showing above-threshold `99.50%` (`p = 5e-3`) physical noise saturates logical errors (`> 1,146` faults/shot) at the Stage 11 `lp_24` parameter point.

---

## SHA-256 Artifact Commitments

| File | Access | SHA-256 Digest |
| --- | --- | --- |
| `TeyguSecp256k1PublicVerified.lean` (14/14 zero-axiom) | Public (this repo & PDF Appendix A) | `7171e25c8cf23ffda483cc279c6aac842fe64f392481ab08011e6f9786c62342` |
| `TEYGU_secp256k1_Sub800_HighNoise_Distributed_ePrint2026.pdf` (8 pages) | Public (this repo) | `e1db39677b03f4c74a32ac75d05c5a0d05b9d80832eb4ee3a2d12dde49492f9c` |
| `TeyguStage15Sub800DistributedVerified.lean` (12/12 zero-axiom) | Institutional NDA audit | `1c3eb1077af1e0401b24cc7d8c85cf6de766d81e10759a4b06c88bb97f284ded` |
| `TeyguStage11UnifiedVerified.lean` (12/12 zero-axiom) | Institutional NDA audit | `88c985393168707a27b3e7fc2d8dcb63f74519d7f3963c0c758625d1fff597de` |
| `TeyguQldpcResourceVerified.lean` (10/10 zero-sorryAx) | Institutional NDA audit | `5c6b528287a4e819ee2c93c72a1fbd970f197d58f928f5dd74f65bd16e72c635` |

Internal reversible wire-schedule compilers and Metal GPU solver implementations are withheld from public distribution and available for qualified institutional audit under NDA (`info@teygu.com`).

## License

Licensed under Creative Commons Attribution-NonCommercial 4.0 International (`CC BY-NC 4.0`), matching our IACR ePrint submission.
