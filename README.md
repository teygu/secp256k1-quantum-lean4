# A 797-Qubit secp256k1 Point-Addition Layout

Resource Estimates and Post-Processing Experiments

Arif Kaan Aktaş, TEYGU Security Research, Ankara, Türkiye

Revision: **18 December 2026, r2**

This repository contains the 19-page preprint (12 main pages and 7 pages of Lean code), its HTML source, and selected verification checks. The paper studies a generic point-addition layout and the processing of simulated phase records. It does not establish a complete 797-qubit ECDLP attack.

- [Read the paper](./TEYGU_secp256k1_Sub800_HighNoise_Distributed_ePrint2026.pdf)
- [Download the verification supplement](./teygu-secp256k1-lean4-supplement.zip)
- [Read the manuscript source](./manuscript.html)
- [Check file hashes](./SHA256SUMS)

The PDF keeps its previous filename so existing links continue to work. Its title and contents have been updated. Hosting the paper here does not imply acceptance by IACR ePrint or peer review.

## Resource accounting

| Layout | Core wires | With recycled phase wire | Windowed sampling width | Counted units per generic addition | Modeled units per windowed attempt |
| --- | ---: | ---: | ---: | ---: | ---: |
| 15-U | 797 | 798 | 808 | 1,642,265,186 | 39,414,463,840 |
| 15-F | 806 | 807 | 823 | 360,954,130 | 5,417,334,286 |

The counted unit is the paper's Toffoli-equivalent convention. The windowed attempts use a 256-bit first phase register and a short 16-bit second register. These are schedule estimates; they do not include enough attempts to achieve a specified key-recovery probability. The separate 1,439-qubit split-EEA profile has a 29.83M-unit short-output attempt and is not the 797-wire design.

The generic arithmetic path requires nonzero denominators. A reversible extension for exceptional points and a proof of the packing invariant over all reachable states are not supplied. The archived classical gate execution matched 64 sampled lanes for each layout, including ancilla and tracked erasure-phase checks. This finite test does not prove the full group oracle.

## What the checks establish

Table 5A in the paper maps claims to evidence and assumptions.

| Artifact | Checks | Limit |
| --- | --- | --- |
| [Lean file](./TeyguSecp256k1PublicVerified.lean) | 22 named theorems with empty axiom dependencies: selected identities, conditional inequalities, resource sums, combinations, and two finite gate circuits | No full EEA transition-system or point-adder equivalence proof |
| [Python checker](./check_public_evidence.py) | Binary CSS row overlaps and exact ranks for two finite codes; rational proposal-selection counts; resource equations | No code-distance, decoder, physical-noise, or full-attack proof |
| [Recomputed results](./PUBLIC_EVIDENCE.json) | Deterministic output of the Python checks | Finite-check results, not QPU measurements |

Theorem 3 assumes the packing invariant. Theorem 21 checks the numerical cutoff used by the paper's conditional Euclidean-round argument. Theorem 10 checks underlying addition and parity identities; the Python program computes the actual matrix ranks. Theorem 22 exhaustively checks the compressor on 1,024 basis states and the UMA cell on 16 basis states.

The Python program checks 2,161,341 CSS row pairs in total. It recovers ranks 1,017/1,017 for the [[2842,808]] code and 1,038/1,038 for [[2900,824]]. The corresponding 5,633/5,712-atom totals are capacity allocations under stated overhead assumptions, not demonstrated fault-tolerant attack budgets.

## Reproduce the public checks

Use Lean 4.35.0 for the standalone formal checks; no Mathlib is required:

```bash
lean TeyguSecp256k1PublicVerified.lean
```

Each of the 22 named theorems prints an empty axiom dependency list. This certifies the statements as written, with the scope described above.

Use Python 3.10 or later for the finite matrix and accounting checks; only the standard library is needed:

```bash
python3 check_public_evidence.py --check
```

Verify the checked-in file bytes with:

```bash
shasum -a 256 -c SHA256SUMS
```

The ZIP contains the same Lean and Python files, the deterministic JSON, and [verification notes](./VERIFICATION.txt). The HTML is the editable manuscript source; the public package does not contain the internal full-circuit emitter, GPU solver, or complete raw hardware histograms.

## Experimental boundaries

The archived post-processing experiments ran on one Apple M4 Pro with selected synthetic phase records. Their timings exclude quantum execution, record generation, rejected proposals, and network transport. The reported 20/20 recoveries are observed counts rather than universal success guarantees.

The full-support FFT experiment samples all second-register outcomes only after a first-frequency gate, theta <= 0.14. Under the ideal uniform proposal model this accepts about 28%, requiring about 64.29 proposals for 18 accepted records. This calculation is not a measured QPU yield. The distributed experiments use a selected approximate Fejer-offset generator, not a derived unconditional Born distribution. See Section 4.2 for the model and omitted costs.

The 65,536 archived IBM `ibm_fez` shots concern small reversible primitives and a curve over the field of order 13. They do not execute the full-width arithmetic or demonstrate a multi-QPU key recovery.

## Changes in this revision

The paper and README now distinguish the generic layout, formal checks, archived classical trials, and small hardware experiments. The revision adds the claim-to-evidence map, explicit sampling selection, binary CSS row definitions, the independent Python checker, and two references covering general discrete-logarithm tradeoffs and the 2026 trapped-ion resource study. The bibliography contains 16 entries.

## Citation and license

Use [CITATION.cff](./CITATION.cff) for this revision. The paper and verification material remain under [CC BY-NC 4.0](./LICENSE).
