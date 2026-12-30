# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact-arithmetic computations for arxiv-2207-12584-on-deep-holes-of-elliptic-curve-prove. | Sections 3, 5, 8 | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| For every odd prime power q and smooth char != 2 Weierstrass curve E/F_q with n >= q + 3 satisfying Hasse bound (n - q)^2 <= 4q, the integer-floored quartic group count Phi(E) satisfies Phi(E) > 1. | Lean proof assuming Hasse's bound Atomic HasseBound W ((n - q)^2 <= 4q; Hasse 1936 / Sutherland 2019 Lecture 8; external_literature_not_in_mathlib; instantiated concretely on ternaryCurve). Proves 1 < quarticFormula W directly for the integer-floored formula (without any matrix H). | none named |
| For every odd prime power q and smooth char != 2 Weierstrass curve E/F_q with n >= q + 3 satisfying Hasse bound (n - q)^2 <= 4q, the integer-floored quartic group count Phi(E) satisfies \|Phi(E) - (5/8)q^3\| <= 16 q^(5/2). | Lean proof assuming Hasse's bound Atomic HasseBound W ((n - q)^2 <= 4q; Hasse 1936 / Sutherland 2019 Lecture 8; external_literature_not_in_mathlib; instantiated concretely on ternaryCurve). Bounds quarticFormula W directly under integer flooring (without any matrix H); matrix-free evenness of Delta_1(E) is proved in prose. | none named |
| For every odd-characteristic finite field `K` (`q = \|K\|`) and smooth Weierstrass elliptic curve `W` in characteristic-not-2 normal form with `n ≥ q + 3` satisfying Hasse's bound `(n - q)² ≤ 4 q` (`HasseBound W`), `1 < quarticFormula W`, every `4 × n` matrix `H` with kernel `C_(n-4)` has `M₄ = quarticFormula W`, the number of deep holes of `C_(n-4)` outside `C_(n-3)` is `(quarticFormula W - 1) (q - 1) q^(n - 4) > 0`, and so the deep holes of `C_(n-4)` are not the set `C_(n-3) \ C_(n-4)`. | Lean proof assuming Hasse's bound Atomic HasseBound W ((n - q)^2 <= 4q; Hasse 1936 / Sutherland 2019 Lecture 8, Theorem 8.3; external_literature_not_in_mathlib; instantiated concretely on ternaryCurve). The dimension of the code, the column independence and the coplanar-quadruple criterion are proved in Lean for these matrices. | none named |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-30-v7 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `81a241734610c99af7eebbb62a95507d2f5aff3d1cecdebcca5f262c5caf4971`; of this copy: `621f99c8cb334fb40e5d8ca16c0e612ff6d606173f8ca5990c22d3a15c6dbbac`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
