# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact-arithmetic computations for arxiv-2207-12584-on-deep-holes-of-elliptic-curve-prove. | Sections 3, 5, 8 | 1 s |
| `paper/figures/make_architecture.py` | Generate the Section 1 Discovery & Proof Architecture diagram (fig_architecture.png). | not named in the text | 80 s |
| `paper/figures/make_hero.py` | Generate the dedicated page-1 wide hero banner (hero_ec_deep_holes.png). | not named in the text | 6 s |
| `paper/figures/make_multiplicity.py` | Generate Section 5 empirical multiplicity growth plot (fig_multiplicity.png). | not named in the text | 5 s |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-25-v4 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `81a241734610c99af7eebbb62a95507d2f5aff3d1cecdebcca5f262c5caf4971`; of this copy: `621f99c8cb334fb40e5d8ca16c0e612ff6d606173f8ca5990c22d3a15c6dbbac`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
