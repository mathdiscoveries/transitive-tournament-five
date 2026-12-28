# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic recomputation for `transitive-tournament-five`. | Sections 1, 2, 4, 6, 7 | 10 s |
| `paper/figures/make_discovery_architecture.py` | Generate Discovery & Proof Architecture schematic for `transitive-tournament-five` Draft 3. | not named in the text | 2 s |
| `paper/figures/make_hero.py` | Generate Page-1 wide-banner hero figure for `transitive-tournament-five` Draft 3. | not named in the text | 1 s |
| `paper/figures/make_morphism_and_prefixes.py` | Generate Figure 2: Construction of b5 and U = tau(b5), plus shortest-prefix occurrences of C3 (len 7), TT3 (len 9), and TT4 (len 13) in U. | not named in the text | 1 s |
| `paper/figures/make_threshold_and_growth.py` | Generate Figure 3: Exact avoidability threshold, fragment-minimality of TT5, and avoiding-word growth curves (exact + clearly labeled random-walk estimates). | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

A folder that the paper names is here inside `paper/`: `checks/` is `paper/checks/`.

## Copies with changes

Read by `compute.py`:

- `checks/lean-receipt-draft2.json`: the original.
- `checks/threshold.out`: a copy; our tags of the working step are taken out. SHA-256 of the original: `a4fd04f4de64bd1f2d46f40be601802af41fe0d02d0f9ea00d62583f75cadd81`; of this copy: `05d3d7a473cb8feba70e030bbe634adb899b386dca19560dbdb889006d1b117e`.
- `checks/proofs_r17.out`: a copy; our tags of the working step are taken out. SHA-256 of the original: `a2b96042af34992e25db5062fb8df8a4ebfff2307c21e57284a95ca9574322e1`; of this copy: `edb5bacaf8a7505689fa6d641db5e45b1d228c769c17f18f72e7503aa10a6eb4`.

These files belong to the edition 2026-12-21-v6 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `7169e1a09cf8b5347c01d4b09607a139b19db57d06f7abe0b3cfa42b6b574a85`; of this copy: `e9684fda50639cab9d4b65e97e7bb292f178f2ead2b74c8bec82cee6ae32743f`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `8c2bb3648ac5a62a1052dbc5cc72cb718dc6e7e8074e8cb05f1cdb773fd4e5df`; of this copy: `dd272903b6ba3c5ee07067ae0cc7448d977e9f0e3ce74be350c91c8d29bb70ea`.
