# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact verification for Microtransitive Banach Spaces Are Hilbert Spaces. | Sections 3, 4, 6 | 2 s |
| `paper/figures/make_discovery_architecture.py` | Generate 300-DPI 3-band proof & verification architecture figure for Draft 4. | not named in the text | 2 s |
| `paper/figures/make_hero.py` | Generate 300-DPI 3-panel hero figure (figures/hero.png) + generation log. | not named in the text | 2 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-21-v6 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `5f29d8bf2ba5c102f0fadf6e0c18f71547efc1acd0630211a29275f7a5c022c4`; of this copy: `a11df7670efe89c95065380261a83c27385f00c64b5eec25c42afb4b16c53305`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `eb930f908f5ac2b28978030152e251e5b270416c2df1a30eddac3854d9bc9d9b`; of this copy: `470d14876363070b8dbb145f3ce13268080150ff41876dc2376baa0468cdce28`.
