# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact verification for Microtransitive Banach Spaces Are Hilbert Spaces. | Sections 3, 4, 6 | 2 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Corollary 15 (Legacy Theorem A): Backwards-compatible baseline Theorem A retaining explicit UMSTImpliesUniformlyConvex binder (proved internally). | Lean proof assuming arXiv:1906.09279v1 Cor. 2.13 Legacy compatibility binder UMSTImpliesUniformlyConvex (discharged internally by Problem15.umstImpliesUniformlyConvex_pure). | none named |
| Corollary 16 (Legacy Corollary B): Backwards-compatible baseline Corollary B retaining explicit UMSTImpliesUniformlyConvex binder (proved internally). | Lean proof assuming arXiv:1906.09279v1 Cor. 2.13 Legacy compatibility binder UMSTImpliesUniformlyConvex (discharged internally by Problem15.umstImpliesUniformlyConvex_pure). | none named |
| Corollary 17 (Legacy Corollary C): Backwards-compatible baseline Corollary C retaining explicit UMSTImpliesUniformlyConvex binder (proved internally). | Lean proof assuming arXiv:1906.09279v1 Cor. 2.13 Legacy compatibility binder UMSTImpliesUniformlyConvex (discharged internally by Problem15.umstImpliesUniformlyConvex_pure). | none named |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-31-v8 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2026-12-31-v11 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `5f29d8bf2ba5c102f0fadf6e0c18f71547efc1acd0630211a29275f7a5c022c4`; of this copy: `a11df7670efe89c95065380261a83c27385f00c64b5eec25c42afb4b16c53305`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `eb930f908f5ac2b28978030152e251e5b270416c2df1a30eddac3854d9bc9d9b`; of this copy: `470d14876363070b8dbb145f3ce13268080150ff41876dc2376baa0468cdce28`.
