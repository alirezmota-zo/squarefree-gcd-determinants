# Binary order minimizes squarefree GCD determinants

Ali Reza Motavalli · Independent researcher · proposed preprint v1.0.0 · 23 December 2026.

For n distinct squarefree positive integers the same binary-prime family minimizes the normalized GCD determinant at every positive exponent. Every minimizing family toggles a common finite set of primes. A dyadic Euler-product identity follows. The main proof is formalized; the alternative last-coordinate argument is a written derivation of the same result.

Ali Reza Motavalli initiated the research programme and set its goals and originality and verification criteria. OpenAI Codex and collaborating AI agents devised the particular problem, developed its mathematical arguments, searched the literature, wrote and tested the Lean proofs, and prepared the manuscript. A separate AI-assisted review independently derived the result and rebuilt the original proofs, supplied supplementary formalized results and suggested the alternative proof and prior-work comparisons. There has been no independent human peer review. Historical priority is not established.

[Paper PDF](PrimeCube.pdf) · [TeX source](PrimeCube.tex) · [Proof archive](PrimeCube-source-and-checks.zip)

## Offline reproduction
Extract in a new empty directory. Verify SHA256SUMS. Use existing Lean 4.34.1 with matching Mathlib objects and its dependencies, Python 3.11+, LEAN_BIN set to the lean/leanchecker directory, and MATHLIB_ROOT to the matching Mathlib root. No dependency installation or executables are distributed.

    shasum -a 256 -c SHA256SUMS
    python3 -I -B checks/pins.py
    python3 -I -B -u replay.py
    python3 -I -B checks/routes.py
    python3 -I -B checks/exact.py

The replay creates a fresh directory, recompiles project modules and checks the pinned installed objects. The kernel checks use the same Lean implementation. To render using previously installed cached Tectonic and PDF Python dependencies, set TECTONIC and PDF_PYTHON then run zsh -f typeset.zsh.

The proposed licence for controlled original contributions is CC BY 4.0; third-party rights remain separate. See LICENSE.md, PRIORITY.md and VERIFICATION.md.
