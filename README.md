# Contextuality degrees of the four-qubit Pauli space and its quadrics

This repository contains the paper, the code and the Lean proof for the following results.

- **Main theorem.** Every hyperbolic quadric Q⁺(7,2) of the four-qubit Pauli space, with its 1575 lines as contexts, has contextuality degree exactly **315**. This proves a conjecture of Muller, Saniga, Giorgetti, Holweck and Kelleher (arXiv:2407.02928).
- **Optimal assignments.** In every optimal assignment, each of the 40 320 doilies of the quadric fails on exactly one ruling of one of its grids. There are exactly **240** optimal sets of violated lines. They form one orbit of O⁺(8,2), and each is isomorphic to the dual polar space **DW(5,2)**, which proves the second half of the same conjecture. This part is computer-assisted (SAT enumeration with a DRAT certificate).
- **All quadrics.** For N ≥ 3, every hyperbolic or elliptic quadric of the N-qubit space with L lines has degree at least ⌈L/5⌉.
- **Beyond the doily bound (computer-assisted).** The four-qubit elliptic quadric Q⁻(7,2) has degree exactly **315** (the doily bound gives 215), and W(7,2) exactly **1575** (doily bound 1071); both were known as upper bounds from heuristic searches. The lower bound comes with an integer certificate, verified by a separately written checker that rebuilds everything from Pauli matrices. Averaging over Q⁻(7,2) sections then gives ⌈5L/17⌉ for every quadric with N ≥ 5 and every W(2N−1,2) with N ≥ 4. The values 315, 1575 and 6975 were obtained independently, and shortly before, by B. W. Jonah (doi:10.5281/zenodo.23510634, doi:10.5281/zenodo.23518323), with a different proof: a census of the assignments of one parabolic section. `code/elliptic/census` re-implements that proof from the definitions, with its own rational certificate and a separately written checker; it finds the same 42 orbits and 17 652 160 classes.
- **Five qubits.** **deg Q⁺(9,2) = 6975**, so the doily bound 4743 is far from tight. The optimum is attained by the smallest unsatisfied configuration invariant under the CNOT group GL(5,2), built on the point–hyperplane incidence graph of PG(4,2), and every optimal assignment violates exactly 315 lines in each of the 19 840 elliptic sections.
- **Physics.** The 1575 contexts give a state-independent noncontextuality inequality: the classical bound is exactly 945 and the quantum value is 1575.

The lower bound has a short proof with no computation: Peres–Mermin parity, Sylvester's model of GQ(2,2) and Witt's theorem. The theorem is kernel-checked in Lean 4 for all 136 hyperbolic quadrics: by computation for the real quadric (the observables with an even number of Y's), and by a transvection argument for the others. For the elliptic quadric and the whole space, Lean proves the upper bounds 315 and 1575 and derives both exact values from one hypothesis, the lower bound for a single elliptic quadric, which is the certified computation.

## Layout

| Path | What it is |
|---|---|
| `main.tex`, `refs.bib` | The paper (build with `tectonic -X compile main.tex`, or with pdflatex + bibtex) |
| `figures/` | The figures of the paper as TikZ files, read by `main.tex`. `make_figures.py` generates the three that show data (violated fractions, the Peres–Mermin square, the Heawood graph) and asserts every fact it draws. `make_blueprint.py` generates the appendix "Proof blueprint" (dependency graph and table) from the blueprint source; it needs graphviz |
| `code/` | Python checks of every finite fact in the paper, the witness, and the SAT enumeration of the optimal assignments (see `code/README.md`) |
| `lean/` | The Lean 4 proof that every hyperbolic quadric has degree 315 (`degree_hyperbolic`), and the scripts that generate its data files (see `lean/README.md`) |
| `jpa/` | The submission version for *Journal of Physics A*: a 23-page article written for physicists, a supplement with the verification details, and a draft cover letter (see `jpa/README.md`) |
| `lean/blueprint/` | A proof blueprint of the whole paper: one dependency graph of every definition and result, with the Lean declarations of the formalised ones and the certificate and checker of the computer-assisted ones. Online, with the interactive dependency graph: <https://brianli009.github.io/four-qubit-hyperbolic-quadric/>. Also `lean/blueprint/blueprint.pdf`, and Appendix C of the paper. Build with `sh lean/blueprint/build.sh` |

## Building the paper (Overleaf or locally)

The paper is the single LaTeX root `main.tex`, with its bibliography `refs.bib`, both at the top level. The other `.tex` files at the top level are the figures in `figures/`, which `main.tex` reads with `\input`. The blueprint in `lean/blueprint/src` has its own two root files (`web.tex`, `print.tex`); if Overleaf picks one of them, set the main document to `main.tex` in the project menu.

- **Overleaf:** New Project → Import from GitHub → this repository. Use the default compiler, pdfLaTeX. The paper was last compiled with pdfLaTeX and BibTeX (TeX Live 2026) on 11 December 2026: no errors, no warnings, 38 pages. The `code/` and `lean/` folders come along as ordinary files and do not affect the build.
- **Locally:** `latexmk -pdf main.tex` (pdfLaTeX + BibTeX), or `tectonic -X compile main.tex`.

Packages used: amsmath, amssymb, amsthm, booktabs, graphicx, tikz, enumitem, xcolor, hyperref, cleveref and geometry, all standard in TeX Live.

## Quick start

```shell
python3 -m venv .venv && .venv/bin/pip install -r code/requirements.txt
cd code
../.venv/bin/python verify_facts.py          # all finite facts used in the paper (under a minute)
../.venv/bin/python independent_check.py     # a second, separately written check of the bound and the witness
../.venv/bin/python enumerate_optimal.py     # the 240 optimal violated sets (under a minute)
../.venv/bin/python optimal_structure.py     # orbit, realisability, comparison with the SAT list, DW(5,2) isomorphism
../.venv/bin/python general_bounds.py        # the table of lower bounds for all quadrics
sh elliptic/run.sh                            # orbits of the parabolic complement, deg C_v = 216 (about 20 minutes)
sh elliptic/run_exact.sh                      # deg Q-(7,2) = 315 and deg W(7,2) = 1575 (about 1.5 hours, 3 cores)
sh elliptic/certificate/run_check.sh          # its integer certificate and the separately written checker (3 cores)
sh elliptic/census/run.sh                     # second proof of deg Q-(7,2) >= 315: the section census (2 minutes; needs cvxpy)
sh elliptic/census/check/run_check.sh         # its separately written checker (under 2 minutes)
sh elliptic/census/check/mutation_test.sh     # eight corrupted certificates, each rejected by the checker (5 minutes)
cd five_qubit
../../.venv/bin/python invariant.py 5         # the GL(5,2)-invariant configuration with 6975 lines (seconds)
../../.venv/bin/python sections.py +          # deg Q+(9,2) >= 6975 by averaging over 19 840 sections (2 minutes)
```

Lean (about 17 minutes and under 3 GB on a laptop, after downloading the Mathlib cache):

```shell
cd lean
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean scripts/AxiomReport.lean       # only propext, Classical.choice, Quot.sound
```

Running times of every computation, the SAT encodings and a comparison of encodings are in the section "Computations" of the paper. Everything except the Lean build reruns in a few minutes on a laptop.

## Conventions

A Pauli observable on four qubits is encoded as an integer `v < 256`. Bit `i` is `x_i` and bit `i+4` is `z_i`; qubit `i` carries I, X, Z, Y for `(x_i, z_i) = (0,0), (1,0), (0,1), (1,1)`. The real quadric is `Q_0(v) = number of Y's mod 2`. An assignment gives each observable a bit, and bit 1 means outcome −1. The same conventions are used in the paper, the Python code and Lean. The scripts in `code/five_qubit` use the same convention for N qubits (bit `i+N` is `z_i`); the instance files of `code/elliptic` put `x` in the high bits and `z` in the low bits.

## License

MIT (see `LICENSE`).
