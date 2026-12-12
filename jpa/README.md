# Submission version for Journal of Physics A: Mathematical and Theoretical

This folder holds the journal version of the paper. The full version, as on arXiv, is `../main.tex`.

| File | Content |
|---|---|
| `paper.tex`, `paper.pdf` | The article: 23 pages in the IOP class at 12 pt, about 10 000 words, abstract under 300 words. Written for physicists: the introduction leads with the physical meaning of the degree, and the verification is one section in plain language |
| `supplement.tex`, `supplement.pdf` | Supplementary material (15 pages): the Lean proof, the computations and their certificates, the second proof of the elliptic theorem in full, how to reproduce everything, and the blueprint |
| `cover_letter.tex`, `cover_letter.pdf` | Draft cover letter |
| `build.sh` | Builds the three PDFs and `jpa-submission.zip` (the sources the journal asks for at revision) |
| `jpa-submission.zip`, `readme.txt` | The sources as one zip with a readme, as the journal asks for at revision |
| `paper.aux`, `paper.bbl` | Kept so that the supplement and the zip build without a first pass |
| `iopjournal.cls`, `orcid.pdf` | The IOP class, from the publisher's template |
| `figures/`, `refs.bib` | Copies of the figures and the bibliography used by this version |

## Before submitting

The PDFs contain red notes marked "Authors to complete". They are:

1. ORCID identifiers of the three authors (the title block has placeholders).
2. The AI disclosure in the acknowledgements: confirm the wording and add the model versions. IOP requires this statement when AI tools contribute materially.
3. Conflict of interest statement.
4. Funding statement.
5. Author contributions.
6. Data availability: consider a Zenodo snapshot of the repository and cite its DOI.
7. Cover letter: date, and referees to suggest or exclude, if any.

IOP's policy does not allow AI tools to generate or modify reference lists. The entries added for the second version
(Jonah, Donahue, Bodor et al., CVXPY, Clarabel, leanblueprint) were checked against Zenodo, arXiv and the publishers'
pages when they were added, but an author should check the whole list once more.

## What the journal asks for

- First submission: one PDF (`paper.pdf`) plus the supplementary file; any format is accepted.
- At revision: the sources, as one zip with a `readme.txt` (`jpa-submission.zip`).
- A Paper is "usually approximately 10000 words (18 journal pages)"; the abstract "should not normally be more than 300 words".
- Section: Quantum mechanics and quantum information theory.

## Overleaf

Everything for the submission is in this folder, and the files compile both from inside it and from the repository root.

- **In the existing Overleaf project** (synced with GitHub): pull, then in the menu set the main document to `jpa/paper.tex`, or to `jpa/supplement.tex` or `jpa/cover_letter.tex`. Use the default compiler, pdfLaTeX. Set it back to `main.tex` for the arXiv version.
- **As a separate project:** upload `jpa-submission.zip` and set `paper.tex` as the main document.

The supplement takes its references to the paper from `jpa/paper.aux`, which is committed for this reason. After a change to `paper.tex` that moves numbers, run `sh build.sh` locally and commit the new `paper.aux`, or the supplement will cite old numbers.
