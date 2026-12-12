#!/bin/sh
# Build the journal version: paper.pdf, supplement.pdf, cover_letter.pdf, and jpa-submission.zip with the sources.
# Needs pdflatex and bibtex. The supplement reads paper.aux for its references to the paper, so the paper is built first.
set -e
cd "$(dirname "$0")"
pdflatex -interaction=nonstopmode -halt-on-error paper.tex > /dev/null
bibtex paper > /dev/null
pdflatex -interaction=nonstopmode paper.tex > /dev/null
pdflatex -interaction=nonstopmode paper.tex > /dev/null
pdflatex -interaction=nonstopmode -halt-on-error supplement.tex > /dev/null
bibtex supplement > /dev/null
pdflatex -interaction=nonstopmode supplement.tex > /dev/null
pdflatex -interaction=nonstopmode supplement.tex > /dev/null
pdflatex -interaction=nonstopmode -halt-on-error cover_letter.tex > /dev/null
rm -f jpa-submission.zip
zip -q jpa-submission.zip paper.tex supplement.tex refs.bib iopjournal.cls orcid.pdf figures/*.tex paper.bbl supplement.bbl paper.aux readme.txt
grep -c "undefined" paper.log supplement.log || true
echo "built paper.pdf, supplement.pdf, cover_letter.pdf, jpa-submission.zip"
