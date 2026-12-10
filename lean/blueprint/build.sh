#!/bin/sh
# Build the blueprint: the web version in web/, the pdf in blueprint.pdf.
#   pip install leanblueprint      (needs graphviz; plasTeX also needs kpsewhich, which every TeX installation has)
#   sh build.sh                    (from lean/blueprint)
# Then, after `lake build` in lean/:   lake env lean blueprint/CheckDecls.lean
set -e
cd "$(dirname "$0")/src"
plastex -c plastex.cfg web.tex
cd ..
python3 links.py
cd src
mkdir -p ../print
if command -v tectonic > /dev/null; then tectonic -o ../print print.tex
else latexmk -xelatex -output-directory=../print print.tex; fi
mv ../print/print.pdf ../blueprint.pdf
