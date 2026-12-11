"""The blueprint appendix of the paper, generated from the blueprint itself.

Reads lean/blueprint/src/content.tex (nodes, \\uses edges, \\lean declarations, \\leanok marks) and writes
    figures/fig_blueprint.tex   the dependency graph (TikZ; layout by graphviz `dot`)
    figures/tab_blueprint.tex   one row per node: statement, where it is in the paper, how it is established
The table INFO below adds what the blueprint source does not hold: a short name, the place in the paper and,
for the nodes outside Lean, the kind of proof.  The script fails if INFO and the blueprint disagree.
    python figures/make_blueprint.py      (from the repository root; needs graphviz)"""
import os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = open(os.path.join(ROOT, "lean", "blueprint", "src", "content.tex"), encoding="utf-8").read()
PREFIX = "Contextuality.Pauli."

# label: (short name, place in the paper, principal Lean declaration | "hand" | "comp", checker or note)
INFO = {
    "def:symp":            ("form $B$", r"\cref{sec:prelim}", "symp", ""),
    "def:quadform":        ("$Q_w$", r"\cref{sec:prelim}", "quadForm", ""),
    "def:phase":           ("phase, sign", r"\cref{sec:prelim}", "phase", ""),
    "thm:phase_rule":      ("phase rule", r"\cref{sec:prelim}", "pauliMat_mul", ""),
    "def:context":         ("contexts", r"\cref{sec:prelim}", "contexts", ""),
    "thm:context_product": ("sign", r"\cref{sec:prelim}", "context_product", ""),
    "def:degree":          ("degree", r"\cref{sec:prelim}", "degree", ""),
    "lem:resign":          ("re-signing", r"\cref{lem:resign}", "degreeS_resign", ""),
    "lem:clifford":        ("Clifford", r"\cref{lem:clifford}", "hand", ""),
    "lem:cocycle":         ("cocycle", r"\cref{sec:lean}", "ph_cocycle", ""),
    "thm:transport":       ("transvection", r"\cref{sec:lean}", "numViolated_pull", r"\cref{lem:clifford} for a transvection"),
    "cor:allquadrics":     ("all quadrics", r"\cref{cor:allquadrics}", "degree_eq_of_type", ""),
    "lem:odd":             ("odd sets", r"\cref{lem:odd}", "exists_violated_of_odd", ""),
    "lem:mermin":          ("Mermin", r"\cref{lem:mermin}", "mermin", "four qubits"),
    "lem:collinear":       ("grid points", r"\cref{lem:collinear}", "sylvester_anticommute", "labelled doily, four qubits"),
    "lem:sylvester":       ("ten grids", r"\cref{lem:sylvester}", "Q8Plus.sum_gridPos", "for the labelled $GQ(2,2)$"),
    "thm:gridchk":         ("odd grids", r"\cref{sec:lean}", "Q8Plus.gridChk_all", r"on $2520$ doilies"),
    "prop:doily":          ("doily $\\ge3$", r"\cref{prop:doily}", "hand", r"enumerated on all $40\,320$ doilies"),
    "thm:doily_sylvester": ("Sylvester", r"\cref{sec:lean}", "three_le_sylvester", "four qubits"),
    "thm:three_le_doily":  ("cover $\\ge3$", r"\cref{sec:lean}", "Q8Plus.three_le_doily", r"on $2520$ doilies"),
    "thm:contexts":        ("$1575$ lines", r"\cref{sec:lean}", "Q8Plus.contexts_length", ""),
    "thm:cover":           ("doily cover", r"\cref{sec:lean}", "Q8Plus.keys_perm", ""),
    "thm:lower":           ("$Q_0\\ge315$", r"\cref{sec:lean}", "Q8Plus.le_numViolated", ""),
    "thm:witness":         ("witness", r"\cref{app:witness}", "Q8Plus.witness_check", ""),
    "thm:lean_main":       ("$Q_0=315$", r"\cref{thm:main}", "Q8Plus.degree_eq_315", ""),
    "thm:main":            ("$\\Qp(7,2)$", r"\cref{thm:main}", "degree_hyperbolic", ""),
    "prop:ruling":         ("rulings", r"\cref{prop:ruling}", "hand", ""),
    "thm:ruling_cover":    ("cover rulings", r"\cref{sec:lean}", "Q8Plus.ruling_of_optimal", r"\cref{prop:ruling} on $2520$ doilies"),
    "thm:dw":              ("$240$ optima", r"\cref{thm:dw}", "comp", r"DRAT proof; \texttt{drat-trim}, \texttt{cake\_lpr}"),
    "thm:general":         ("$\\lceil L/5\\rceil$", r"\cref{thm:general}", "hand", ""),
    "def:whole":           ("$W(7,2)$", r"\cref{sec:prelim}", "degreeW", ""),
    "thm:ell_upper":       ("upper bounds", r"\cref{sec:elliptic}", "degree_elliptic_le", r"and \texttt{degreeW\_le}"),
    "thm:count24":         ("24 quadrics", r"\cref{sec:elliptic}", "sum_elliptic", ""),
    "thm:elliptic_cond":   ("given $\\ge315$", r"\cref{sec:elliptic}", "degreeW_eq", r"and \texttt{degree\_elliptic\_eq}"),
    "lem:split":           ("split", r"\cref{sec:elliptic}", "hand", ""),
    "prop:leaves":         ("leaves", r"\cref{sec:elliptic}", "comp", r"\texttt{certificate/check\_cert.c}"),
    "prop:lagrange":       ("leaf bounds", r"\cref{sec:elliptic}", "comp", r"\texttt{certificate/check\_cert.c}"),
    "lem:reduction":       ("to carriers", r"\cref{lem:census}", "hand", r"finite facts: \texttt{check\_setup.py}"),
    "thm:section_reduction": ("one section", r"\cref{sec:lean}", "ellipticLowerBound_of_section", r"\cref{lem:census}, parts (i) and (ii)"),
    "thm:hyperplane_reduction": ("one hyperplane", r"\cref{sec:lean}", "ellipticLowerBound_of_hyperplane", r"\cref{lem:census}, parts (iii) to (v)"),
    "prop:census":         ("census", r"\cref{prop:census}", "comp", r"\texttt{check/check\_census.c}"),
    "prop:completion":     ("completions", r"\cref{prop:completion}", "comp", r"\texttt{check/check\_cert.py}"),
    "thm:elliptic":        ("$\\Qm(7,2)$", r"\cref{thm:elliptic}", "hand", "Lean (previous row) from the certified lower bound"),
    "thm:ratio":           ("$\\lceil5L/17\\rceil$", r"\cref{thm:ratio}", "hand", r"given \cref{thm:elliptic}"),
    "cor:fivequbit":       ("$\\Qp(9,2)$", r"\cref{cor:fivequbit}", "hand", r"given \cref{thm:elliptic}"),
}

# ---- read the blueprint ----
env = re.compile(r"\\begin\{(definition|theorem|lemma|proposition|corollary)\}\[([^\]]*)\]\\label\{([^}]*)\}(.*?)\\end\{\1\}"
                 r"(\s*\\begin\{proof\}(.*?)\\end\{proof\})?", re.S)
nodes = []
for m in env.finditer(SRC):
    kind, title, label, body, _, proof = m.groups()
    uses = set()
    for part in (body, proof or ""):
        for u in re.findall(r"\\uses\{([^}]*)\}", part):
            uses |= {x.strip() for x in u.split(",")}
    lean = [x.strip() for l in re.findall(r"\\lean\{([^}]*)\}", body) for x in l.split(",")]
    nodes.append(dict(label=label, title=title, uses=uses, lean=lean,
                      ok="\\leanok" in body and (proof is None or "\\leanok" in proof)))
labels = [n["label"] for n in nodes]
assert labels == list(INFO), "INFO and the blueprint list different nodes"
assert len(nodes) == 45
for n in nodes:
    short, place, how, note = INFO[n["label"]]
    assert n["uses"] <= set(labels), n["label"]
    if how in ("hand", "comp"):
        assert not n["lean"] and not n["ok"], n["label"]
    else:
        assert n["ok"] and PREFIX + how in n["lean"], n["label"]
    n.update(short=short, place=place, how=how, note=note, no=labels.index(n["label"]) + 1)
n_lean = sum(n["ok"] for n in nodes)
n_decl = len({d for n in nodes for d in n["lean"]})
assert n_lean == 31
assert sum(n["how"] == "comp" for n in nodes) == 5 and sum(n["how"] == "hand" for n in nodes) == 9

# ---- layout by dot ----
def chars(n):         # printed characters of the node text, with its number
    plain = re.sub(r"\\[a-zA-Z]+|[${}\\,]", "", n["short"])
    return len(plain) + len(str(n["no"])) + 1 + (3 if "\\dg" in n["short"] else 0)   # "deg" and spacing


def layout(S):        # S = cm per dot inch; node boxes sized for 6.5pt text
    dot = ["digraph G { rankdir=TB; nodesep=%.3f; ranksep=%.3f; edge [arrowhead=none]; node [fixedsize=true];"
           % (0.12 / S, 0.80 / S)]
    for n in nodes:
        if n["label"].startswith("def:"):     # as in leanblueprint: boxes for definitions, ellipses for results
            dot.append('n%d [shape=box, width=%.3f, height=%.3f];' % (n["no"], (0.36 + 0.112 * chars(n)) / S, 0.42 / S))
        else:
            dot.append('n%d [shape=ellipse, width=%.3f, height=%.3f];' % (n["no"], (0.46 + 0.124 * chars(n)) / S, 0.52 / S))
        for u in sorted(n["uses"]):
            dot.append("n%d -> n%d;" % (labels.index(u) + 1, n["no"]))
    dot.append("}")
    try:
        plain = subprocess.run(["dot", "-Tplain"], input="\n".join(dot), text=True, capture_output=True, check=True).stdout
    except FileNotFoundError:
        sys.exit("graphviz (dot) is needed for the layout")
    pos, edges, W = {}, [], 0
    for line in plain.splitlines():
        t = line.split()
        if t[0] == "graph":
            W = float(t[2])
        elif t[0] == "node":
            pos[int(t[1][1:])] = (float(t[2]), float(t[3]), float(t[4]), float(t[5]))
        elif t[0] == "edge":
            k = int(t[3])
            edges.append([(float(t[4 + 2 * i]), float(t[5 + 2 * i])) for i in range(k)])
    return pos, edges, W


S = 1.0               # one dot inch is drawn as 1 cm, so the sizes below are in cm
pos, edges, W = layout(S)
assert len(pos) == 45 and len(edges) == sum(len(n["uses"]) for n in nodes)

STYLE = {"lean": "bpLean", "hand": "bpHand", "comp": "bpComp"}
out = ["% Generated by figures/make_blueprint.py from lean/blueprint/src/content.tex; do not edit.",
       r"\begin{tikzpicture}[x=1cm,y=1cm,scale=%.4f,every node/.append style={transform shape}," % min(1.0, 15.6 / W),
       r"  bpnode/.style={font=\fontsize{6.5}{7.5}\selectfont,text=figink,inner sep=0pt,line width=0.7pt},",
       r"  bpdef/.style={rectangle,minimum height=0.42cm},",
       r"  bpres/.style={ellipse,minimum height=0.52cm},",
       r"  bpLean/.style={bpnode,draw=green!45!black,fill=green!55!black!38},",
       r"  bpHand/.style={bpnode,draw=black!70,fill=white},",
       r"  bpComp/.style={bpnode,draw=black!70,fill=white,dash pattern=on 2.4pt off 1.4pt},",
       r"  bpedge/.style={draw=black!55,line width=0.4pt,dash pattern=on 2pt off 1.2pt,-{Stealth[length=3pt,width=2.6pt]}}]"]
for pts in edges:
    path = "(%.3f,%.3f)" % pts[0]
    for i in range(1, len(pts) - 2, 3):
        path += " .. controls (%.3f,%.3f) and (%.3f,%.3f) .. (%.3f,%.3f)" % (pts[i] + pts[i + 1] + pts[i + 2])
    out.append(r"\draw[bpedge] %s;" % path)
for n in nodes:
    x, y, w, h = pos[n["no"]]
    st = STYLE["lean" if n["ok"] else n["how"]]
    shape = "bpdef" if n["label"].startswith("def:") else "bpres"
    out.append(r"\node[%s,%s,minimum width=%.3fcm] at (%.3f,%.3f) {\textbf{%d}\,\,%s};" % (st, shape, w * S, x, y, n["no"], n["short"]))
# legend
ys = min(p[1] for p in pos.values()) - 1.0 / S
items = [("bpLean,bpdef", "definition"), ("bpLean,bpres", "checked by the Lean kernel"),
         ("bpHand,bpres", "proved by hand"), ("bpComp,bpres", "certified computation")]
for i, (st, text) in enumerate(items):
    x0 = 0.5 / S + (0, 0.19, 0.52, 0.76)[i] * W
    out.append(r"\node[%s,minimum width=0.7cm] at (%.3f,%.3f) {};" % (st, x0, ys))
    out.append(r"\node[font=\scriptsize,text=figink,anchor=west] at (%.3f,%.3f) {%s};" % (x0 + 0.5 / S, ys, text))
out.append(r"\end{tikzpicture}")
open(os.path.join(ROOT, "figures", "fig_blueprint.tex"), "w").write("\n".join(out) + "\n")

# ---- the table ----
def tt(name):
    return r"\texttt{%s}" % name.replace("_", r"\_")

rows = ["% Generated by figures/make_blueprint.py from lean/blueprint/src/content.tex; do not edit.",
        r"\begingroup\footnotesize\setlength{\tabcolsep}{4pt}",
        r"\begin{longtable}{@{}r>{\raggedright\arraybackslash}p{0.33\textwidth}l>{\raggedright\arraybackslash}p{0.39\textwidth}@{}}",
        r"\caption{The nodes of the blueprint, numbered as in \cref{fig:blueprint}. For a node checked by the Lean kernel the last column gives its principal declaration, in the namespace \texttt{Contextuality.Pauli}; the blueprint lists all $%d$ declarations. For the others it says how the result is established and, for a computation, which separately written program checks it (paths relative to \texttt{code/elliptic} for the elliptic quadric).}\label{tab:blueprint}\\" % n_decl,
        r"\toprule", r"& statement & in the paper & how it is established \\", r"\midrule", r"\endfirsthead",
        r"\toprule", r"& statement & in the paper & how it is established \\", r"\midrule", r"\endhead",
        r"\bottomrule", r"\endfoot"]
for n in nodes:
    if n["ok"]:
        how = "Lean: " + tt(n["how"])
    else:
        how = "by hand" if n["how"] == "hand" else "certified computation"
    if n["note"]:
        how += (" (%s)" if n["ok"] or n["how"] == "hand" else ": %s") % n["note"]
    rows.append(r"%d & %s & %s & %s \\" % (n["no"], n["title"], n["place"], how))
rows += [r"\end{longtable}", r"\endgroup"]
open(os.path.join(ROOT, "figures", "tab_blueprint.tex"), "w").write("\n".join(rows) + "\n")
print(f"{len(nodes)} nodes, {len(edges)} edges; {n_lean} in Lean ({n_decl} declarations), "
      f"{sum(n['how'] == 'hand' for n in nodes)} by hand, {sum(n['how'] == 'comp' for n in nodes)} certified computations; "
      f"graph {W * S:.1f} cm wide")
