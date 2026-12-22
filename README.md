# Quadratic reset bounds via directed orbital graphs

[**Read the paper**](output/pdf/Orbital-reset-bounds.pdf) · [LaTeX source](manuscript/paper.tex) · [Lean 4 proofs](verification/README.md) · [Verification records](verification/evidence/README.md)

A reset word sends every state of a deterministic complete automaton to the same state. How long can a shortest reset word be when the permutation letters act transitively?

## Main result

Suppose a synchronizing automaton on $n\ge 3$ states has permutation letters that generate a transitive group, and every other letter has rank $n-1$. Its reset threshold satisfies

```math
\operatorname{rt}(\mathcal A) \le 1+n+(n-3)\left(n-1+\left\lfloor n/2\right\rfloor\right).
```

Counting the sets that require long extensions gives a stronger asymptotic estimate,

```math
\operatorname{rt}(\mathcal A) \le \frac32 n^2-\frac12 n\log_2 n+O(n).
```

Each defect-one letter gives an edge from its missing output to its repeated output. The proof tracks the graph formed by the images of these edges under permutation words of increasing length. We count each strongly connected component once and give it one extra unit if it is a source or a sink. After the weak components stabilize, this count drops by at least two at every unfinished step.

The paper also treats singular letters with one nonsingleton fibre of arbitrary size. Write $d$ for the directed diameter of the action of the permutation letters on **states**. In this class the reset bound is subquadratic when $d=o(n)$. The Černý bound follows if $d\le \lceil(2n+2)/5\rceil$ or the minimum letter rank is at most $(\sqrt{3}-1)n$. These results apply to the stated classes of automata.

## Read and reproduce

* The [full manuscript](output/pdf/Orbital-reset-bounds.pdf) includes a relaxation of the block condition in Section 6. The [LNCS version](output/pdf/Orbital-reset-bounds-LNCS.pdf) presents a shorter treatment of the same main results. They share the [bibliography](manuscript/references.bib) and most of their source.
* The [theorem index](verification/README.md#reading-the-statements) maps the mathematics to Lean. The elementary bound on words over the original alphabet is in [Labelled.lean](verification/Labelled.lean). See [Saving.lean](verification/Saving.lean) for the finite inequality behind the logarithmic saving and [Fast.lean](verification/Fast.lean) for the diameter estimate.
* Lean checks the main finite inequalities. The asymptotic deductions, the journal version's Section 6, the examples and the algorithmic analysis are paper proofs. The [reset-word constructor](verification/construct.py) and [finite checks](verification/stress.py) are separate Python programs.

For the PDFs, install the packages in the [typesetting instructions](manuscript/README.md). For the proofs, install Git, Python 3.10 or later and [elan](https://github.com/leanprover/elan). The two builds are independent. From the repository root run

```sh
python manuscript/build.py --target all --strict
```

```sh
elan toolchain install leanprover/lean4:v4.35.0
python verification/verify.py --bootstrap --fresh
```

The first proof build downloads the pinned dependencies. The [supplement](verification/README.md) explains how to replay the exported terms with a second checker, run the finite tests and construct a reset word from a transition table.

## Status

Research manuscript for review. The [AI disclosure](manuscript/disclosure.tex) describes the contributions of OpenAI Codex and Google Gemini 4 Neon. The manuscript has no author byline in this version. No peer review or acceptance is claimed.
