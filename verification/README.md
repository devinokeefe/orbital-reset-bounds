# Lean 4 supplement

This directory is a stand-alone Lake project for *Quadratic reset bounds via directed orbital graphs*. All project sources, dependency pins, the reproducibility driver and the finite checks are included. All results about automata and graphs used in the formalization are proved here. The supplement is independent of the TeX build.

## Reproduce the proofs

Use a fresh extraction. You need Git, Python 3.10 or later, and [elan](https://github.com/leanprover/elan) with the pinned Lean release available on PATH. The Python programs use only the standard library. The first run downloads public dependencies and the Mathlib cache and needs a working internet connection. Allow several GB of free space. On Windows, use a short path such as a directory directly under a work drive. The driver enables Git's long-path option for its child processes. If your Python launcher is called **py** or **python3**, substitute that command below.

Run from this directory.

~~~sh
elan toolchain install leanprover/lean4:v4.35.0
python verify.py --bootstrap --fresh
~~~

For subsequent runs in the same project, **python verify.py** checks the pins, rebuilds changed modules and inspects the theorem axioms. Add **--fresh** to replay the roots and their imports with Lean's own kernel. A fresh replay and a fresh checkout are different checks. To repeat the latter start in a new directory without a .lake tree. Avoid running lake update, which can resolve new dependency versions. The driver can also be invoked as **python verification/verify.py** from the package root.

The driver checks the compiler commit, Lake manifest, Git revisions and working tree status of the specified dependencies. Bootstrap fetches each hash with Git, then retrieves the cache for the actual Mathlib imports. The ordinary commands after dependency setup are

~~~sh
lake build
lake env lean Audit.lean
lake env leanchecker --fresh --verbose Saving
lake env leanchecker --fresh --verbose Five
lake env leanchecker --fresh --verbose Fast
~~~

The three roots cover every proof module. The audit imports all three and prints the axiom lists of 209 named theorems and lemmas in the 15 proof modules. The script compares the outputs with that inventory, requires the main targets, and accepts only **propext**, **Classical.choice** and **Quot.sound**. The project is classical. Neither a source scan nor a successful elaboration alone is a full check of the mathematical statement.

### Independent kernel check

The separate [Nanoda checker](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) is optional for building the paper. These are the steps used to reproduce the additional proof-term check. Start in this directory with a Rust toolchain, Cargo, its required native linker and a fresh sibling path. The tested Rust installation was 1.99.0. Git checkout by hash and the tracked Cargo.lock pin the source and crate versions.

~~~sh
git init ../nanoda-check
git -C ../nanoda-check remote add origin https://github.com/ammkrn/nanoda_lib.git
git -C ../nanoda-check fetch --depth 1 --no-tags origin 7aa17cf6d5aca6a298db935f5a317076db2d1e25
git -C ../nanoda-check checkout --detach FETCH_HEAD
git -C ../nanoda-check rev-parse HEAD
cargo build --manifest-path ../nanoda-check/Cargo.toml --release --locked
python verify.py --nanoda ../nanoda-check/target/release/nanoda_bin
~~~

Append **.exe** to the binary name on Windows. The path is relative to the invocation directory. The flags **--bootstrap**, **--fresh** and **--nanoda PATH** can also be used together. The checker path is supplied by the verifier. Compare the printed source revision from Git with the reference revision. A binary digest identifies a build on a particular toolchain and platform, not the authenticity of arbitrary binaries.

The driver runs the pinned **lake env leanexport** on the exact names from Audit.lean and supplies the JSON Lines export to Nanoda 0.4.33. See **.lake/independent/** for proofs.jsonl, nanoda.json and statements.txt. The configuration permits the same three axioms, treats unexpected axioms and unknown print targets as hard errors and enables the natural-number and string extensions. The script requires a successful checker response and compares the *names* of all independently printed theorems with the audit inventory. As a negative control the driver reruns the checker with no axioms permitted and requires rejection of the same export for a specific axiom. The printed types can be inspected separately. The pretty-printer omits proof bodies by design. The export contains the proof terms. The replay covers the dependency closure of the selected declarations, not all of Mathlib. It provides an independent kernel implementation. Readers must still inspect the correspondence of the statement with the intended mathematics.

## Reading the statements

All names in the table are in the namespace **Orbital**. The paper has section numbering in the journal build and continuous theorem numbering in the conference build, so this map uses mathematical descriptions.

| File | Principal results | Interpretation |
|---|---|---|
| CernyPartial.lean | Reach.drop, weak_stable, orbital_radius, short_split, equal_size_split, reset_bound_balanced, reset_bound_transitive_defect_one | Core two-unit decrease, weak stability by \(n-1\), generic radius, block escape, original defect-one theorem on transformations. |
| BlockBound.lean | weak_equipartition, reset_bound_blocks, componentBound_le | Equal terminal sizes, count the possible union sizes and absorb the surcharge. |
| Labelled.lean | group_cut, labelled_bound_blocks, labelled_bound | Converts the transitive group hypothesis into the cut property and returns an existential word on the input alphabet. **labelled_bound** is the exact elementary bound asked about in the paper. |
| Star.lean | reach_set, star_radius | Forward routing from several tails and radius with \(h\) predecessors at a head. |
| Extension.lean | balanced_of_blocks, reset_bound_at, reset_bound_entering | Individual-block balance implies balance of unions. An arbitrary valid radius can be used, with synchronization or one block. The explicit estimate follows by the star bound. |
| Kernels.lean | kernel_balanced, reset_bound_kernels, labelled_kernel_bound | The single-multiple-output condition gives all required arcs and balance. |
| RankBound.lean | rankBound_at_defect_one, rankBound_mono, labelled_rank_bound, labelled_cerny | Bound \(F(n,r)\) and the integer rank criterion. |
| Five.lean | radius_five | Upper bound \(n-1+b\) for size five. |
| Ideals.lean | Reach.cuts_bound | Code nonempty proper initial sets in a nonsymmetric finite preorder. |
| Accounting.lean | exit_cuts, reset_bound_cutoff | Escape the initial sets on a fixed cardinality layer and charge all layers together. |
| Saving.lean | residual_potential, finish_bound, labelled_saving | The finite cutoff formula including its already-finished case. |
| Point.lean | PointDiameter.merges, .radius, .rounds, .radius_rounds, .radius_small_blocks | Strict decrease of strong components at diameter, propagation, dyadic rounds and small last block. |
| Joint.lean | Reach.ends_mono, PointDiameter.declines, .total, .joint, .joint_star, point_cerny_arith | Combined strong, extreme and weak counts and the arithmetic for a middle cost of at most \(n\). |
| Extrema.lean | Reach.separate_growth, .simultaneous_growth, .weight_drop, PointDiameter.fifths, reset_bound_point, labelled_point_cerny | The five-unit decrease, the radius estimate \(\rho+b\le d+\lfloor(3n-2)/5\rfloor\), and the criterion \(5d\le2n+6\). |
| Fast.lean | PointDiameter.split, .grow, reset_bound_fast, labelled_fast | Agreement refinement, the common budget \(4d+1+v(d+1)\) when \(n<d2^{v+1}\) and its reset consequence. |

**Conventions worth checking.** A state type has an instance of Fintype. The labelled interface imposes no finiteness assumption on the alphabet. A word is a list of symbols read left to right with foldl. Repeated symbols inducing the same map are harmless. Short A k f means that a positive-generator word of length *at most* \(k\) realizes \(f\), allowing the empty word. Inverse bijections can be used to reason about preimages and subgroup closure. They are available as single letters only if supplied in the generating alphabet. In this context the original internal name **rank_one** concerns defect one, not a constant map.

**Reach.Extends R S** means the relation of \(R\) is contained in the relation of \(S\). The name **strong** denotes directed reflexive and transitive reachability. Its blocks are mutual-reachability classes. **finalWeak** uses depth \(n-1\), proved sufficient for all later words. The names **radius** and **starRadius** denote numerical upper bounds. The formal conclusion is containment of final weak reachability in directed reachability by the claimed time. The reverse containment holds automatically. A labelled diameter assumption supplies actual words made only of bijective symbols, including the empty word when applicable.

**Scope.** The rank-sensitive theorems accept a designated singular label. Select one of minimum rank in the paper. The inputs to **labelled_cerny** are integral, with \(r(2n+r)\le2n^2\) equivalent for positive \(n\) and nonnegative \(r\) to \(r\le(\sqrt3-1)n\). In **labelled_point_cerny** the criterion \(5d\le2n+6\) is equivalent to \(d\le\lceil(2n+2)/5\rceil\) on integers. The time parameter in the formal rounds starts at zero, corresponding to \(k=1\) on paper. Natural-number subtraction is truncated. On the paper's stated ranges all relevant differences are nonnegative. The formal rounds theorem with a truncated excess count is paired with the separate small-block result.

The proof of the cutoff count uses reachable preimages whose final size is the starting size. The paper gives a direct proof with suffixes that also justifies the algorithm. The same quantitative conclusion follows. The Lean text proves the finite inequalities used for asymptotics. The earlier stabilization time \(n-b-1\), the membership-quotient corollary, the full two-degree refinement, the replacement of the final routing cost by \(\min(r,d)\), the monoid and reachability applications, the examples, the algorithms and the real-variable limit calculations are proved in the manuscript. No executable word extractor is claimed for the classical existential Lean theorems.

## Executable checks

All checks below are separate Python programs. Use Python without optimization so that assertions remain active.

~~~sh
python examples.py
python construct.py
python stress.py
python stress.py --construct
~~~

The stress program enumerates preorders, eligible changes of preorder with a component merger, directed graph growths and small automata. For the changes, it takes each old relation up to permutation, all labelled new relations coarsening it and all permutations mapping old relations into new ones. Transitivity of the latter family is equivalent to existence of a transitive set of eligible generators. This checks the five-unit decrease even outside the example families.

The final command includes the preceding finite enumeration and additionally cross-checks the constructor against exact forward subset search for the tested one-point automata. It is the most time-consuming command. None of the computational checks is an axiom or premise of the proofs.

**construct.py** implements the two truncated breadth-first searches on ordered pairs from the paper. Given a JSON file consisting of an array of rows, one row per letter, it outputs a reset word as zero-based row indices. Rows label the images of states \(0,\ldots,n-1\). For example, put the following line in table.json and run **python construct.py table.json**.

~~~json
[[1,2,3,0],[0,1,2,0]]
~~~

This is a four-state Černý automaton. The result has length nine and takes all states to one state. The time analysis on paper uses array-indexed tables. The Python prototype uses dictionaries and sets with expected constant-time lookups. The code targets transitive permutation letters and one-point singular maps. It rejects multiple nonsingleton fibres even if a separate abstract balance argument happens to work.
