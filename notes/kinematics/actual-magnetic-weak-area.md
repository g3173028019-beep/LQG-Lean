[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Physical analytic subarcs, total magnetic modes, and the vacuum-only weak area test

## The graph reduction that was missing

On an arbitrary charted Hausdorff spatial three-manifold in the regular analytic arc class, a finite list of queries can consist of overlapping, reversed, repeated and crossing paths. First build the common geometric graph. For each actual independent support choose its oriented physical subarc. The holonomy of every original arc is a finite ordered signed word in these subarcs. A representative's orientation is explicitly composed with the orientation in the query. This identity holds pointwise in every further finite chart containing the queries and the chosen subarcs; the later graph may have introduced different internal cut points. On the Kolmogorov cylinder measure this promotes to an a.e. identity for **each finite family**, with no unjustified uncountable intersection.

For the chosen subarcs, and not for the overlapping queries, the true Haar product law follows from a no-reuse finite spatial projection circuit. Consequently the ordinary SU(2) graph Hilbert space embeds isometrically by reading the actual arcs. Pulling back the arbitrary query cylinder along its physical signed words gives a continuous function of the independent subarcs; finite graph Peter–Weyl uniform density and totality of continuous cylinders then give a norm-dense span of actual magnetic states in the whole AL Hilbert space. The set of all such graph presentations need not itself be an orthonormal basis.

## An actual all-graphs area-zero result without assuming a global area basis

For a non-vacuum magnetic product in one of the preceding presentations choose one subarc carrying j>0. A small coordinate-plane disk cuts exactly that open edge, once transversally, and misses every other edge even at its endpoints. It gives the positive eigenvalue √(j(j+1)) in units of 8π|γ|ℓP². This is the finite graph SU(2) area operator acting on its genuine Peter–Weyl state, not a surrogate nonnegative weight selected by hand. The graph inclusion is isometric, and the input and output may both be regarded as vectors in the one continuum AL Hilbert space. No operator on that whole ambient Hilbert space is required for this test.

For every such disk and magnetic vector T, impose the weak condition ⟨A_disk T,ψ⟩=0. Any nonconstant T has a private disk with positive eigenvalue, so the condition annihilates its coefficient against ψ. All-zero labels instead give the *same* normalized constant vector Ω on every presentation. The finite-graph Schur inner product shows nonconstant states are orthogonal to Ω, including for the selected purposes when other, differently embedded, graph presentations can agree. Since the span of the physical magnetic states is dense, ψ=⟨Ω,ψ⟩Ω. Conversely any multiple of Ω passes every private-disk test. This is an exact characterization of the joint weak kernel on normalizable vectors of the kinematical AL space.

The statement is stronger than “assuming a complete global spin-network basis and a continuum area operator, the joint kernel is the vacuum”: neither assumption is needed for the weak finite-mode test. It does **not** prove a common invariant domain or self-adjointness for all continuum surfaces, that every global area operator is well-defined at an arbitrary multiple vertex, a Dirac commutant, or a physical vacuum. If a symmetric global area extension realizes these finite mode actions then its simultaneous zero vectors must lie in this line.

## Verification

Native stock Lean 4.37.1 receipts:
- `AnalyticMeshManifoldMagneticWords`: signed physical-subarc decomposition on every finer sample (df90f188…).
- `AnalyticMeshManifoldNamedHaar`: genuine ambient spatial no-copy circuit for a named family of independent arcs (5e0c5a30…).
- `AnalyticMeshManifoldMagneticPuncture`: chart-admitted separating disk, positive spin on the same physical coordinate, and exact interior-puncture spectrum (e58c3393…).

Ordinary Mathlib source only, not compiled while pinned dependencies remain unavailable: `AnalyticMeshManifoldRealMagneticAL` (finite physical reconstruction and dense magnetic span), `AnalyticMeshManifoldRealCylEmbedding` (full probability-sample product Haar, norm-preserving graph inclusion), and `AnalyticMeshManifoldRealWeakArea` (finite-operator test, vacuum line). Global functional analysis is not a native Lean receipt. No full build run.
