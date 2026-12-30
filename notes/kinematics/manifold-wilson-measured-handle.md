[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# What two actual closed loops measure in the AL vacuum

The connection distribution here is the kinematical AL vacuum, not an EPRL amplitude, a physical vacuum or a flatness constraint.

## Finite information, exact image and Haar law

Take genuine based cycles obtained from two different non-tree edges in the same connected component; the routes to their base points can overlap. Holding *every* other edge fixed, the two cycles are independent left/right translates of the two selected edge variables. The shear and inverse are pointwise. Consequently both cycles have independent normalized SU(2) Haar law even conditional on the spectator edges. No such assertion applies to an arbitrary dependent pair of loops (e.g. one repeated loop).

Put x=tr U, y=tr V, z=tr(UV) and D=4−x²−y²−z²+xyz. The actual compact character image of the pair is exactly {4−x²≥0, 4−y²≥0, D≥0}. Sufficiency is constructive even on the fibers where one factor is central. The identity D=2−tr[U,V]=4|Im(U)×Im(V)|² gives the reducibility test on this entire image, not just on a generic open set. An aligning frame depending only on U identifies D for *every* V with (4−x²)(1−|V'₀₀|²). The SU(2) Hopf radial coordinate |V'₀₀|² is uniform on [0,1]. Thus the conditional law is uniform on [0,4−x²] for noncentral U and exactly the point mass at 0 for central U. The nontrivial stabilizer strata occur as actual configurations but have zero product-Haar weight. The first nontrivial exact moments are E D=3/2, E D²=10/3, Var D=13/12. These do not rely on Gaussian holonomy approximations. The corresponding commutator moments E tr[U,V]=1/2 and E tr[U,V]²=4/3 agree with compact-group character orthogonality (see [Magee–Puder, introduction](https://arxiv.org/abs/1902.04873)). The all-spin commutator expectation already appears in `LQG/Continuum/HandleTopology.lean`; these are not new laws of gravity.

### Direct pushforward calculations (analytic note, not kernel receipts)

Writing x=2 cos α with density (2/π)sin² α dα on [0,π], the scalar Fricke deficit has Lebesgue density

    p_D(d) = 1/2 − arcsin(√d / 2)/π,   0 < d < 4.

Indeed, d given α is uniform on [0,4 sin²α]. The denominator 4 sin²α cancels the Weyl factor, and the set sin²α ≥ d/4 has α-length π−2 arcsin(√d/2). There are no endpoint atoms. Equivalently the commutator trace c=2−D has density 1/2−arccos(c/2)/(2π) on (−2,2). A single Haar link has a different distribution. A flatness-cut test of width ε in the trace therefore keeps ε/2−ε^(3/2)/(3π)+O(ε^(5/2)) of the vacuum measure for this two-cycle test. Equivalently a class angle less than r has probability asymptotic to r²/2 for a commutator, versus 2r³/(3π) for a single Haar holonomy. These are kinematic near-flat weights, not probabilities in the physical constrained state.

The joint raw trace coordinates themselves have constant Lebesgue density 1/(4π²) on the interior of the Fricke body. Indeed both independent single trace laws are √(4−x²)/(2π) dx. Given x,y, the relative imaginary-axis cosine is uniform on [−1,1] by conjugacy invariance. Thus z is uniform around xy/2 on an interval of total width √((4−x²)(4−y²)); this exactly cancels the Weyl square roots. Normalization gives body volume 4π² and the reducible boundary D=0 has zero bulk volume. This constant density is in unnormalized traces; rescaling the trace coordinates changes the Jacobian.

## Exact verification boundary

- Four stock-Lean receipts: `AnalyticMeshGaussFrickeFibers` (one common frame and commutator trace), `AnalyticMeshGaussFrickeMoments` (conditional and unconditional exact moments from the finite Haar identities), `AnalyticMeshGeometricCycleShear` (actual geometric shared-route Wilson cycles, retaining all spectators), `AnalyticMeshGaussFrickeRealization` (exact image, including central fibers). The native spatial/orbit and Gauss modules live in the adjacent note.
- Two pinned Mathlib integrations: `AnalyticMeshRealFrickeHaar` identifies the actual matrix-Haar probability law and a.e. irreducibility of an independent pair; `AnalyticMeshRealCycleHaar` transfers product Haar to genuine geometric cycles. The dependency gate remains closed and these two sources have no current Lean receipt. The explicit one- and three-variable Lebesgue densities above are derived here on paper; neither is counted as a checked Lean theorem.
