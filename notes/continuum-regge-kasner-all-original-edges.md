[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A genuinely curved compact vacuum Regge–Kasner branch stationary in every original simplicial edge

**Result.** Fix a nonflat expanding Kasner metric on a compact regular
proper-time interval, with the three nonzero, finite circumferences of a
spatial torus prescribed at one reference time. For all sufficiently large
n there is an actual Lorentzian four-dimensional triangulated solution of
the **unrestricted interior squared-edge equations of the zero-cosmological-
constant, no-matter Regge action**. All four physical extents stay fixed
up to the last straddling time step. With comparable adaptive steps
h₀=ε/n (ε small and fixed) the three circumference momenta/positions
and the six measured normal-plane Riemann sections converge at O(n⁻²)
on compact regular times; the latter are nonzero for a nonflat Kasner
triple. Metric data/solution are homogeneous; *the permitted variations
in the stationarity assertion are not*. No stability against general
inhomogeneous initial data, uniqueness in full edge space, approach to a
singularity, quantum sum or continuum LQG dynamics is claimed.

Gentle's rectangular model and previous 3+1 Regge numerical comparisons:
[A. P. Gentle, 1208.1502v1, §§3–5](https://arxiv.org/abs/1208.1502v1),
[Gentle and Miller, gr-qc/9706034](https://arxiv.org/abs/gr-qc/9706034).
The analytic constrained branch used below is derived in
continuum-kasner-action.md and continuum-kasner-discrete.md. Its original
scope was three spatial rows and the lapse/strut row of the prism action.
Neither a small GR-sampled residual nor an assumed symmetry truncation
proves that the omitted simplicial rows vanish. This note supplies that
last step; it is not a priority or a correction-of-the-literature claim.

## Original four-simplices, not a tensor-product action

In each fixed Minkowski chart the sixteen corners have t=0,h and the
three spatial coordinates independently ±l_i/2 at t=0 or ±u_i/2 at
t=h, where l_i=Q_i/n, u_i=Q'_i/n. The actual convex slab is the
intersection of the corresponding eight linear halfspaces. It is
combinatorially a four-cube. Pull its vertices in an inclusion-compatible
lexicographic order: cone from the least vertex to the three-dimensional
opposite facets and recurse there. This gives exactly the 24 maximal
inclusion chains of the coordinate subsets (one coordinate is added at
each step). This pulling triangulation works in the affine realization
itself, not just in a parameter cube. Its restrictions are the same
pulling triangulations on common marked faces. Use that rule on every
block of an n³ periodic grid (n≥3, and more than one time layer).
Torus translations preserve the four primitive edge orbits per slab
(three at each spatial level and one of time-struts).

A technical benefit of h₀=ε/n is the absence of accidental null faces in
the *subdivision*, as well as timelikeness of the primitive struts. On
the regulated branch cε≤nh≤Cε on a compact time interval and Q_i≥q*>0;
n(u_i−l_i)=O(n⁻¹). In the n-rescaled unshifted rectangular template the
successive difference vectors of any simplex subface have mutually
disjoint coordinate supports. Their Gram is diagonal. A difference
containing any space axis has squared length ≥q*²−(Cε)²; a pure time
difference has squared length ≤−c²ε². Take Cε<q*/2, then use the O(n⁻¹)
perturbation and the finite list of supports. Full four-simplices have
negative determinant, all proper face Gram matrices are nondegenerate,
and no null-angle prescription is needed. The tower does include
timelike tetrahedra: there is no claim about the all-spacelike EPRL sector.

## Why arbitrary individual diagonals really have zero field equation

In fixed causal type, the Lorentzian Schläfli identity gives each raw
interior squared-edge equation as a signed sum of the incident proper
triangle area derivatives times their true deficit; choose the ordinary
fixed-intrinsic-metric boundary term at the time ends. Interior equations
do not depend on the outer time bookkeeping. Intrinsic subdivision of a
flat block produces zero defect except on the triangles lying in the
original two-dimensional hinges. On both subtriangles of any one such
hinge, the oriented normal-plane holonomy/deficit is identical. A local
meridian deforms across their diagonal without crossing any other
curvature. In particular, an artificial interior edge belonging to
no original two-face has zero row without a symmetry argument.

For a staircase edge A⊂B, the smallest original face containing it has
dimension |B−A|. The local raw edge counts of dimensions one to four
are 32,24,8,1. The 9 edges of dimensions three or four meet no curved
two-hinge triangle. For dimension two there is exactly one original
quadrilateral. In a spatial rectangle both subtriangles are right and
each derivative with respect to the squared diagonal already vanishes.
A **timelike hinge is generally not a rectangle** and that shortcut
would give the wrong separate rows. In its intrinsic 1+1 plane it is an
isosceles trapezoid of width L=l_i below and U=u_i above. Its proper
central lapse H²=h²−Σ_{j≠i}(u_j−l_j)²/4; its side strut and chosen
diagonal have squared lengths m=−H²+(U−L)²/4, d=−H²+(U+L)²/4,
respectively. Thus d−m=UL while A_−=HL/2, A_+=HU/2. The true Lorentz
area derivative of a timelike triangle at fixed other squared edges x,m
is (d−m−x)/(16A). On the complete quadrilateral these terms are

        ∂_d A_− = +(U−L)/(8H),       ∂_d A_+ = −(U−L)/(8H).

They cancel with exactly the same *nonzero* weight where this hinge
is curved. No curvature cancellation is inferred merely from a zero
scalar. This does not extend to the different two-curved-factor matter
product source (continuum-regge-double-curved-edge.md).

Only the primitive translation orbits remain. Vary h with endpoints held
fixed. Added diagonal terms vanish by their own equations just proved;
the resulting equation is n³(−2h) times the single original strut row
since dm/dh=−2h. Hence every strut vanishes on the actual constrained
branch. Next vary one circumference at one level; adjacent strut and
all diagonal rows are already zero and the original spatial row enters
with nonzero factor n³·2Q_i/n². Therefore all primitive rows vanish
individually, as do all mixed and body diagonals. Equivalence follows
from the equality of full and prism action on embedded slabs: zero fresh
bulk deficits, additive areas on original hinges, same time-boundary
completion. This is stationarity in the full length space, not a
symmetric Hessian or a statement that all solutions stay homogeneous.

## What the curved solutions measure

The piecewise-flat metrics before and after each pulling subdivision are
isometric, so linking loops and the *same projected dual areas* used in
continuum-kasner-holonomy.md have exactly the same readings. In particular
the three spatial rotations give k_jk=(v_jv_k/Qbar_jQbar_k)atan(z)/z
where z=b_jb_k/sqrt(1−b_j²−b_k²), b_i=v_i/(2n). The other three are
true adjacent Lorentz boosts 2[atanh b_{i,+}−atanh b_{i,−}] divided by
their projected dual areas. The common-endpoint Legendre expansion in
that note supplies the required cancellation between adjacent clocks;
one may not independently differentiate O(h²) position errors.
Together they give R_jkjk→p_jp_k/T², R_0i0i→p_i(1−p_i)/T² in an
orthonormal frame, with O(h₀²+n⁻²) error at common interior time nodes
after interpolation of staggered spatial readings. For the nonsymmetric
Kasner triple p=(−2,3,6)/7, the spatial coefficients are (18,−12,−6)/49
and the electric tidal coefficients their negatives. The reconstructed
Kretschmann readout tends to 576/(343 T⁴). No square of distributional
delta curvature is taken.

## Finite checks and scope of formalization

The companion independent Python certificate enumerates the actual 16
Minkowski vertices, 24 original four-simplices, all faces and their
exact Gram determinants on one off-shell, fully anisotropic slab. It
checks the total triangulated four-volume against the independent
cross-section integral (12606461/4194304). All 12 mixed-plane hinge
diagonal pairs have two separately nonzero raw contributions; one
explicit pair is ±√246/492. All 12 spatial pairs vanish separately and
9 higher diagonals couple to no original hinge. Three independent wall
Gram squared quarter-deficit tangents are 3/20992,1/16064,1/1728.
This is an incidence/sign check, not an on-shell numerical evolution
or a substitute for the all-gluings argument above.

Stock Lean 4.37.1 leaf ReggeKasnerAllOriginalEdges freshly compiled,
source SHA256 091267bb35eb1f1ab7a2e789e77c0630cf220220eea5f8651c2390e89d03b6d8.
It checks exhaustive comparable-pair counts, the general exact
cleared diagonal derivative and the nonflat physical coefficients.
The full Lorentzian triangulation, Schläfli, uniform stationarity
and convergence proofs are analytic as indicated above, not an end-to-end
Lean theorem.
