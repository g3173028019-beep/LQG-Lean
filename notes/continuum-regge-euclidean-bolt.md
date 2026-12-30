[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual measured black-hole bolt, its finite Euclidean period and the classical replica area term

On the genuine nonextremal Schwarzschild or RN conformal metric/lapse
solution *through* the measured redshift zero, take the Euclidean-time
version of the prism construction and identify the time sheets at that
zero. The limiting period is fixed independently by the real Regge
hinges, not by declaring the metric to have textbook temperature.
At finite cutoff the integer-sheeted classical gravitational action
cost is already A_h/(4G) per extra sheet, where A_h is the measured
area, even when different triangles have different angle defects.
This is the classical geometric bolt mechanism established in the
continuum by [Gibbons–Hawking](https://doi.org/10.1103/PhysRevD.15.2752)
and [Bañados–Teitelboim–Zanelli](https://doi.org/10.1103/PhysRevLett.72.957).
It is not a new counting of quantum LQG horizon states.

## Find and triangulate the horizon before adding periodic time

Take the earlier through-horizon solution of the nonlinear discrete
conformal scalar constraints and independent lapse, **not** the
body-condensation result which requires a lapse bounded away from
zero. Use the PL interpolant of the actual nodal ratios N_i=w_i/y_i.
This has the same W¹,∞ O(√h) and uniform value O(h^(3/2)) estimates
as the ratio of the two affine interpolants used in the Smarr note:
the energy estimates hold at vertices, local gradient differences
satisfy the product/quotient bounds there, and smooth interpolation
errors are O(h) for gradients, O(h²) for values. The continuum
radial lapse has simple zero at the isotropic RN sphere and a strictly
positive normal derivative on an isolating collar. Therefore its
actual PL zero surface is a unique radial graph in that collar (the
one-sided radial gradients also have the correct sign across seams).
It lies O(h^(3/2)) in radius from the continuum sphere, has Lipschitz
angular slope O(√h), and its true area A_h=A_H+O(h). On every tetra
with a positive-area zero polygon the one-sided slope in the genuine
spatial metric satisfies
    κ_F=|dN_h|_(g_t) = κ+O(√h),    κ=sqrt(M²−Q²)/R_+²>0,
uniformly. If the zero exactly lies on a tetra face, use the exterior
tetra's slope. Its area is independent of that choice. A zero cannot
swallow an entire tetra in this collar for small h. No separate
cutoff boundary was imposed at an estimated horizon radius.

Clip each genuine spatial tetra to its positive-lapse portion and
triangulate the resulting flat zero polygons and prisms compatibly
(e.g. use a global pulling order of the surviving and cut vertices).
Tiny clipped pieces need not be shape-regular: the following angle
and area formulas hold on the whole convex clipped polytope and
are invariant under its triangulation. This argument does not invoke
uniform 4-simplex estimates for such potentially thin cut cells.

## Exact angle per original time sector and limiting temperature

For a Euclidean period β, divide into K≥3 sectors of duration
τ=β/K, q=τ/2. Assume q sup|grad N_h|<1, true for all sufficiently
large K on fixed compact nonextremal data. In the physical spatial
tetra use the positive constant Gram g_tilde=g_t−q²dN_h⊗dN_h.
Form the convex Euclidean region between T=−qN_h(x) and +qN_h(x)
in the product (g_tilde,dT²). On either graph every original spatial
squared chord is s_ij, and cross-graph chords are s_ij+τ²N_iN_j,
agreeing on adjacent cells. At N_h=0 both time vertices are one and
the same; identify them, triangulate the actual convex polytope
without counting any formally zero-volume duplicated simplex, and
glue K copies cyclically. This is a Euclidean Regge complex with an
actual codimension-two bolt at the measured zero surface.

At an interior point of one of its zero triangles use the original
physical proper normal coordinate s≥0, so N_h=κ_F s exactly. In
the normal Euclidean two-plane, the two rays of the single sector
are (sqrt(1−q²κ_F²)s, ±qκ_F s), each of radius s. Its interior
opening is therefore exactly 2 arcsin(qκ_F), independently of how
the rest of the tetra is subdivided. Every true bolt triangle has
the finite Regge deficit
      ε_F=2π−2K arcsin(β κ_F/(2K)).
This is not the continuum angle βκ silently substituted at finite K.

For fixed β in a compact interval, ε_F=2π−βκ+O(√h+K⁻²)
uniformly on all these genuine triangles. Thus the unique limiting
period at which *each* such defect disappears is
 β_H=2π/κ=2π R_+²/sqrt(M²−Q²),
including β_H=8πM for Schwarzschild. Semiclassical thermal regularity
then reads T=1/β_H in natural units; a particle creation calculation
is not being claimed. At fixed sufficiently fine h,K one may use a
single operational period solving Σ_F A_F ε_F=0. The left side is
strictly decreasing on the admissible interval; it has its unique
root between
 (2K/κ_max)sin(π/K) and (2K/κ_min)sin(π/K),
by monotonicity and positivity of every triangle area. These
endpoints are admissible for fine h, large K owing to the common
nonzero limiting κ_F. All residual local angles at this chosen
period vanish uniformly in the limit without assuming they were
identical at finite cutoff.

## Exact classical replica cost at any finite mesh

Use Euclidean gravitational action −Σ_H A_H ε_H/(8πG), with standard
boundary terms on the outer wall. Glue m identical copies of this
fixed Euclidean complex cyclically about the bolt, m a positive
integer. The same branch area is retained. Non-bolt hinge interiors
and outer boundary terms occur m times; local bulk electromagnetic
terms for regular fixed flux do too. A given bolt triangle instead
has total angle m Θ_F in place of Θ_F. Consequently, exactly,
  I_m−m I_1
    =−(1/8πG) Σ_F A_F[(2π−mΘ_F)−m(2π−Θ_F)]
    =(m−1) A_h/(4G).
For m≥2 the per-extra-sheet cost tends to A_H/(4G) as h→0. This
requires neither imposing local regular angles on the finite mesh
nor solving a new saddle with exterior period mβ. It is a classical
replica/conical action on specified covers, NOT a result for the
full quantum partition or the reequilibrated finite-temperature
Rényi entropy. The finite stock leaf c23e6567 checks chord/angle
normalization and sums the local action identity over arbitrary
triangulated bolts, not the analytic geometric convergence.

Exactly extremal RN is a separate case: on every compact exterior
its normalized lapse is positive and the original solution has an
infinite-distance end, not a finite interior zero surface. This
argument supplies no preferred finite angular period or finite bolt
replica term there. Taking the nonextremal continuum result first,
then approaching extremality, sends β_H→∞ while A_H/(4G) tends
to πQ²/G. This distinction is not a universal conclusion about
the quantum entropy of extremal holes.
