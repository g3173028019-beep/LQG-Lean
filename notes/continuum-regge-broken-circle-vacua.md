[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Two actual nonuniform four-dimensional vacua on one boundary, beyond the fibre-symmetric ansatz
The prismatic origin of the two 2%-contraction vacua might suggest their
nonuniqueness disappears as soon as the boundary ceases to be invariant
under the circle translations. Here it does not. Break that very symmetry
using actual measured boundary triangles. Re-solve every original interior
edge variation without any ansatz or homogeneous lapse, both at finite
amplitude and to second order at the two parent geometries. The same
zero-mean boundary perturbation speeds up the mean clock on one geometry
and slows it down on the other.

## True Dirichlet data, full equations and a finite certificate
Use the n=4, 48-four-simplex Lorentzian bipyramid mesh of
continuum-regge-killing-full-fold-quantum.md. Keep the 2%-contracted
circumference data and all original boundary edge squares of that
experiment, EXCEPT the three horizontal equatorial edges on each
circle layer j. Their three squared lengths, originally 3, are all
set to 3+u cos(πj/2). In particular the equatorial slanted diagonals
remain independently fixed at their original lengths. These are actual
marked boundary geometries that no longer admit the original primitive
circle translation; no change of coordinate lapse can turn their four
measured triangle areas into one constant. We do not claim to have
classified all accidental isometries of an unmarked polyhedral region.

At u=.001 solve for all four separate horizontal timelike AB squares
and all four slanted AB squares. Do NOT impose the prismatic equation
b=a+1/n² or translate one unknown sector around the circle. For each
true timelike interior triangle containing any free edge, assemble its
actual deficit as 2π minus the sum of all incident simplex dihedrals.
For a 4-simplex with Gram g from its independent squared lengths,
the angle at the triangle complementary to normals i,j is
 atan2(sqrt(m_ii m_jj−m_ij²),−m_ij),  m=N g^−1 Nᵀ.
All contributing normal planes have verified positive Euclidean
signature. Multiply the proper area gradient by the resulting exact
deficit and sum at each free link. Keeping δ d²A along with dA dδ
yields the full 8-by-8 Jacobian. All other triangle areas are
independent of these free coordinates, including all boundary areas.
Each computed point is certified by an eight-dimensional interval
Newton/Krawczyk map for these original rows, not by an unconstrained
least-squares fit or a sampled continuum solution.

Both full boundary-value problems have a unique exact root in the
respective simultaneous raw square-coordinate boxes of radius 2e−10.
Upper bounds on ||1−C J||_infty are .22242 and .01799; centre
corrections <4.9e−14 and 2.3e−13. The true horizontal clock lengths
at the four distinguished layers are, to the displayed precision,
 short: 3.883251253, 3.883253690, 3.883256107, 3.883253690;
 long:  3.938990028, 3.938988780, 3.938987531, 3.938988780.
Each approximation above is within 6e−10 of the exact clock, with
the strict within-branch max−min >4.85e−6 and >2.49e−6, respectively.
Their difference is measured in original proper time, not read from an
auxiliary continuum observer. The two geometries have exactly the
same full nonsymmetric boundary. The certified Jacobians also make
both solutions persistent on an open set of nearby induced boundary
data by the IFT. We do not use this finite box to infer a generic
symmetry-free continuum-limit theorem.

## Quadratic gravitational backreaction of a zero-mean boundary modulation
Independently differentiate all eight original bulk gradients at u=0.
With x the vector of free original squares, g(x,u)=0, H=g_x:
 H x' = −g_u;
 H x'' = −D²g[(x',1),(x',1)].
These equations are solved with a directed enclosure for H^−1.
To evaluate the right sides use the actual simplex edge Gram g0+s h:
its inverse derivatives are −g0^−1 h g0^−1 and
2g0^−1 h g0^−1 h g0^−1. For angle θ=acos(−z), z=m_ij/sqrt(m_ii m_jj),
 θ'=z'/sqrt(1−z²), θ''=z''/sqrt(1−z²)+z(z')²/(1−z²)^(3/2).
Combining with signed Heron area derivatives includes both the already
curved background and quadratic shape redistribution. Finally
 l'_j=−x'_j/(2l), l''_j=−x''_j/(2l)−(l'_j)²/l .
The cyclic half-period translation interchanges u and −u. Local branch
uniqueness at the two symmetric roots therefore makes the mean clock
an EVEN analytic function; there is no linear shift in its mean.

The actual first responses of the individual clocks are opposite on
the two branches:
 short: (−.00243112234,0,+.00243112234,0),
 long:  (+.00124891008,0,−.00124891008,0).
More importantly the genuine quadratic mean response has opposite signs:
 mean_l_short(u)=3.88323016736… + 23.53889994… u² + O(u⁴),
 mean_l_long(u) =3.93899874871… −  9.96649332… u² + O(u⁴).
The independent finite-u roots above display the same difference and
are not used to estimate these Taylor coefficients (the derivatives
are independently calculated). This is pure-gravity backreaction on a
nonuniform finite boundary; no stress tensor for auxiliary matter was
added. The eventual circle refinement of the earlier *homogeneous*
box and its one-loop measure tests do not, by themselves, extend this
new fixed-four-layer nonlinear result to all resolutions.

Receipts: continuum-regge-killing-broken-boundary.py, assembly,
full finite-amplitude roots and outward inclusions; continuum-regge-
killing-broken-jacobi.py, true angle/Gram second variations. This is
a computational/analytic certificate, not a claim that all eight
nonlinear transcendental equations are Lean formal theorems.
