[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual nonhomogeneous Cauchy evolution of a four-dimensional curved Regge–Einstein–Maxwell sector

No prescribed curved metric is simply inserted into a probe: every interior four-dimensional squared-edge equation, as well as every Maxwell link equation, holds exactly. Remove spatial homogeneity from the Lorentzian curved factor of the earlier flux solution. Give its scale and expansion *independent smooth functions of the position around a macroscopic circle*, not one time-only scale. A solvable but genuinely coupled staggered scheme results. The potentially singular checkerboard channel is present, not set to zero. All four extents stay physical. This is a product electrovac sector of **ordinary Lorentzian Regge**, with a flat transverse two-torus. The construction does not assert propagating four-dimensional transverse-traceless vacuum gravitons or the EPRL restriction to spacelike tetrahedra.

## Original action and irregular spacetime cells

Let x be periodic of length L_X and y,z have fixed positive periods; f²=κ>0 and Λ=−κ/2. The smooth comparator is
  ds²=−dt²+a(t,x)²dx²+dy²+dz²,   F=f vol_(t,x).
The longitudinal Gauss curvature is a_tt/a, even at nonconstant x (the connection terms involving a_x cancel). Thus Einstein–Maxwell gives a_tt=−κa. In marked Gaussian time, choose arbitrary sufficiently smooth periodic a₀(x)>0,v₀(x) and any fixed time interval on which a=a₀ cos(√κt)+(v₀/√κ)sin(√κt) stays bounded above and away from zero. The geometry is locally constant-curvature in its two-dimensional factor; different marked congruences and proper subarc/flux histories are meaningful. Arbitrary unconstrained 4D tensor initial data have not been supplied.

Set h=L_X/N with N odd, τ comparable to h with small fixed ratio, spatial torus spacings comparable to h. For every individual cell i, give lower/upper spacelike chords l_(n,i)=h a_i and l_(n+1,i) and its two equal timelike slants proper time τ. In its own flat 1+1 development the two future clock vectors differ by boost ξ_(n,i): a Lorentzian isosceles frustum. Therefore l_(n+1,i)=l_(n,i)+2τ sinh(ξ_(n,i)/2), and its two oriented triangles along P_iQ_(i+1) have areas
      A_n^−(i)=τ l_(n,i) cosh(ξ_(n,i)/2)/2,
      A_n^+(i)=τ l_(n+1,i) cosh(ξ_(n,i)/2)/2.
Adjacent unequal frusta glue exactly along the common timelike slant; successive strips glue on the same individual spacelike chords. They need no embedding into one global flat frame. The signed turn of a base chord relative to either bounding clock is half the cell rapidity. Developing and composing around vertex (n,i), the true curvature rapidity is
      δ_i=[ξ_(n,i)+ξ_(n,i−1)−ξ_(n−1,i)−ξ_(n−1,i−1)]/2.
For the spacelike transverse torus use right triangles, and interleave each triangle pair by the six complete product shuffles. All nontrivial holonomies lie on the transverse spacelike triangles at a base vertex. As in continuum-regge-eprl-full-electrovac.md the only independent pure transverse primitive squared edges see a nonzero area derivative, with exactly the right-triangle cotangent weight. The parallel background two-form and its Hodge dual are closed across every seam and give every original Whitney-Maxwell row zero. Its stress minus Λg acts only in the Euclidean transverse inverse metric. Its independently varied ten-edge contractions at each simplex therefore select the same two pure orthogonal transverse steps. Over each surrounding base triangle, the two transverse triangle ranks contribute four product-shuffle incidences, independent of which of its three base vertices was selected. Thus the *full independent edge equations* reduce exactly, as a property of the candidate rather than a pre-variation truncation, to
      δ_i=−κ D_i,      3D_i=A_n^−(i)+A_n^+(i)+A_(n−1)^+(i)
                            +A_n^−(i−1)+A_(n−1)^−(i−1)+A_(n−1)^+(i−1).
All other length derivatives vanish individually. Small enough fixed τ/h ensures nondegenerate faces on each compact regular strip: every normalized spatial projected direction is bounded away from zero unless purely temporal, and the finite lists of limiting minors for orthogonal time/three-spatial frusta are nonnull when the timelike leg is uniformly shorter than any independent spatial leg. Their actual normalized offdiagonals are O(h). The mixed causal type is allowed here.

## The neighbor term, checkerboard, and exact solve

Set w_i=ξ_(n,i)/h, v_i=ξ_(n−1,i)/h, U(b)=2sinh(hb/2)/h, C(b)=cosh(hb/2); a_next=a+τU(w), a_prev=a−τU(v). Let S shift to i−1. With pointwise products define
 H=(τ/6)[(3a+τU(w))C(w)+(3a−τU(v))C(v)],
 W=(τ/6)[(a+τU(w))C(w)−(a−τU(v))C(v)] .
Then the exact equations are
      w=v−κ[H + D W],    D=(I+S)⁻¹(I−S),     a_next=a+τU(w).
The neighbor imbalance W is precisely (A_n^+−A_(n−1)^−)/(3h). It arises because a fixed diagonal puts different triangle counts to the left and right of a real vertex. Running the previous homogeneous ODE separately at each spatial cell would miss it and would fail the original edge rows. For odd N, D=Σ_(j=1)^(N−1) (−1)^j S^j, with ||D||∞=N−1. No uniform inverse is assumed. Even N has a literal alternating null mode in I+S and is not asserted by this proof.

On a fixed bounded regular set of a,v,w, U,U' are bounded, C=1+O(h²) and C'=O(h²). In H and W the partials in w,v are O(τ(τ+h²)); H_a=O(τ), W_a=O(τh²). Hence, despite N=O(1/h), the map for w has derivative norm O(τ) when τ is comparable to h. Initially at w=v, its distance from v is O(τ+Nτ²)=O(τ). Thus on a fixed bounded regular margin the solve is a contraction into a ball of radius Cτ, and it has a unique nearby real solution at each step. Comparing two inputs shows
 ||Δw||∞≤(1+Cτ)||Δv||∞+Cτ||Δa||∞ ;
 including the a_next update gives the same 1+C'τ bound in the pair max norm. No spatial smoothness assumption is needed for this perturbation stability. In particular a rough alternating perturbation within the data margin cannot invalidate this estimate on these odd grids.

## Uniform macro-scale comparison

At x centers compare a_i to a(t_n,x_i), v_i to a_t(t_n−τ/2,x_i); choose those smooth values for initial a₀ and incoming half-step v. The exact smooth staggered acceleration satisfies w−v=−κτa+O(τ³), the position increment is τw+O(τ³). In a smooth test H=τa+O(τh²+τ³); U(w)=w+O(h²). The origin of the retained accuracy in the neighbor error is *not* boundedness of D on arbitrary sequences. For a smooth periodic sample z, letting E=I−S,
      Dz=(1/2)Ez+(1/2)(I+S)⁻¹ E²z .
Therefore ||Dz||∞≤C h(||∂_x z||∞+||∂_x²z||∞) uniformly even though ||D||∞ grows. For the sampled exact staggered data the C² norm of W is O(τ²+τh²), so its nonuniform contribution is O(τ²h+τh³). With τ comparable to h the whole local defect in the true coupled solve is O(h³). Stability and discrete Gronwall now yield uniformly on the fixed physical interval
   max_i ( |a_(n,i)−a(t_n,x_i)| + |ξ_(n−1,i)/h−a_t(t_n−τ/2,x_i)| ) ≤ C_T h².
This closes positivity and all the local regularity assumptions by bootstrap, without extrapolating polynomial fits.

The actual non-orthogonal per-cell metric tends uniformly in the marked charts to this Lorentzian metric (its clock–chord tilt is O(ξ)=O(h)). Proper subarc lengths and the true finite boost over any union of complete vertex dual cells converge to ∫a dx and −κ∫a dt dx, respectively; the equality between finite boost and −f times actual electric flux is exact at each mesh. This is measured gravity with nonuniform initial separation and expansion, not a matter test on an inserted irregular grid.

In a directed, genuinely unequal five-frustum fixture h=1/16, τ=1/64, κ=1, incoming a=(1,1.10,.90,1.03,.97), v=(−.20,.10,.25,−.30,.07), two actual iterates enclose each individual original boost and dual area identically with opposite signs. For these magnitudes |w|,|v|<1/2, |a|<3/2, C<1.001, |C'|<.0005, ||D||∞=4; the w-map derivative is <1/1000 and its displacement from v <1/25, giving the unique solved branch within the starting boxes. At the second step one genuine discarded-neighbor contribution DW is about −0.00004280520554, strictly nonzero by enclosure. Independent macroscopic illustration a₀=1+.2cos x, v₀=.25sin(2x), L=2π, T=.5: for N=33,65 the actual scale errors are .00025467712 and .00006549934, expansion errors .00060815855 and .00015991226. Those figures are floating illustrations, not the analytic error constants. Files continuum-regge-inhomogeneous-cauchy.py and stock LQG.Continuum.ReggeInhomogeneousCauchy, source SHA 10a6232853d47311157aaafa976cf0be67c954d09c723debf184803ccd9d078b, binary OLean 3e690c3c3618655bbbac4b86360023f8620e76482e0d504e3bd7a8d9f5d0d945. The kernel checks the actual asymmetric dual incidence, finite shift arithmetic and physical sample signs; nonlinear stability and continuum comparison are the analytic argument above.
