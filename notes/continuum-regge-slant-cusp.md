[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The isolated finite-step zero-mode acquires a second vacuum filling a distance 12 d² away

Local isolation at fixed step in continuum-regge-slant-fold.md is not uniform under genuine timelike refinement. For every balanced orthogonal diamond with distinct radii and 2a²=R²+S², the same unperturbed flat-embeddable complete boundary also has a second nearby stationary slab with genuine interior curvature, for all sufficiently small d>0. Its original body slant differs from Minkowski by 12 d²+O(d³). For distinct ring radii a two-parameter perturbation reveals a cusp of the *actual* Lorentzian 16-simplex edge equations. The fixed-step Airy fold was one slice of a larger time-refinement experiment.

## Fourth original variation

Use x=b-(4a²-d²), one independently perturbed boundary squared slant w as in the preceding note, and F=S_b for the real original action. The signed-angle derivative in a single simplex about flat data can be integrated without spurious arccos changes. Put U=x, let Fh(U) be the signed Heron polynomial of a hinge, E(U) its signed inverse-Gram angular contraction as in the preceding note, and Vm(U) the positive four-volume. Its contribution to the interior force along the b variation is
    6Vm(0) [Fh'(U)/Fh(0)]/sqrt(Fh(U)/Fh(0))
       times integral_0^U [Vm(v)/Vm(0)] E(v) /sqrt(Fh(v)/Fh(0)) dv .
This uses zero total initial interior deficits and A'/A=Fh'/(2Fh). The companion expands the genuine 4-by-4 inverse of G+U H, signed Heron and volume to second order, giving the force to cubic order with all lower orders retained. Summing all four true sectors for R=1,S=7,a=5 yields
    [x]F=0,
    [x²]F=-723/(13720d),
    [x³]F=(590450-3268717d²)/(134456000d³).
In general on the balanced surface let
    A=(R⁴+10 R²S²+S⁴)/(384 R³S³ a)>0.
Then d[x²]F=-12A and d³[x³]F=A+O(d²). These are not coefficients from fitting the separate finite-step branches.

## A uniform regime, actual second root and measured curvature

The relevant variables are *not* x and w fixed in refinement. In each original simplex use three independent base differences and its true short repeated-vertex vertical divided by d as affine frame. For x=d r, w=d v, all metric entries in this frame are analytic in (d,r,v) at zero: the only changed mixed spatial/vertical entries divide the variations by d, and the actual repeated vertical square stays -d². At zero the frame has non-null determinant. A short-vertical face or tetrahedron is normalized by dividing its vertical vector by d; other faces retain nondegenerate spatial projections. The normals of normalized faces are smooth and retain timelike/spacelike types. At a spacelike hinge use the *oriented* Lorentz rapidity, smooth also for coincident cap normals by the signed hyperbolic sine; timelike hinge sector angles remain away from 0 and pi in their normal planes. The fixed integer turning constants do not vary. For a repeated-vertical triangle the physical area is d times a smooth function of (d,r,v) so its b derivative is bounded there; for a spacelike projected triangle this follows directly from its Heron polynomial. Thus the original force is real analytic jointly in (d,r,v,a) through zero after this rescaling. This also bounds Taylor remainders and their derivatives on compact scaled neighbourhoods, instead of using fixed-d errors outside their domain.

For balanced a0 define y=x/d², u=(a-a0)/d², z=w/d⁴. When varying a, all other boundary data follow their flat-embeddable family first, and x,w are offsets from those actual boundary-dependent values. Divide the force by d³. It extends analytically in d and has limit
    P(y,u,z)=A y²(y-12) - (u/(RS)) y + ((R²-S²)/(16 R S a0)) z .
Indeed d S_bb=(R²+S²-2a²)/(4RSa), and the independent boundary direction has d S_bw=(a²-S²)/(8RSa). The remaining Taylor terms in the bounded (r,v) expansion are O(d) after division. At u=z=0 the root y=12 is simple. The implicit function theorem supplies a true nonflat stationary filling with x=12d²+O(d³) at the **same exact undriven boundary**; x=0 is still the isolated flat solution at each fixed d. For distinct radii this is physically distinguishable: the x-ring grouped true bulk force before cancellation has derivative (R²-a0²)/(4RSa0 d), nonzero. With x=d²y its leading value is d*y*(R²-a0²)/(4RSa0)+O(d²) by the same normalized local regularity, so at least one actual interior deficit is nonzero. For R=S the simple root still exists as a length root by the same Gram calculation, but this grouped curvature test vanishes and we do not infer inequivalence by that test. The claims about genuinely curved fillings concern distinct radii.

## An exact finite-d cusp and what survives in a length integral

For the rational fixture A=241/54880, P=A y²(y-12)-u y/7-3z/35. At (y,u,z)=(4,-723/490,482/147), P=P_y=P_yy=0 with P_yyy=6A and independent controls P_z=-3/35, P_yu=-1/7. Hence for every sufficiently small positive d there is an actual nearby cusp with
    x_c=d²(4+O(d)), a_c=5+d²(-723/490+O(d)), w_c=d⁴(482/147+O(d)).
The result follows by solving the three derivative equations for y,u,z, whose Jacobian is nonsingular. The elementary local cubic normal form (or analytic preparation) gives one versus three nearby real stationary fillings on opposite sides of the discriminant. The conclusion is local to the non-null Lorentz chamber, not a multiplicity claim over all metrics. No five spatial vertices become co-spherical.

At fixed such d the local real, smooth nonzero-weight original Regge length integral at the cusp has quartic stationary phase J^(-1/4), with the two-control quartic (Pearcey) unfolding. Under the bounded scaled variables the action difference is d⁵ integral P dy+O(d⁶), since dx=d²dy and the edge force is d³P+O(d⁴). The corresponding joint semiclassical parameter is Jd⁵. No equality to the unfiltered EPRL spin sum is claimed. A single slab has no interior cap equations; simply repeating its second filling has *not* at this stage been identified with a solution of the cap-matching equations of a many-slab interval. Exact symbolic signed Gram coefficients and Lean finite polynomial checks are distinct from the analytical uniformity, IFT and stationary-phase conclusions.
