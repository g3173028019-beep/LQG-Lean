[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A true dynamical interior edge: the sampled Schwarzschild row is not its discrete root

The one/two closed-face clusters had interior spin sums but **no free metric length**: every edge belonged to a boundary tetra. Grow instead to the entire star of the long spacelike edge from y=0 to y=(1,0,0,0) in the same tilted Freudenthal exterior chart. Its link is a triangulated 2-sphere with 14 vertices, 36 edges and 24 triangles. Hence 24 genuine Lorentzian 4-simplices, 36 interior tetra, 14 closed triangles through this edge and **one and only one interior squared length** s_e. Every other squared length lies on the boundary and is held at its actual geodesic sampled Schwarzschild value. This note solves its geometric Regge stationary equation exactly for small mesh and gives the leading correction. A signed single-tide readout after summing EPRL faces must not be confused with having solved this length equation.

Take the explicit curved sample of `continuum-regge-eprl-double-hinge-meter.md`: M/(2r)=1/3, isotropic radial unit (1,2,2)/3, lapse 1/2, spatial scale 16/9, curvature unit k=M/R_areal³. Set x=s_e/h² and denote the dimensionless area of inside triangle t by A_t=Area_t/h². Orient every dual cycle consistently with the spacetime orientation and its edge-triangle basis. With exterior boundary term included, the Lorentzian Schläfli identity gives the true interior equation

  F(x)=sum_(14 t) (d A_t/dx) ε_t = 0.

This derivative is at fixed exterior squared lengths, in the nonnull all-spacelike-tetra sector. Boundary triangles contain no interior edge so their area derivatives vanish; their angle variations were included in Schläfli cancellation. For t=(o,e,v), if b=|v−o|²/h² and c=|v−e|²/h², then dA_t/dx=(b+c−x)/(16A_t). The sampled 4D Schwarzschild vacuum Ricci tensor vanishes, but F(x_geo) on this particular edge star does **not** vanish identically or at the naive leading normalized tidal order.

## Independent exact geometric evaluations

`notes/continuum-regge-true-interior-edge.py` enumerates the actual 24 simplices, then uses two independent evaluations of each of the 14 infinitesimal signed boosts for both the Weyl-jet and a unit variation of the true squared central edge. In a common tangent chart with frozen metric B and oriented volume vol_B, put K=B^(-1) vol_B(.,.,E,V), E=x_e−x_o, V=x_v−x_o. Then tr(K²)/2=4A_t². Each real infinitesimal hinge transfer is r_t K, so the signed angle variation is 2A_t r_t in the chosen common orientation. Reversing all signs leaves the root and squared-tide results unchanged.

1. Construct the simplex metric variation from all ten geodesic/chosen squared-edge jets. For each ringer common tetra with conormal n and n(w)=1 calculate D=dB_next−dB_prev=n⊗u+u⊗n, u=Dw−(wᵀDw)n/2. Sum actual infinitesimal parallel maps −B^(-1)u nᵀ around the oriented full cycle. The code fixes the cycle by requiring vol(E,V,u_link_before,u_link_after)>0 in every traversed wedge. Verify that the FULL matrix is r_t K.
2. Independently differentiate each true hyperbolic dihedral boost. Let p_i=B^(-1)n_i for the entering/leaving facet covectors, a_i=−p_iᵀBp_i>0, d=−p_1ᵀBp_2. In simplex variation b', a_i'=p_iᵀ b' p_i and d'=p_1ᵀ b' p_2. The signed wedge angle derivative divided by 2A_t is [d'−d(a_1'/a_1+a_2'/a_2)/2]/[p_2ᵀ B K p_1], by differentiating its cosh and dividing by its signed sinh. The direct sum of all within-simplex turns is the negative transported holonomy. The two rational evaluations agree exactly for all 28 readings. The flat-embedding comparisons and RNC curvature jet are as in the double-star note; the known displacements of the chart points by themselves generate zero Regge holonomy.

At the sampled metric, summing (b+c−x)r_t/8 gives

  F(x_geo)=h² k (17392/729)+O(h³),
  F'(x_geo)=−27/4+O(h).

The second expression evaluates on the nearby exactly flat embedded comparison, where all deficits vanish and only the true dε_t/dx terms contribute; comparing to the curved star adds O(h²) versus that moving flat embedding and the tangent chart adds O(h). The vacuum curvature residual and stiffness are not fitted coefficients. The stiffness is bounded away from zero, F and its derivatives are smooth in a fixed normalized shape neighborhood (nonnull simplices, smooth signed boost holonomies), and the boundary data converge to the indicated flat template. The implicit function theorem therefore gives a **unique nearby exact solution of this full single free-edge equation** for each small h, with

  s_*−s_geo = (69568/19683) k h⁴+O(h⁵).

No strong claim about other far-off-shell roots is needed. The distinction matters: O(h⁴) in squared length is tiny, but can change individual O(h²) deficits at their leading order. For the two previously tested adjacent f,g, the squares of their respective limiting signed boosts after dividing the angle by k h² are:

  f: sampled = solved = 9466378019855/43046721;
  g: sampled = 145802395648/14348907, solved = 6707780240525/459165024.

Thus **both** on-shell tides remain nonzero, and **one actually changes** at leading order on the tuned edge star. The results do not imply that simultaneously changing every other interior edge of a large mesh this way leaves the same solution, nor that a signed deficit alone uniquely specifies the entire continuum Riemann tensor. This is an actual stationary Lorentzian discretization with one free interior metric length, not a denial of its underlying vacuum Einstein equation.

Separate native certificate `LQG.Continuum.ReggeEPRLPhysicalEdgeEquation`, `e0bf18d76b13bd67e16ba0b5ab95f58f7c7664329a433865ed9ec9e3391b893b`, checks cancellation of the exact residual, sign and nonzero stiffness, and both surviving readouts. The full geometry jet is separately reproduced by the two-route exact rational script; the finite-h existence argument is analytic.
