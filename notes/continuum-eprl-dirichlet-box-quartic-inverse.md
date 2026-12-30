[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Quartic rather than twenty-fourth-power normal inverse on the actual full native Dirichlet EPRL box

Previously EPRLBoxPolynomialInverse established a conservative O(n^24) inverse estimate on the genuine original full complex Hessian modulo its true flat vertex-placement tangent. The new complete acoustic and optical Fourier rank and loss arguments give much more quantitative control. Here transfer the full projected-deficit quotient estimate from the periodic native lattice to the actual finite rectangular four-dimensional Dirichlet box with its original physical boundary spin/shape Gaussian and angle source. The true normal singular inverse is O(gamma^-2 n^4), uniformly in the number of actual cells. In particular this proves a genuine inverse improvement for the original fixed-exterior box, not just the periodic infrared regulator. It removes much of the earlier size-loss obstacle to a joint stationary-phase expansion. Nonlinear nonflat placement/acoustic stationarity is still a distinct problem.

## 1. Full metric projected-deficit quotient, not only a stationary optical lift

Use EPRLUniformComplexOpticalElimination and EPRLAcousticFullFrequencyLoss. On the flat native lattice their actual metric tangent J(q), genuine normal projection P(q), and true linear area-only deficit gradient D(q) have the uniform optical injection P(q)D(q)C at every real Bloch character. At small nonzero q=r qhat the curvature/optical rank plus the exceptional curvature rank-four obstruction proves more than the estimate for the particular complex stationary optical correction. It provides the full projected-deficit lower on **all** metric variations modulo exact vertex displacements, whether or not an optical equation has been solved.

For a general actual fifteen-edge Bloch vector x write x=B a+C c with B the real frozen metric column and C the true five optical coordinate columns. Subtract a genuine flat metric displacement such that the ten-coordinate part a is orthogonal to the true acoustic displacement image, as in the prior acoustic proof. The exact physical displacement columns restricted to the singles and pairs are uniformly injective after dividing by r near zero, by their primitive sinusoid expression and the compact continuum unit-covector argument. The ratio between their full-edge norm and their ten-edge norm is uniformly bounded on every real nontrivial character; away from zero this also follows by compactness and the elementary single/pair injection. Thus this is a legitimate bounded projection to a complement of true full displacement vectors. On that complement, suppose there were a sequence r->0 and normalized unit x with ||P(q)D(q)x||/r²->0. The fixed acoustic/optical linear splitting is invertible with uniform constants. Since P D B=O(r²), and P D C has uniform positive singular lower bound, c=O(r²)||a|| along any such sequence. Hence the unit x has an acoustic part bounded away from zero in the normalized genuine non-gauge quotient. Extract subsequences of unit qhat, a and c/r². The actual low-order deficit identification of EPRLAcousticFullFrequencyLoss gives the projected limiting source P_0[d_R(qhat,h)+D_o(0)c_total] of a nonzero single Fourier curvature and some complex optical coefficient. The sole exceptional curvature line has rank at least four and every Fourier curvature has rank at most three. The limit cannot vanish. This contradiction proves the required r² lower bound. For real q separated from zero, the old true affine Bloch development argument implies directly that P D x=0 only on genuine displacement fields; again compactness of the character torus gives a uniform lower bound on the full metric quotient. At q=0 specifically the constant frozen metric columns B a are in the exact kernel, and genuine optical columns have uniform injection. Therefore on a real periodic n-grid the actual full metric vector has the orthogonal (or any uniformly equivalent canonical) quotient estimate, modulo its true Fourier displacement fields and ten homogeneous metric columns,

    dist(x, G_periodic + B_const) <= C n² ||P_periodic D_periodic x||_2.

This is a projected-deficit estimate, not an application of a real Lorentzian Regge wave inverse. No suppression of a genuine oscillatory curvature or of a physical acoustic constraint was assumed. The same proof holds on larger periodic grids with size comparable to n and the same fixed native frame. The true periodic gauge displacement G is the physically defined squared-edge variation of the global vertex displacement, with its exact primitive-edge differences.

## 2. Zero extension of the actual Dirichlet box gives true periodic metric data

Take the actual n by n by n by n primitive native box with all its exterior metric edge values fixed in the Hessian. A metric variation x is therefore identically zero on every true boundary edge. Embed this box in the center of a periodic 3n by 3n by 3n by 3n grid with the same actual native triangulation; take the same physical lattice spacing one in all normalized coordinates. Extend x by zero on every edge outside the box, including the edges incident on its boundary from an exterior simplex. The buffer width n keeps all local incidence stencils away from wrap ambiguity at the box boundary. No true interior box edge is changed, and every exterior simplex in the complement has zero edge variation.

The true full periodic deficit-gradient of this extended variation is exactly the original box physical gradient comprising all true interior linear deficits and all true exterior linear signed angle derivatives, extended by zero. At a boundary hinge this is the genuine Regge wedge angle addition across the boundary into the fixed flat outside: the derivative of the outside contribution is zero, and the inside exterior angle derivative is the derivative of that full hinge deficit. The phase conventions can be chosen consistently from the same actual flat development, so the spin-gradient entries agree in the native normalized basis. The true box normal/shape source has zero angular entries just as in the previous derivation. The boundary-fixed box metric tangent image, similarly extended by zero into the full periodic spin/shape ambient coordinate array, is a subset of its full metric tangent, since fixed true exterior edge changes imply zero boundary area/normal variations and all neighbor simplices outside are flat fixed. These extensions are isometric in the natural local l² coordinate choices (or uniformly norm-equivalent under bounded native chart changes). It follows that

    ||P_periodic D_periodic x_ext||_2
              <= C ||P_box d_box(x)||_2 ,

where d_box(x) is the actual independent-spin gradient vector containing (D_delta_int x,D_theta_ext x,0). The inequality is simply distance to the larger metric tangent image; it requires all true boundary angle entries and would not generally follow from the interior deficit derivatives alone. This is the same actual extension interface used for the all-optical box theorem, now for any fixed-boundary metric variation.

Apply the true full periodic Fourier quotient estimate to x_ext. We obtain a periodic displacement xi and a constant frozen symmetric metric strain h0, with an error edge field e, such that

    x_ext = G_periodic xi + B h0 + e,
    ||e||_2 <= C n² ||P_box d_box(x)||_2 .

The exact periodic gauge kernel has only a global translation ambiguity in xi. The constant metric tensor h0 has ten entries and is not assumed to vanish. Neither xi nor its restriction to the true box boundary is yet the desired zero-boundary displacement. This is the important extra issue for the genuine box, rather than simply quoting the periodic inverse.

## 3. Outside physical rod cycles control the constant strain

Write M=3n for the primitive periods. Every one of the ten physical acoustic edge directions S (single or pair primitive axes) gives a closed directed rod loop of M edges in the periodic lattice by stepping repeatedly along the actual vector e_S. At least two primitive axes are not in S. Fix one of those coordinates to any grid value in one of the exterior slabs, away from the embedded inner box. Every such loop stays in that true exterior slab. There are on the order of n³ pairwise disjoint such loops of the specified edge type: the translation action by e_S has free cycles of length M, and the admissible slab contains at least n full levels of the fixed complementary coordinate with M³ vertices at each, so dividing by M leaves >=c n³ cycles. This count works for both primitive singleton and primitive pair rods (each step changes its nonempty support by exactly one mod M, so its period is M). Their actual edges all have x_ext=0. We use independent loops separately for each of the ten edge types, not a claim that different types partition the whole exterior.

For the true periodic gauge field G xi the sum of its squared-edge changes along one fixed rod loop is exactly zero: it is the telescoping sum of 2 eta(v_S,xi(p+e_S)−xi(p)) with the same actual primitive rod v_S in every step. The constant metric term B h0 has the same scalar value b_S at every edge of that type. Thus on a genuine outside loop,

    M b_S = − sum_loop e.

Cauchy-Schwarz gives M² |b_S|² <= M sum_loop |e|². Sum over the disjoint c n³ loops. It follows that |b_S| <= C n^-2 ||e||_2 for each of the ten true rod types. These ten rods span all ten symmetric frozen metric coefficients: singles recover the four diagonal primitive products and pairs recover each off-diagonal cross. Hence |h0| <= C n^-2 ||e||_2. There are O(n^4) true edges in the enlarged periodic domain and their actual finite rod evaluation B is uniformly bounded, so

    ||B h0||_2 <= C ||e||_2 .

We may absorb the constant metric term into the error without changing its order. Write e' for this adjusted error and obtain x_ext=G_periodic xi+e' with ||e'||_2<=C n² ||P_box d_box(x)||_2. In particular the gauge edge variation itself on the entire true outside region is bounded by C||e'||_2 because x_ext is exactly zero there. This step uses the actual exterior physical rod loops and resolves the nonperiodic constant-metric monodromy, rather than assuming h0 zero from a global mean value.

## 4. True boundary correction at constant cost via a discrete Korn and extension argument

It remains to replace xi by one actual displacement vanishing exactly at all box boundary vertices. A naive pointwise clipping of the boundary values would lose a factor of n. Instead use the genuine outside region's elastic strain control and a uniformly stable finite-element extension.

Let V be the invertible four-by-four native primitive physical edge frame and write u=V^T eta xi as a covector-valued nodal field in the primitive Euclidean coordinate grid. Here eta is the actual physical Minkowski metric in proper frame; the transformation is a fixed nonsingular linear map, so no positivity of a Lorentz action is assumed. The true squared-edge displacement variation in these coordinates is exactly

    (G xi)_(p,p+e_S)=2 e_S dot [u(p+e_S)−u(p)] .

On the actual exterior simplices interpolate u by the continuous piecewise affine P1 covector field. On each real simplex its Euclidean symmetric derivative is controlled in squared L² norm by the sum of squared true edge variations there: along a straight rod the difference is e_S^T(sym grad u)e_S, while the ten genuine edges of a nondegenerate four-simplex span the ten symmetric entries via polarization with uniform native inverse. All exterior simplices have x_ext zero on all their edges, so their true gauge strains are the restriction of -e'. Finite edge incidence yields

    ||sym grad u||_(L² exterior) <= C ||e'||_2.

Use the ordinary first Korn inequality on the fixed rescaled connected periodic domain T^4_3 minus the open unit central box, with translations removed. This is a genuine Euclidean Sobolev inequality for that actual piecewise-affine covector interpolation, not an elliptic stability assumption for discrete Lorentzian gravitational dynamics. For completeness it follows from the standard second Korn inequality on a connected Lipschitz domain and Rellich compactness: a zero symmetric derivative limit is one affine Euclidean rigid motion, and periodic identification on the outer opposite faces forces its skew linear part to be zero, leaving only translations. After removing the outside mean no nonzero such limit remains, and Korn's second inequality supplies the gradient bound. The reentrant inner box boundary is Lipschitz and the exterior stays connected; the periodic boundary conditions are on the full available outer faces, so these conditions are valid here. Subtract the resulting one common outside mean from the global periodic displacement (only a translation, which does not change its actual edge variations). Scaling the fixed-domain inequality back to lattice unit spacing gives

    ||grad u||_(L² exterior) + n^-1 ||u||_(L² exterior)
                                     <= C ||e'||_2 .

The standard bounded H^1 extension theorem on a Lipschitz domain applies to this fixed periodic punctured torus; one may use the usual local Euclidean boundary extensions with a finite partition of unity, all in fixed-coordinate charts on that compact torus. It gives an H^1 field u_ext on the complete periodic domain agreeing exactly with u on the exterior. After rescaling its gradient bound is

    ||grad u_ext||_(L² periodic) <=
        C (||grad u||_(L² exterior)+n^-1 ||u||_(L² exterior))
        <= C ||e'||_2 .

These Korn and H^1 extension theorems are explicit standard analysis interfaces. To keep the boundary values exact at the discrete vertices, the following ordinary local nodal quasi-interpolation construction is enough; no unproved point-evaluation stability for H^1 in four dimensions is used. For every actual vertex p on the outside including its true inner boundary, choose a neighboring simplex sigma_p entirely in the exterior. Such a simplex exists at all these vertices. For each other vertex choose any incident simplex. On sigma_p take the unique affine dual polynomial ell_p^* to the nodal affine barycentric basis, satisfying integral ell_p^* ell_q = delta_pq. Define the nodal value v(p)=integral_(sigma_p) ell_p^* u_ext, and interpolate all these values by the continuous genuine P1 field v on the full periodic native mesh. On every outside vertex this is EXACTLY the original nodal u(p), since u_ext is the given piecewise affine function there and we chose an exterior simplex. In particular v matches all true box boundary vertices exactly. The dual coefficients are uniformly bounded in scaled L² norms on the finitely many fixed native simplex shapes.

This nodal operator has uniform gradient stability without invoking points of a general H^1 field. For any actual cell sigma take a fixed finite-radius periodic coordinate-cube patch containing sigma and all the five sigma_p used by its vertices. Subtract the constant average of u_ext on this patch; the quasi-interpolation exactly reproduces constants, whose gradient vanishes. Each nodal coefficient difference is bounded by C||u_ext−average||_(L² patch) by the local dual polynomial norm and Cauchy-Schwarz, and therefore by C||grad u_ext||_(L² patch) by the ordinary fixed-cube Poincare inequality. The gradient of the affine interpolant on sigma is bounded by the sum of these five nodal differences, using the fixed finite native shape transforms. The patches have bounded size and overlap, uniformly in n. Thus

    ||grad v||_(L² periodic) <= C ||grad u_ext||_(L² periodic)
                            <= C ||e'||_2 .

The actual edge strain of this interpolant, and hence the norm of the actual edge variation of its corresponding displacement psi=(V^T eta)^(-1) v at vertices, is at most C||e'||_2 by the same finite true rod bounds. Subtract psi from xi. The resulting vertex displacement xi0 vanishes exactly on the entire outside and the true box boundary (node by node), while its interior edge variation differs from G xi by at most C||e'||_2 in genuine l² norm. Therefore xi0 restricted to the true interior is an allowed actual fixed-exterior flat placement tangent, and

    dist(x,G_box) <= ||e'||_2 + ||G psi||_(edges in box)
                  <= C n² ||P_box d_box(x)||_2 .

The extension here is a device to find a true gauge approximation, not a modification of the real simplicial metric, nor a restriction of allowed optical or acoustic interior dynamics. It is important that the P1 construction operates on the covector displacement in an auxiliary Euclidean Korn estimate but its edge variation is the actual original Lorentzian Gram derivative. No fake Euclidean gravitational action is introduced.

## 5. Quartic inverse of the complete actual Dirichlet Hessian normal operator

Return to the true full original reduced spin/shape Hessian Q_box at the real flat geometric Dirichlet saddle. Its Hermitian real loss A=−Re_H Q_box>=0 and its uniform distance control to the actual boundary-fixed metric tangent imply the following. For a complex variation b of unit l² norm set e_Q=||Q_box b||. The numerical-range inequality gives b^*A b<=e_Q. Approximate b by its actual real-coordinate complexified metric tangent J_box x, with x boundary-fixed and

    ||b−J_box x||<=C sqrt(e_Q).

By the local uniformly bounded complex Hessian, ||Q_box J_box x||<= e_Q+C sqrt(e_Q). On the actual metric tangent its full physical spin/shape derivative is i gamma d_box(x), from the genuine Regge area-angle differentiation and boundary spin phase, with no missing independent-face rows. Hence ||P_box d_box(x)||<=C gamma^-1 sqrt(e_Q) for e_Q<=1. Apply the just-proved exact boundary metric quotient estimate and bounded J_box. The distance of b from the true flat interior-placement kernel is at most

    C (1+n²/gamma) sqrt(e_Q).

If b is in the normal space to that exact genuine kernel, its distance is one. Consequently for fixed gamma>0 in the regular regime the true smallest normal singular value is at least c gamma² n^-4 (with the harmless fixed-gamma convention for constants), and

    || (Q_box|_normal)^(-1) || <= C gamma^-2 n^4.

As before, the true group/ray block is a collection of uniformly invertible finite local vertex matrices. Its congruence with the reduced complex Hessian uses uniformly bounded block transforms. The actual full placement kernel correspondence is already known. Therefore the complete original independent-spin/intertwiner/ray/frame flat normal Hessian has the SAME quartic-size inverse bound up to fixed constants. This genuinely improves the prior n^24 polynomial control on the actual noncollapsed four-dimensional boundary-fixed box. It is distinct from simply assuming the acoustic Lorentzian Einstein equations have a uniformly positive real Hessian.

This proof concerns the genuine flat real uniform native background and its exact fixed-exterior flat Dirichlet state. It does not assert that arbitrary nonflat placements retain their flat displacement gauge, or that this small inverse bound alone proves a nonlinear nonflat acoustic stationary sequence uniformly at fixed physical curvature. The complete optical/nonmetric nonlinear construction already holds for nearby smooth curved acoustic samples; their remaining actual metric and placement equations are nontrivial. The quartic bound supplies substantially better quantitative control of the real flat normal inverse for further complex saddle construction and growing-mesh stationary-contour analysis. Lean certifies the finite scale and quotient inequalities, and the actual Fourier rank/development, true outside rod estimate, standard Korn/H¹ extension and explicit nodal gradient stability are analytic as distinguished above.
