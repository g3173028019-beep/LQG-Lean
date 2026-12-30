[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A genuine uniformly invertible fixed-area complement of the original native EPRL phase at ALL frequencies

This is a concrete coordinate improvement for the remaining actual finite-mesh acoustic Newton problem. Instead of using a moving projected metric normal frame plus five optical rod variables, choose ten actual physical triangle-area variables in one true Freudenthal flag per primitive translation cell as the remaining acoustic coordinates. Their pinning is only a partial stationarity-coordinate chart; those ten coordinates remain freely dynamical in the original model. No constraint, gauge fix or physical spin measurement is added. The full remaining 340 physical spin/shape coordinates have an actual uniformly invertible restricted complex Hessian at every real lattice frequency, and on the boundary-controlled true box described below. A new exact native Laurent-stencil rank is essential: the former optical projected rank alone does NOT justify fixing physical area variables, since doing so mixes normal and metric coordinates.

## 1. True interval-rod and triangle-area coordinate chart

Choose the actual flag with primitive vertex masks (0,1,3,7,15) in every genuine translated native cube. Its ten true squared rods are precisely the consecutive nonempty intervals of the fixed order 0,1,2,3: masks
    1,2,4,8,3,6,12,7,14,15.
The five remaining actual global rod types are
    5,9,10,11,13.
Each interval edge type occurs once per chosen flag, shifted by its starting vertex mask. Hence across all translated chosen flags the ten selected global squared-rod arrays are independent true coordinates, not duplicate copies. Likewise each of the ten triangle types of the chosen flag occurs once per chosen flag, with its own starting-vertex shift: the actual pinned triangle type pairs (a,b) of two consecutive disjoint nonempty increments are
    (1,2),(1,6),(1,14),(3,4),(3,12),(7,8),(2,4),(2,12),(6,8),(4,8).
The other 40 native types are not pinned. These are actual physical spin labels.

The exact local squared-Heron area Jacobian determinant of this chosen flag at our true native Lorentzian reference was computed in EPRLPlacementWardCK; its cleared determinant is -1572051093747313602226774903353832898560, nonzero. Each triangle is spacelike and positive-area. Thus its ten area variations are an exact uniformly nonsingular local chart on its ten squared-edge values at all nearby regular geometric metrics, also analytically near the real reference. Holding the ten selected physical areas in each cell fixes its ten interval metric rods on the metric tangent. The remaining five true rod coefficients are the optical coordinates for THIS chart (different from the former choice of singles and ALL pairs). The chosen physical acoustic spin rows are coordinate variables of the full original phase, not additional measured equality constraints. All other underlying variables remain a genuine independent complement and will be solved by their original stationary equations.

The true flat displacement image remains injectively visible in these ten rods at every nonzero lattice covector. Indeed write chi_i for the four primitive characters, z_k=chi_0...chi_(k-1) for prefix products including z_0=1, and P_k=sum_(i<k) eta(v_i,xi) for the corresponding prefix contractions of an ambient displacement vector. In the actual interval squared-rod displacement symbol, up to a nonzero unit phase and fixed factor, a zero variation on interval [k,l) requires
    (z_l/z_k-1)(P_l-P_k)=0.
If the character is nontrivial, at least two z_k are distinct. Thus P_l=P_k whenever their z values differ; for two equal z values choose any index with a different z to equate their contractions too. All P_k are equal, forcing every primitive contraction zero, and the genuine primitive metric Gram is nondegenerate. Hence xi=0. This exact prefix argument works over the nonzero complex torus as well; it does not remove any of the original acoustic coordinates.

At zero momentum the same ten intervals determine the homogeneous metric by simplex polarization. It would nevertheless be WRONG to infer the whole fixed-area 340-block inverse just from the former optical theorem with a different five-dimensional metric complement. Pinning area rows changes the complement of the nonmetric directions; the area-gradient rows that are pinned might carry an optical source. The next rank removes precisely that possible defect.

## 2. Exact ALL-character rank of the physical unpinned deficit rows

At the native affine reference take the signed linearized true deficit stencil, divide each row by twice its actual positive hinge area, and restrict its five optical rod columns to (5,9,10,11,13). In the basepoint convention, an edge with lower primitive endpoint p contributes its Bloch phase chi^p. The attached independent exact finite source continuum-eprl-fixed-area-complement-rank.py builds all original cyclic hinge stars, their oriented wedge derivatives and the true local metric differential from each actual edge. All operations on the normalized linearized deficits are rational at the frozen tilted native frame. It excludes exactly the ten pinned triangle translation types listed above, leaving a 40-by-5 Laurent matrix. Multiplication by 4096/729 clears its actual rational coefficients. (Positive physical area multipliers removed here are restored in the true spin derivative; being fixed nonzero bounded factors they do not affect this rank proof.)

Denote the five optical variables by x0,x1,x2,x3,x4 in the actual mask order above and use characters a=chi_0,b=chi_1,c=chi_2,d=chi_3. Five exact actual SINGLE-COLUMN unpinned hinge rows immediately give:
    row (8,7):  -d(1+b)x0=0
    row (4,2):  -(a^-1 d^-1+bc)x1=0
    row (14,1): -(1+c)x2=0
    row (2,1):  -(d^-1+1)x3=0
    row (8,4):  -(a^-1+1)x4=0.
Thus on the support of any nonzero putative kernel vector there are exact phase restrictions:
    x0 !=0 => b=-1;
    x1 !=0 => abcd=-1;
    x2 !=0 => c=-1;
    x3 !=0 => d=-1;
    x4 !=0 => a=-1.
This works on the entire nonzero complex character torus; no inequality on trigonometric approximate values is used.

The complete exact Laurent proof can now be reduced to 31 finite nonempty supports. For each proper support first substitute its forced signs, and if x1 is supported solve the product constraint for any remaining free character (the calculation uses the last such character). Under these exact substitutions, there exists a minor formed from only the genuine unpinned physical rows on its supported columns that is a SINGLE NONZERO MONOMIAL. The exact rational code independently constructs the complete 40-row stencil and checks this fact by exact Laurent convolution. No numerical SVD or grid sample is accepted. Here is the complete minor witness list. Column indices refer to the stated optical variable order. The displayed absolute coefficient is after the common rational multiplier above; a monomial in the remaining nonzero characters has that nonzero coefficient, so no further check of phases is needed.

    support       actual unpinned rows                absolute coefficient
    0             (1,4)                                      2
    1             (1,8)                                      2
    2             (1,10)                                     1
    3             (1,10)                                     1
    4             (1,10)                                     1
    0,1           (1,4),(1,8)                                4
    0,2           (1,10),(5,10)                              2
    0,3           (1,4),(4,11)                               4
    0,4           (1,10),(5,8)                               2
    1,2           (1,8),(2,8)                                4
    1,3           (1,10),(9,2)                               2
    1,4           (1,10),(4,9)                               2
    2,3           (1,10),(3,8)                               2
    2,4           (2,8),(2,13)                               4
    3,4           (2,13),(4,11)                              4
    0,1,2         (1,4),(1,8),(2,8)                          8
    0,1,3         (1,4),(1,8),(4,11)                         8
    0,1,4         (1,4),(3,8),(4,3)                          4
    0,2,3         (1,4),(1,10),(5,10)                        4
    0,2,4         (1,10),(3,8),(5,10)                        4
    0,3,4         (1,4),(2,13),(4,11)                        8
    1,2,3         (1,8),(1,10),(2,5)                         4
    1,2,4         (1,8),(2,8),(2,13)                         8
    1,3,4         (1,10),(2,5),(4,9)                         4
    2,3,4         (2,8),(2,13),(4,11)                        8
    0,1,2,3       (1,4),(1,8),(2,8),(1,10)                  16
    0,1,2,4       (1,8),(2,8),(1,4),(3,8)                   16
    0,1,3,4       (1,4),(4,11),(1,8),(4,3)                  16
    0,2,3,4       (2,13),(4,11),(1,4),(5,10)                16
    1,2,3,4       (2,8),(2,13),(1,8),(2,5)                  16.

The full five support is impossible because a=b=c=d=-1 would enforce abcd=+1 but its x1 row requires -1. Thus every possible nonzero support is excluded, proving
    D_np(chi): C^5 -> C^40 is injective at EVERY chi in (C*)^4.
In particular on the compact real-character torus its smallest singular value has a strictly positive lower bound, with the actual nonzero area factors restored. This is stronger than a generic rank claim, and substantially different from the earlier projected optical rank. It excludes a deficit supported solely in the physical pinned spin rows, even at Brillouin frequencies with signs ±1. The actual finite exact calculation completed all 31 support cases in one run. The accompanying Lean finite guard records the five support phase conditions and the impossible full-support product; the actual 30 nonzero Laurent determinants are checked in the exact stencil source.

By Plancherel the full infinite native lattice unpinned deficit stencil therefore obeys a uniform l² lower bound on a field varying only these five optical squared-rod types. For a genuine finite rectangular box with exterior metric edges fixed, extend the optical field by zero outside. As in EPRLBoxPolynomialInverse and the earlier finite optical proof, the full-lattice deficit derivative agrees exactly with the actual box interior deficit derivative and its physical exterior signed angle derivative, extended by zero outside the varied edge stars. The true exterior angle additions, not invented extra boundary equations, give this equality. In particular the lower bound survives on the true box optical field when we retain the actual unpinned exterior spin-gradient rows in the boundary state summation. A positive matched real boundary Gaussian is available as in the earlier local phase setup: exterior metric edges are held at their given values as geometric reference data but the unpinned exterior spin fluctuations are still actual variables of that state and carry their original dimension and Gaussian factors. This precise boundary hypothesis matters. If all those external spin labels were sharply fixed and their gradient rows discarded, this particular finite-box inverse proof would not apply automatically.

For completeness, a selected interval edge or triangle that belongs to a selected flag outside a rectangular box but meets its actual cubical complex lies at the true boundary: its genuine containing cube family is a Boolean set on its constant axes, and whenever a present member and the selected absent cube both occur, some adjacent present/missing members meet across a facet containing that physical edge/triangle. Interior edges and triangles therefore have their selected unique flag inside. We use the true pinned type labels on the boundary as acoustic reference data, not fictitious outside dynamical variables. A selected triangle in an absent flag lies at that boundary, so any metric tangent with all exterior edges fixed has zero variation on it. This resolves the possible mismatch between selected spin row masks and actual edge counts at the exterior.

## 3. Actual restricted complex Hessian inverse, not a gauge fixing

Let C be the true coordinate subspace of reduced original spin/shape fluctuations in which the selected physical area-coordinate variations vanish (pin rows removed), with the actual fixed exterior shape data and boundary Gaussian just stated if in a finite box. All other original internal area/shape rows and the true unpinned exterior spin rows are included. Around the real flat metric the original locally frame/ray-reduced Hessian Q is complex symmetric in real coordinates (or pairs q and -q in Fourier) and its Hermitian negative real part A has exactly the true metric tangent nullspace. The prior uniform local shape reconstruction and edge-star estimates bound the distance to that full physical metric image quadratically by the original A. Boundary Gaussian losses simply force the corresponding exterior metric variations zero, as in the previous flat box theorem.

Within C the true metric nullspace K consists exactly of the metric tangents with selected interval rods zero. To see that the restricted loss remains uniformly coercive on the Euclidean complement N_C=C intersect K^perp, take any u in C and choose a metric tangent Jx within the uniform norm bound from the actual real loss. Because the selected area rows of u vanish, those rows of Jx have norm bounded by ||u-Jx||. On every actual chosen flag the uniformly invertible local Heron differential reconstructs precisely its ten selected rod variations from those rows. Each selected rod occurs only once in the chosen translated flag collection, so the global l² norm of all selected rod variations of x is bounded by C||u-Jx||. At a finite boundary the absent chosen flag case contributes only fixed-zero exterior rods as in section 2. Set these selected rod coefficients of x to zero, leaving the exact optical x_o in the actual full length-coordinate space. The true local metric tangent map is uniformly bounded, so
    ||u-Jx_o|| <= C ||u-Jx||.
The true metric tangent Jx_o belongs to C and to K. This proves the required uniform distance-to-K estimate: the negative Hermitian real part of Q restricted to C is uniformly coercive on N_C, not just positive on an abstract subspace.

We also need that an area-only optical source surviving the pin mask cannot simply be swallowed by K. This is a uniform genuine shape estimate. At any regular true tetrahedron its five intrinsic coherent-normal shape-coordinate differentials modulo common rotation have kernel precisely its one-dimensional edge-scale variation: a nondegenerate normalized set of four outward face normals determines the tetra up to scale by closure and reconstruction. Thus on the compact regular shape family there is a uniform estimate of the six edge variations modulo that scale by the norm of the shape-coordinate variation. More explicitly there is a scalar sigma_T for each tetra T with
    ||delta ell_T² - sigma_T ell_T²|| <= C ||delta shape_T||.
Adjacent genuine tetrahedra sharing a triangle have the same physical squared-edge values there. Since these reference values are uniformly positive and nondegenerate, their scale coefficients differ by at most a fixed multiple of the two shape errors. Within each actual primitive cube its 24 flag simplex tetrahedra form a connected graph via shared triangles, including all true internal tetrahedron identities. The selected flag has all ten rods zero on K; its five tetrahedra thus anchor these scales at zero up to their local errors. Propagate along the finite graph inside the cube (a fixed maximal number of adjacency steps). Every true edge variation in the cube is bounded by a fixed constant times the sum of actual shape errors therein. Summing over the true bounded-incidence lattice gives
    ||k|| <= C ||shape part of k||,   k in K,
using also the bounded full J metric map. Fixed exterior shape slots have zero shape variation on the true metric tangent and do not obstruct the same estimate at the boundary. No inverse of a long-distance placement mode is used for this local scale propagation.

Consequently for ANY area-only vector d in C, orthogonal projection P_N to N_C satisfies ||P_N d||>=c||d||. Indeed for k in K, the shape component of d-k is minus that of k, so ||k||<=C||d-k|| and ||d||<=(C+1)||d-k||; take the distance to K. In particular for the true physical optical deficit vector after deleting the selected area rows, section 2 gives
    ||P_N D_np x_o|| >= c ||D_np x_o|| >= c' ||x_o||.
The actual true differentiated geometric phase identity on a flat metric tangent gives
    Q_C (Jx_o) = i gamma D_np x_o,
with no angular-gradient component and the precise surviving area rows. At the boundary the actual real Gaussian loss annihilates this metric tangent since its fixed exterior metric-edge data have zero variation; the external-angle terms are precisely those already included in section 2. The statement uses the original complex phase Hessian and the genuine exterior Gaussian, not an artificial positive regularizer on interior placement.

The N_C block has a uniformly invertible negative Hermitian real part, as proved above. For an optical metric tangent k=Jx_o solve its true N_C stationary lift y:
    y = -i gamma (Q_N)^(-1) P_N D_np x_o.
The bound on the operator denominator and the projected source lower imply ||y||>=c gamma ||k||. The exact usual Schur real-loss identity for this lift has
    -Re [k* H_K k] = y* A_N y >= c gamma² ||k||².
Thus the remaining K optical block is uniformly invertible, and the entire Q_C has a uniformly bounded inverse by the two-block Schur formula, on the full real frequency torus and on the actual finite Dirichlet-metric box with its unpinned exterior spin response rows retained. This is the literal fixed-row restriction, not an inverse with an acoustic displacement mode artificially discarded. All ten selected physical acoustic area coordinates remain completely independent variables in the original phase.

The inverse is also exponentially local. The local physical reduced vertex Hessian is finite-stencil after frame/ray elimination; removing fixed area rows leaves a fixed local slot submatrix. Conjugation by bounded exponential weights has O(mu) operator-norm effect for sufficiently small rate mu, and the uniform inverse therefore gives actual exponential matrix-entry decay and uniformly bounded l-infinity inverse as in the earlier full normal/optical proof. The inverse continues under sufficiently small nearby regular complex metric/chart and Hessian perturbations by operator norm; constants may depend on the fixed gamma. Exact partial nonlinear stationarity in every unpinned physical variable can thus be solved locally by contraction at fixed values of the ten actual acoustic spins, with the same uniform locality, now directly in a fixed physical row chart without moving tangent projectors. This is a genuine coordinate change in the original local partial stationary problem. It includes the extra five metric modes plus all nonmetric modes, not just selected normal labels.

For the previously constructed actual high-order acoustic quasisolutions their whole physical residual (including the originally remaining acoustic slots) is O(h^N) in the interior, so changing to this chart does not invalidate them: pin their own actual selected area values and solve the new uniformly invertible complement, which differs by O(h^N) in an interior collar by the actual inverse/contraction estimate. The remaining acoustic force then differs by at most the same order under uniform local analytic bounds. This does not mean that the old/new partially stationary phases are identical off all stationary equations; holding physical spins does mix normal and metric directions, and we have explicitly addressed that by the new rank.

This result supplies the missing genuine fixed physical row chart for studying the remaining full ten-coordinate acoustic Hessian, including curvature-induced placement lifting and its true high-frequency Schur problem. It is NOT an inverse of those remaining ten acoustic degrees: exactly four physical flat placement null modes persist at nonzero character before curvature, and their true nonflat lifting must still be analyzed. Nor does the result by itself solve the genuine finite-mesh Newton step, remove its acoustic boundary equations, or prove real-metric concentration/full-amplitude dominance.

Verification: EPRLFixedAreaComplement.lean checks the finite selected interval counts and support phase guard. The companion short exact source uses genuine 50-star geometry and proves the 30 actual monomial minor certificates and impossible full support. The distance-to-metric optical nullspace, intra-cube true scale anchoring, boundary extension and original complex Schur coercivity are the analytic deductions detailed above; no numeric high-frequency test is used for this rigorous all-character rank.
