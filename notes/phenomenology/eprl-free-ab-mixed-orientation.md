[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# All real geometric orientations excluded on an actual curved free-AB original eight-cell neighborhood

The earlier genuine free spacetime edge AB state [CP17 #375](../continuum-eprl-free-length-rate.md) uses nested reflected conjugate contractions. Its original independently summed internal lengths can have zero exponential exclusion rate under that reflected ensemble. This does not settle the spin-stationarity condition without reflection. Here construct a separate **non-reflection-symmetric** native eight-cell metric reference with the same genuine free AB topology. After a true exterior length perturbation, all six signed interior deficits of its one-length metric-stationary branch are nonzero. For every fixed 0<|gamma|≤32, on a sufficiently small compact free-length interval around this branch and its parent flat value, **no assignment of the eight geometric vertex chiralities is stationary in all six independent true interior spins**. All 256 assignments are covered, including mixed orientations. This is a statement about original near-geometric phase charts and their spin sums, not a proof of full amplitude suppression or of oriented quantum dominance.

## Native eight-simplex and an explicit asymmetric rational witness

Use the original [free seam double-star](../continuum-regge-free-seam-double-star.md) coarse complex. Label the eight vertices A,B,C_+,C_−,V_0,V_1,V_2,V_3 in that order. Start with the rational flat configuration

    A=(0,0,0,-1), B=(0,0,0,1),
    C_+=(1/1024,1/7,1/5,1/11), C_−=(-1/1024,1/7,1/5,1/11),
    V_0=(0,1,0,0), V_1=(0,0,1,0),
    V_2=(0,-1,0,0), V_3=(0,0,-1,0).

To the actual time coordinates of those eight vertices respectively add

    (1,2,3,5,7,11,13,17)/2^30,

leaving their spatial coordinates unchanged. The actual cells remain ABC_±V_iV_(i+1). Their ordinary metric squared lengths come from this one global Minkowski embedding. The replay checks exact rational positive three-Gram Sylvester minors at all genuine tetrahedra and nonzero determinant of each four-simplex edge matrix. This is a flat configuration (same single ambient metric on the entire complex), not a putative perturbation of independent deficit variables. Its true outer boundary metrics are not conjugate copies of one half. For example the pole squared lengths involving A,C_+ and A,C_- differ already from their unequal time offsets. AB is still absent from every genuine exterior tetrahedron; it is the sole true free spacetime inner edge. Its parent flat length value is now x_0=4−2^(-60).

The six true inner hinges are AB C_+, AB C_- and AB V_i, i=0,...,3. Every hinge link is a four-cycle of actual complementary vertices. In particular the upper and lower pole cycles contain their own four simplices; ABV_i contains the two adjacent upper and the two adjacent lower cells. If a geometric chirality assignment is constant on every one of these six cycles then it is constant on both pole cycles and the rim hinges identify the two signs. Thus every nonuniform global assignment has at least one actual inner hinge with a mixed local sign pattern. This combinatorial implication is kernel checked on the native eight-cell incidence.

## Exact algebraic boost separation for all mixed local patterns at the flat witness

Fix one actual interior triangle t. Using the actual Minkowski metric g with signature (-+++), let E be the matrix of two rational tangent edge columns from one of its vertices. Its Gram is positive definite. The projection onto the genuine two-dimensional Lorentz normal plane is

    P_t=I−E(E^t g E)^(-1) E^t g.

Each link vertex l provides a nonzero spacelike vector w_l=P_t(v_l−v_t) (strict spacelikeness of the corresponding tetra). The projection T=P_t(1,0,0,0)^t is timelike; project the first link vector orthogonally to T to define the rational nonzero spacelike X. These are orthogonal in the Lorentz plane. Put

    d=−(X·X)/(T·T)>0,     a_l=−(T·w_l)/(X·w_l),
    χ_l=atanh(sqrt(d) a_l).

The common normalized axes are T/sqrt(−T·T) and X/sqrt(X·X). A spacelike unoriented line has the same rapidity when its representative is reversed, so the formula applies to both side types. The true flat hinge boost increment in a cyclicly oriented link is χ_(l+1)−χ_l, up to the common convention sign. The actual discrete thin/thick and spin-lift phases are multiples of π as in [the original bulk chirality-gap proof](../continuum-eprl-bulk-chirality-gap.md); they are not varied by these regular perturbations. All four χ_l are measured in the same actual hinge normal plane and their uniform sum telescopes.

In a mixed pattern e_l∈{+1,−1} the boost derivative is

    M_t(e)=Σ_l e_l (χ_(l+1)−χ_l)
          =Σ_l (e_(l−1)−e_l)χ_l.

Each coefficient in the last sum is 0 or ±2. Compute its exponential exactly in the real quadratic algebra of the rational d:

    y_l=exp(2χ_l)=(1+sqrt(d)a_l)/(1−sqrt(d)a_l),
    exp(M_t(e))=∏_l y_l^((e_(l−1)−e_l)/2).

Only rational operations on pairs u+v sqrt(d) occur. A real evaluation equals 1 exactly iff u−1=v=0, or the two nonzero coefficients have opposite signs and (u−1)^2=d v^2. This equality test remains valid even if d is a rational square. Thus the certificate is not a floating-point cancellation test of nearly equal rapidities. The independent replay constructs the four-cycle link from the actual incident simplex lists, and performs this exact test on all fourteen nonconstant sign masks at every true hinge. All 84 mixed local patterns are nonzero. It also checks d a_l² < 1/10000 everywhere. Hence |χ_l|<1/99 by the elementary integral of (1−x²)^(-1); consequently for any 0<|gamma|≤32,

    0 < |gamma M_t(e)| ≤ (32·8)/99 < 3 < π.

The stated π-period separation follows for all 84 mixed patterns, not just a nonzero-angle check modulo an unspecified phase. For numerical scale only, the smallest unmultiplied mixed |M_t(e)| in this witness is approximately 2.5637446e-8 radians. The certificate's guarantee of nonzero is exact; the approximate gap is not used as a lower interval bound. For a fixed nonzero gamma in the stated range, the positive distance to π Z is a finite minimum, and survives on a sufficiently small actual positive metric neighborhood. Constants may deteriorate near gamma=0 or when neighborhoods approach degenerate simplices.

For an arbitrary fixed nonzero finite gamma the same existence conclusion can alternatively be obtained by an arbitrarily small additional real (and then rational) independent perturbation of these actual vertex coordinates. In every mixed mask at least one coefficient of a link rapidity is nonzero. Holding the triangle and the other three complementary vertices fixed, vary that link vertex along a local rapidity curve in this spacelike normal plane. The corresponding mixed function is nonconstant analytic with a nonzero derivative. Thus its coincidence with any multiple of π/gamma has empty interior near the admissible reference. There are finitely many masks and only finitely many resonant multiples in a sufficiently small compact parameter box. A common perturbation avoiding all their closed zero sets exists; an open nonempty good box admits rational coordinates. This variant does not require that the displayed explicit rational coordinates avoid resonance for arbitrarily huge gamma. All other strict geometric and derivative inequalities below persist in that open construction.

## All six genuine internal curvatures on the free metric branch

At the explicit asymmetric flat witness fix all true exterior squared lengths except one true length AV_0², incremented by a real parameter s. AB²=x is free, never used as an exterior source. Every edge still has its actual incidence in the original complex. The native metric equation is

    E(x,s)= Σ_(t inner) ∂_x A_t(x,s) ε_t(x,s)=0,

since the actual free-length variation of the signed Regge action and its exterior boundary term reduces by the Schläfli identity. All exact squared lengths, areas and signed boost branches are in open nondegenerate Lorentzian charts. At s=0, E(x_0,0)=0 with all six deficits zero (genuinely flat embedded metric).

For clarity the same exact rational differentiation of the established original raw angle/Heron dyads is repeated at this **new** asymmetric configuration. For one native cell let T denote its edge-row matrix, N=[(-1,-1,-1,-1); I_4], ν=N(TgT^t)^(-1), M=ν N^t. For a true edge-squared-length differential dG of its Gram, write D=ν dG ν^t. For triangle t with complementary vertex indices a,b, let F_t be its Heron polynomial; then its contribution to sqrt(F_t) dε_t is

    2 |det(T)| [D_ab − (M_ab/2)(D_aa/M_aa+D_bb/M_bb)].

The result follows from the derivative of normalized timelike normal products in the common oriented signed boost convention; all denominators are nonzero by the already checked genuine tetrahedra. At flatness in the A_x ε derivative, only A_x dε survives. Thus the derivative of E is the same rational expression already verified at the previous symmetric free seam, with the actual changed squared lengths and Gram. The replay recomputes, from the eight actual 4-Grams, both E_x and E_s and every individual sqrt(F_t) deficit derivative.

The exact certificate gives −239 < E_x < −238, and 49/100 < −E_s/E_x < 51/100. In decimal diagnostic units E_x≈−238.42027930046768 and x'(0)≈0.49999999989855526. The real analytic implicit function theorem therefore gives one locally unique genuine nonlinear metric-stationary length x(s). After this true free variation, the exact signs of sqrt(F_t) ε'_t in order (AB C_+, AB C_−, AB V_0, AB V_1, AB V_2, AB V_3) are

    (−,+,+,+,+,+).

The approximate weighted derivatives are −0.001490876801502498, +0.0014908768017072233, 2340.5736604481353, 478.7537030096749, 2340.573660448135, and 478.7537030096748. The two pole curvatures, whose first derivatives vanished in the reflected special reference, are now both genuinely nonzero. The replay asserts all six exact nonzero and signed values before printing diagnostics. For every sufficiently small fixed nonzero s, all six actual deficits remain nonzero at the nonlinear metric root x(s). Strict signed four-volumes and spacelikeness persist by openness. These statements concern a genuine one-free-edge vacuum stationary metric, without imposing any selected independent spin.

## Exclusion of all real geometric spin stationary assignments near the curved free length

Fix one such small nonzero s, a fixed allowed gamma, and a sufficiently small closed x interval within the implicit uniqueness neighborhood that contains x_0 and x(s). Every simplex and shared tetra in this one-length family remains in the same regular phase chart. At a real geometric saddle of the original projected-vertex phase, the independent inner spin stationary equation necessarily requires each true hinge derivative, gamma times the signed chirality boost sum plus its discrete lift convention phase, to be in the Poisson lattice 2πZ. Within strict positive spin ratios the unit physical spin increment j→j+1 in one interior face preserves the SU(2) parity and triangle inequalities. Hence each interior face derivative must satisfy that equation independently while other spin variables are left free. The stronger exclusion by separation from πZ suffices independently of the convention offsets.

For any nonuniform geometric chirality assignment, at least one true hinge is mixed by the native connectivity above. The exact flat certificate's finite nonzero phase gap survives on an open (x,s) neighborhood, regardless of the real metric root condition. Shrinking the common interval and source once ensures that at least this hinge fails the spin equation throughout all such real geometric data.

For either uniform chirality, the genuine derivatives reduce to ±gamma ε_t(x,s). In the same sufficiently small neighborhood each is too small in magnitude to reach a nonzero π period. If all six derivatives could satisfy their stationary equations, then all six ε_t would have to be zero. This would imply the exact genuine free-length equation E(x,s)=0. Its only root in the chosen interval is x(s), where in fact every ε_t≠0. Contradiction. This excludes real geometric stationary points for both signs as well. At fixed nonzero s the maximum of the six distances of the uniform-sign boost derivatives from πZ has a strictly positive minimum on the compact interval: continuous nonnegative functions on that interval cannot attain an all-zero point. Thus neither a uniform nor a mixed real geometric orientation can escape through a different nearby unmeasured free AB length.

This exclusion has an immediate localized **original independent-spin sum** consequence, under the same smooth local stationary phase cutoffs as the earlier bulk chirality argument. In each actual near-geometric chart and fixed normalized spin-ratio region the bad hinge provides a unit physical spin phase increment with a denominator |1−exp(s_f)| bounded below uniformly, since its imaginary part stays separated from 2πZ. The original coherent spinor phase is linear in that spin at fixed other continuous variables, and the usual local symbol and polynomial face weights occur with the same actual spin lattice. After splitting by exact allowed discrete parities and using a smooth localization strictly inside the true positive nondegenerate spin domains, repeated summation by parts in that hinge yields arbitrary inverse powers of the common large spin scale λ for that localized contribution, with polynomial normalization factors absorbed by enough repetitions. This is the local argument of the original bulk chirality gap applied to the present true single-free-edge geometry, now also excluding the uniform signs. The finite number of sign and geometric charts permits a common neighborhood and partition. It is not suppression of every nongeometric or far-length part of the complete amplitude, a replacement of the independent spin sum by a Regge equation, or evidence of fixed-scale smooth Einstein dominance.

## Nonzero original unreflected coefficients without a reflection choice

The complete original eight-cell absolute theorem in [the earlier free-seam result](../continuum-eprl-free-seam-absolute.md) remains valid on these arbitrary normalized true exterior data; it depends on incidence and the fixed exterior label bound, not on reflection symmetry or choosing a classical metric stationary sector. Hence the true Gaussian exterior packet attached to the asymmetric curved exterior metric is well defined with all six independent internal spins and all true normalized intertwiners summed. For each finite λ, retain its actual geometric coherent boundary normals and Gaussian envelope (nonzero on the trivial admissible exterior labels) while varying the 32 genuine exterior phase tags. The exponent is entire in those finitely many complex phase tags by the exterior-polynomial and Gaussian domination of the prior theorem. Its trivial-exterior Fourier coefficient is the nonzero complete original vacuum coefficient times the strictly positive vacuum Gaussian weight: at zero labels all coherent outer tensors are the unique normalized scalar and the coefficient has the earlier independent positive reflection evaluation. Thus the entire amplitude is not identically zero as a function of its phases, even though its *intended* exterior metric is this non-reflection-symmetric one. A real analytic nonidentically zero function has a zero set with empty interior on the real phase torus.

Accordingly there are open dense sets of arbitrarily small true exterior phase perturbations of any specified geometric tag for which the original complete unreflected amplitude is nonzero. On a countable chosen large-spin sequence λ_n one can choose a single such fixed phase offset in any open neighborhood by intersecting these open dense sets (Baire on the compact real phase torus). This is a nonzero original complete amplitude statement with the genuine asymmetric exterior metric and no restoring inner projector or conjugate boundary pair. The inner spin equation exclusion above is independent of these exterior phase choices. It does not prove a polynomial lower bound, nonvanishing at the exact specified classical tag, dominance by the indicated curved metric, or interference-free probability for arbitrary unreflected amplitudes. In particular this generic nonzero statement does not turn the absent real geometric spin saddle into a present one. The earlier reflected nonselection probability and this nonreflected local stationary exclusion are distinct results.

**Verification.** The new Lean leaf EPRLFreeABMixedOrientation checks the actual six four-cycle connectivity, all-constant implication, nonzero local sign-difference structure and conservative phase-scale arithmetic. The independent exact rational and real-quadratic certificate checks the actual asymmetric geometry, all 84 mixed sign expressions, exact free-length Hessian and all six nonzero curvature derivatives. Real analytic continuation of the genuine metric branch, spin-lattice stationary derivative exclusion, the localized independent-spin summation and nonzero analytic exterior coefficient are analytical uses of the prior original EPRL results. No assertion of whole-amplitude or all-phase kernel formalization is made.
