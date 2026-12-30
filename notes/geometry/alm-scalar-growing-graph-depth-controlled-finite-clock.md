[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# High-spin actual scalar metric flow allowing growing graph depth and k lambda -> infinity

The previous finite-original-clock flow with nonzero graph creation controlled k lambda_k bounded by passing through a fixed loop-depth cutoff. We can permit much larger genuine Euclidean source effects with a growing-cutoff comparison:

    k -> infinity,  lambda_k=(1+beta_k²)^(-1)=O(k^(-a)),  a>1/3.

This includes the regime 1/3<a<1 where k lambda_k may diverge. For the same actual strictly positive scalar state preparation and the same nonconstant intrinsic shape orbit, the true loop count satisfies N/k->0 in probability, and the actual full grouped AL geometry, conserved positive scalar momentum and bounded inverse-volume matter readout still have their semiclassical limits at fixed ORIGINAL scalar time. This is not a fixed-beta large-spin conclusion. It improves the controlled regime by proving a uniform growing-depth graph estimate, without assuming uniform bounded creation coefficients on all histories.

## 1. Actual normalized source and choices of scale

Use the unchanged source, sector and clock of alm-high-spin-actual-scalar-clock-finite-metric-flow.md and alm-actual-scalar-finite-clock-nonzero-loop-semiclassical-flow.md: A_k=B_lambda,k/k² with actual B=L+lambda E, graph-preserving Lorentz L, genuine fixed spin-two insertion/deletion E, fixed original regularization constants, and positive source frequency k c_k sqrt((A_k)_+). All four old colors are k, and the fixed old graph carries the same nondegenerate positive intrinsic energy orbit. Original normalized strict-positive scalar band preparation psi_k=chi(A_k)u_k normalized again differs from the genuine bare projected root by o(1), with positive compact normalized source support, by the true bare-root Duhamel estimate from the preceding proofs. Choose the same smooth h_k equal to the genuine c_k sqrt on the cutoff support. The actual full physical unitary on that prepared state is exp[-it k h_k(A_k)], in ORIGINAL scalar field time t.

Fix b satisfying
    max(0,1-a) < b < 2/3 .
Such a choice is possible precisely in this sufficient regime a>1/3. Let M_k=max(1,floor(k^b)), and R_k=2M_k+2. In particular M_k/k->0 while k lambda_k/M_k->0. We shall prove the cut estimates with constants uniform as these cutoffs grow, then remove the cut in norm; there is no exchange of a fixed-M limit with a growing M_k without bounds.

## 2. Actual graph angular Schur estimate rather than a fit of valence coefficients

In the chosen rigid old graph the genuine source pair insertions and compatible adjoint deletions admit the following counting bounds at loop depth <=R+1. Separate the forward source into old-old, old-loop, and loop-loop constituent germ classes; include their exact physical adjoints afterwards.

A given original ordered pair has a unique output history up to source equivalence. Conversely a removable loop anchored on this particular old pair must have strictly highest contact with both old anchors. There is at most one such loop in an output. Those facts give uniform outgoing and incoming degree for every original-pair map. The old colors remain k on the fixed ordinary graph. Its actual angular coefficient is O(k²) in norm, since normalized new spin-two Haar multiplication is bounded and the two original magnetic momenta have norm O(k). Thus the old-old piece has norm <=Ck², independently of R.

For the other channels we use a conservative incidence bound valid even if many append choices are identified by graph symmetries. A parent of depth <=R+1 has four distinguished old germs and <=2(R+1) loop germs. There are at most C R ordered old-loop insertions and C R² loop-loop insertions, each with angular operator norm respectively <=Ck and <=C. The true angular coefficient is the original individual-germ magnetic cross product times the new independent bounded Haar mode; normalized averaging on the invariant representative is a contraction for each fixed incidence term. Distinct loops or pair choices whose outputs are equivalent must be summed in that block; the displayed number of terms permits this and does not assume graph independence.

Conversely any incoming parent graph orbit is obtained by deleting an actual loop from the output; there are at most R+1 such deletions. Given that parent, the number of source pair choices contributing to this orbit is no larger than its full old-loop or loop-loop outgoing pair count. This crude argument allows multiplicities from graph averaging or equivalent optional anchors. It only uses the fact that deleting a specified loop leaves a unique surviving graph, up to the true diffeomorphism orbit. Hence the sum of incoming block norms is <=C k R² for old-loop and <=C R³ for loop-loop. This estimate is intentionally weaker than trying to count only uniquely distinguishable new-germ anchors.

For an operator matrix between orthogonal genuine graph-angular Hilbert fibers the standard positive row/column norm Schur estimate is
    ||T||² <= (sup_output sum_input ||T_out,in||)
                 (sup_input sum_output ||T_out,in||).
It follows from weighted Cauchy-Schwarz applied to the norm of each block row, then summation over rows. Therefore, allowing the two directions of symmetrization as a fixed factor, the actual decomposed source satisfies on the relevant adjacent strips

    ||E_old-old|| <= C k²,
    ||E_old-loop|| <= C k R^(3/2),
    ||E_loop-loop|| <= C R^(5/2).                         (1)

No unbounded source is treated as a global bounded operator: (1)'s mixed terms are estimates on the indicated bounded-depth strips. At R=O(k^b), b<2/3, the resulting normalized source E/k² has uniformly bounded norm there, since R^(3/2)/k and R^(5/2)/k² are bounded (indeed vanish). The old-old bound extends to every depth as before.

Moreover every fixed iterated commutator of the normalized source pieces with old normalized Cartesian magnetic coordinates F gains the matching power k^(-1) with the SAME row/column scale. This follows term by term for the actual cross products: a commutator with normalized original J/k changes a normalized polynomial by a factor 1/k; fixed loop angular matrices and new Haar multiplication do not act on existing old flux variables. The old ordinary edges are rigidly distinguished, so graph symmetry averaging fixes those tensor identities. For the physical invariant polynomials the estimates consequently pass through the gauge and symmetry restrictions. In particular the growing-cut E/k² is uniformly smooth in the sense of the high-order commutator calculus of the preceding proof, not just uniformly bounded.

## 3. Genuine loop-depth tightness on a sublinear growing scale

Let F_M=min(N/M,1), where N is the true special-loop count, and Q_M=1 for N<=M, linear to zero by N=2M, zero thereafter. The true graph-preserving L commutes with these bounded graph effects. Every actual adjacent graph insert/delete changes either multiplier by at most 1/M. Thus (1) gives with M=M_k
    ||[A_k,F_M]|| + ||[A_k,Q_M]|| <= C lambda_k/M,            (2)
since all relevant input/output graphs have depth <=2M+2 and R=O(k^b), b<2/3. The finite-depth action on functions of these cutoffs ensures domain preservation for the chosen self-adjoint extensions exactly as before: F_M-I and Q_M map into bounded-depth spaces with bounded original A_k action for each finite k. Closure and adjunction identify the commutator on the full SA domain. No domain equality for unbounded angular products is asserted.

The smooth physical spectral function yields
    ||[k h_k(A_k),F_M]|| <= C k lambda_k/M
uniformly, by genuine operator Duhamel and its Fourier |u| moment. The initial psi_k tends in norm to the real bare root, for which F_M=0. Integrating gives
    sup_|t|<=T Pr_[U_k(t)psi_k](N>=M)
        <= sup <F_M> <= o(1)+C_T k lambda_k/M ->0.           (3)

Hence N/k->0 in probability over every fixed regular clock interval, because M/k->0. In this regime we do NOT claim N itself stays bounded; the true number of spin-two loops may grow.

Let A_k^R be the true normalized source compressed to depth <=R and continued by zero outside. At finite k,R it is bounded self-adjoint; all true interior channels/adjoints remain in the comparison. Since Q_M lies inside the last depth and the source changes depth by one, A_k^R Q_M-Q_M A_k=[A_k,Q_M]. Fourier and time Duhamel give
    sup_|t|<=T ||exp[-it k h_k(A_k^R)] Q_M
                   -Q_M exp[-it k h_k(A_k)]|| <= C_T k lambda_k/M.
Using (3), (1-Q_M)^2<=F_M and true initial norm closeness to u_k now gives the NORM comparison
    sup_|t|<=T ||U_k(t)psi_k - exp[-it k h_k(A_k^R)]u_k|| ->0.       (4)

Here R=R_k grows with k. We have justified this using the actual source, rather than taking an iterated fixed-depth result and simply exchanging its limits. The cutoff remains strictly a comparison, and the entire original evolution is used on the left.

## 4. Uniform growing-cut old-shape commutator and high-order concentration

On the growing depth-R comparison space replace only the four old-old normalized Lorentz spectral functions by the fixed regular smooth extensions as in the previous local trajectory proof. Denote that bounded actual cut source by A_k^(R,sm). The four original-leg smooth intrinsic operator, identity on the loop slots, is A_k^(old,sm). Keep every other true mixed/small Lorentz and Euclidean term.

All mixed old-loop constituent pair functions are uniformly smooth in old normalized coordinates as proved in the preceding fixed-depth proof: the old-k and fixed-spin-two pair eigenvalues normalize to m+O(1/k) for m=-2,...,2, their quantum cross norms after division by k² have a fixed positive interior margin in the square-root argument, and the angle stays separated from ±1. Thus the normalized mixed Lorentz sum is O(R/k) in every fixed smooth-coordinate seminorm. Loop-loop Lorentz terms contribute O(R²/k²) in norm and commute with original old flux coordinates. From the uniform Schur and smoothness in section 2, the true Euclidean perturbation contributes O(lambda_k) in the same seminorms on this growing space. Consequently

    A_k^(R,sm)=A_k^(old,sm)+D_k,
    D_k=delta_k times a uniformly smooth coefficient family,
    delta_k=R/k+R²/k²+lambda_k ->0.                            (5)

The statement is about actual angular operators on the true cut space, including all parent incidences, not the finite leading graph-word model. Uniform smoothness means each fixed repeated commutator with old normalized F has its appropriate power of k^(-1), with constants uniform as R grows; this is precisely why the row/column estimates were checked also for the commutators. Applying Fourier Duhamel to h_k of the two bounded sources in (5) gives a difference delta_k times a uniformly smooth family, with the same seminorms. Commuting with any old polynomial therefore gains an additional k^(-1); multiplying by the physical scalar frequency scale k gives only O(delta_k).

Use the old gauge-invariant pair and cubic coordinate polynomials on every graph, with their classical values along the previously constructed nonconstant closed four-unit-vector shape orbit. Their Poisson brackets close in invariant dot/triple polynomials by contraction of epsilon tensors, and the exact quantum ordering errors cost O(1/k). Thus the old-coordinate Heisenberg derivative for the ACTUAL smooth cut generator k h_k(A_k^(R,sm)) differs from its limiting classical value by
    sum_j C_j(t) Y_j + O(delta_k) times smooth coefficient + O(1/k) times smooth coefficient,
where Y_j are centered invariant observables and all fixed smooth seminorms are uniform in k,R_k. This follows from the exact same polynomial telescoping and smooth divided-difference calculus as before; the added O(delta_k) now need not be as small as 1/k. The limiting symbol still comes from the original intrinsic source with c_k->c0; its specified classical orbit is independent of the growing cutoff.

Let epsilon_k=k^(-1/2)+delta_k. The initial genuine Gauss-projected bare coherent vector has centered invariant word norms <=C_m k^(3/4) k^(-m/2) by the product-coherent estimates and actual Haar projection norm. The positive intrinsic broad-band projection changes it by faster than any fixed inverse power in norm, from the previous initial high-moment spectral concentration, and therefore does not change these estimates. For a centered word of length m moving smooth coefficients to the left costs k^(-1) per lost factor as previously. A delta_k remainder loses one centered factor before the commutator moves. The integrated differential bound at length m has lower-length terms with coefficients bounded by
    C_m[k^(-r)+delta_k k^(-(r-1))] <=2 C_m epsilon_k^r,     1<=r<=m.
All constants are uniform over the growing graph cut, by (5). Induction in word length and Gronwall therefore yield
    sup_|t|<=T ||Y_(alpha1)...Y_(alpham) psi_R,k^sm(t)|| <= C_(m,T) k^(3/4) epsilon_k^m.     (6)
The same concentration estimate holds with a smooth coefficient acting before the word; move it left with the counted commutators. Exponentials of uniformly smooth bounded operators have commutator seminorms growing only polynomially in the Fourier time, so they satisfy the corresponding estimates.

For our a,b, epsilon_k decays with a definite inverse power of k (at least some r>0, since R/k=O(k^(b-1)) and lambda_k=O(k^-a)). Thus choosing arbitrarily high but FIXED word order m makes the right side of (6) smaller than any requested fixed inverse power. This is what permits removal of the smooth regular angle patch in the actual growing graph cut; no illicit uniform Lipschitz claim for the original problematic pair angle endpoints is needed.

## 5. Remove the smooth old-pair patch and the growing true cutoff

On the comparison trajectory in its compact regular classical interval, the actual difference A_k^R-A_k^(R,sm) consists only of the old-pair spectral function differences supported outside a fixed regular guard. They are uniformly bounded, vanish in the relevant regular subinterval and on any vector B psi_R,k^sm with a smooth uniformly bounded coefficient B have norm controlled by high powers of the old centered pair deviations through the spectral theorem. Therefore (6) bounds this difference by O(k^(3/4) epsilon_k^m) for every chosen fixed order m, with constants depending polynomially on Fourier times for B=exp(iu A_k^(R,sm)). Duhamel for h_k of the two bounded normalized cut operators and Fourier integration has that same bound. Multiplying by the physical original-time scale k and applying genuine unitary norm Duhamel leaves

    sup_|t|<=T || exp[-it k h_k(A_k^R)]u_k - psi_R,k^sm(t) ||
                 <= C_m k^(7/4) epsilon_k^m ->0
for sufficiently large fixed m, because epsilon_k decreases polynomially. This proves actual old-pair and cubic concentration on the true growing-cut unitary. It does not presume that the full unbounded positive root is globally smooth; its strict positive compact-band spectral realization in section 1 and the cutoff comparison (4) are what justify this calculation.

On histories below R_k, each actual total-ray normalized generator differs from its original F_i by operator norm <=C R_k/k->0, since every additional genuine endpoint has fixed spin two. The full oriented AL cubic reduces by exact total Gauss closure to the nonzero tangent factor times the triple product of the true total-ray generators. Its normalized operator differs from the original old triple by O(R_k/k) uniformly on the comparison space. Likewise the true total-ray pair Gram data differ by O(R_k/k). Thus the actual normalized AL volume and total-ray shape observables converge in probability to the same deterministic intrinsic classical orbit on the cut history. All statements use bounded spectral events, not moments of a possible unbounded volume tail.

Finally (4) transfers these bounded measurement statements to the true original-clock full graph-changing scalar source, at fixed finite original time, uniformly on the same regular interval. The actual normalized AL volume V_AL/(nu_k k^(3/2)) changes along the explicit nonconstant classical orbit, and the actual grouped pair data converge to the corresponding closed shape. The genuine conserved positive scalar momentum divided by k converges to the prior value sqrt(2s_0 e0) by the same bare-root true spectral preparation and compact positive-band concentration, independently of the graph cutoff. A bounded regular inverse-volume charge quadratic readout consequently follows the previous actual scalar density limit, now allowing a potentially growing number of true inserted loops. In particular no geometric estimator simply substitutes the old conserved areas for the internal AL volume: (1)–(6) control the actual full-source state, and the grouped-minus-old operator comparison is valid precisely because the true occupation has been shown sublinear in k.

We do not prove a fixed β or arbitrary k lambda regime, nor arbitrary spatially correlated evolving graph sectors. The sufficient exponent a>1/3 comes from the conservative graph Schur bound, not from a claim of a sharp physical threshold. A stronger incoming-angle/graph-incidence estimate or a different genuine continuum control would be needed to remove it. No claim is made here about the limiting distribution of N on its growing sublinear scale or about its pointwise positive occupation lower bound in this regime. The previous k lambda->gamma>0 regime supplies an independent nonzero original-time graph-creation theorem. The actual original clock, exact physical point-space and positive matter branch remain unchanged throughout.

**Verification.** ALMScalarGrowingDepthFiniteClock.lean checks the exact finite weighted Cauchy-Schwarz inequality via centered-sum polynomial identities, nonnegative row/column products, graph Schur degree inequalities k²R³ and R⁵, and the finite bounded-count event comparison. The normalized angular operator bounds with true graph incidences, uniform commutator Fourier estimates, growing-cut SA domain comparison, high-order concentration and true full-volume limit are the explicitly controlled analytic argument above.
