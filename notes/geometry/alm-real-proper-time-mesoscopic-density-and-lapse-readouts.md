[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True ordered matter-density and scalar lapse fluctuations at real proper-time sections

On the real simultaneous physical parallel refinement r=j²,k=j³, the original fixed-beta dust and positive scalar generators now have actual full-source mesoscopic shape dynamics. Their leading positive matter density and material proper time agree under the independently derived scalar lapse calibration, while their original shape drift differs by the physical inverse-volume gradient. We now compute the actual ordered **matter-density readout** at the same mesoscopic scale, including its joint finite-time law with the original source and grouped geometry. The two clocks give the same initial physical density variance but in general different real proper-time displacement of its mean. We also obtain the true ordered scalar lapse pulse statistics and their operational sequential proper-duration fluctuation. No energy/volume commutativity or unbounded dust second action is assumed.

## 1. First-action spectral differentiation without an unproved dust second moment

The actual regular simultaneous refinement estimates provide, for each normalized true self-adjoint source C_k (dust C_k=H_D/sqrt(k) in energy units or scalar C_k=B/k²),
    sqrt(k)(C_k-c_k(n)) xi_k(n)=eta_k(n)+o(1),               (1)
uniformly on the projected near-coherent parallel products xi_k(n)=P_Gu_n/N0 with axes n=n^0+O(k^-1/2). Here c_k(n) is the genuine corresponding finite intrinsic energy center in those units and eta_k(n)=P_G L_c(n)u_n/N0 is the actual collective first excitation from the original classical source gradient at n. The dust ordered source comparison with real inverse volume proves (1) using the original full source; the scalar pre-root residual proves it independently. Their earlier genuine first-action norm estimates imply concentration of C_k about its center on these packets. The centers lie in a fixed compact positive interval near the selected regular b0 or e0. We require no uniform norm bound of the full normalized dust operator on arbitrary first-loop volume fibers.

For ANY collective first-excitation vector eta_v,k=P_G L(v)u_n/N0 with a fixed bounded real grouped tangent coefficient, the normalized true C_k also has spectral concentration at c_k(n) in the following sense:
    ||1_{|C_k-c_k(n)|>delta} eta_v,k|| ->0                   (2)
for each fixed delta>0. Indeed approximate that vector in physical norm by the finite coherent rotation difference quotient at a small fixed epsilon, as in the scalar true second-action proof. Its error is O(|epsilon|) uniformly in k by the genuine grouped weighted magnetic moment estimates. The two vectors forming the quotient are projected real near-coherent products with axes differing by O(epsilon/sqrt(k)), and their true normalized source centers differ by O(epsilon/sqrt(k)) using the actual bounded finite-center derivatives. Their actual source-tail probability goes to zero by the real first-action estimates; the bounded far spectral projection can be transferred to their difference quotient with the fixed epsilon. Send k to infinity first and then epsilon to zero, which proves (2). This uses only a bounded spectral projection, unlike a false inference about the unbounded source action on every first-excited dust vector.

These observations imply a useful actual spectral differentiation lemma. Let f be bounded smooth on R, with uniformly continuous derivative in a common neighborhood of the positive centers. Its Taylor remainder R_c(x)=f(x)-f(c)-f'(c)(x-c) obeys |R_c(x)|<=epsilon(delta)|x-c| inside |x-c|<=delta, with epsilon(delta)->0 uniformly in c. Globally |R_c(x)|<=C_delta |x-c| for centers in the fixed compact range, because f is bounded and f'(c) is bounded. Apply the true spectral theorem on (1):
    sqrt(k)||R_(c_k)(C_k)xi_k||
       <=epsilon(delta) sqrt(k)||(C_k-c_k)xi_k||
         + C_delta ||1_{|C_k-c_k|>delta} sqrt(k)(C_k-c_k)xi_k||.
The first factor is uniformly bounded and the second term tends to zero by (1)-(2). Then delta->0. Thus
    sqrt(k)[f(C_k)-f(c_k)]xi_k
       = f'(c(n)) eta_k(n)+o(1),                             (3)
where c(n) is the actual leading source symbol (replace f'(c_k) by f'(c) using their convergence). On every collective first-excitation vector the bounded f(C_k) itself tends in norm to f(c(n)) by (2). Equation (3) is a strong actual differentiation result, but requires only the first-action residual plus concentration of its limiting derivative vector. It does NOT require a second unbounded power of the inverse-volume dust source.

Another necessary consequence concerns true compression to a fixed compact positive band I containing all sufficiently large centers in its interior:
    sqrt(k)||(1-P_I)xi_k|| ->0,    P_I=1_I(C_k).              (4)
Indeed on the complement |C_k-c_k|>=delta>0 and one may bound the left side by delta^-1 times the actual derivative vector spectral tail used above. On each first-excitation vector the unscaled (1-P_I) norm goes to zero by (2). This sharper estimate is why the subsequent true positive-band compression does not spoil first-order mesoscopic expansions.

The same arguments hold uniformly on our finite near-coherent rotation parameter families. All near-coherent and first-excited vectors are obtained in the exact grouped maximum-spin image and use the original normalization N0; the physical projection bounds are those established before, not new old-valence estimates.

## 2. Actual ordered density and lapse expansions on the real positive bands

Write V_k=V/k^(3/2) for the genuine grouped physical AL volume normalized by k at each initial graph. Its classical value on the near-coherent shape is v(n)>0, including the physical volume unit and original nonzero orientation convention. On the exact grouped maximum-spin image the original volume function has the standard regular first-order spectral/group expansion
    sqrt(k)[F(V_k)-F(v(n))]xi_k
          = P_G L_(F∘v)(n)u_n/N0+o(1)                      (5)
for every fixed bounded smooth cap F equal to the stated volume function near the regular support. This follows from the genuine cubic group linearization and the ordinary smooth spectral remainder; the fixed coherent high-order tails remove rare regular-patch failures. On a collective first-excitation vector the same bounded volume cap acts as its scalar value with norm error tending to zero, by the same coherent difference quotient argument on the exact grouped representation. The original volume is not replaced by its expectation as a finite-color operator. Only the bounded cap on the selected nondegenerate small fluctuation state is being expanded.

For composing bounded operators it is important that (3),(5) hold as vector-action estimates, and that the factors act as their limiting scalar on every collective first-excitation vector. Thus for an ordered product f(C) M(V) f(C) one may expand the right factor on xi, then the middle factor, then the left factor, retaining all actual order; each already first-order vector is acted on by the other factor's limiting scalar plus o(1). The resulting first variation is exactly the ordinary product derivative of its real symbol, without assuming the original factors commute at finite color. Remainders multiplied by bounded factors stay o(k^-1/2). Fixed compact positive-band compression on both sides has no effect on this first-order estimate by (4) for the zeroth-order vector and (2) for the first-order vector. We may use smooth bounded f functions globally equal to the desired original energy/charge factors on that fixed positive band; on the band this is the exact same actual physical ordered operator.

In the dust theory use the original positive signed-energy band of D_k=H_D/sqrt(k), its actual energy square root D_k^(1/2) within that band, and a bounded positive smooth F(V_k) equal to the true reciprocal physical volume near v0. The previous physical ordered normalized rest density is the band operator
    R_D,k=P_D D_k^(1/2) F(V_k) D_k^(1/2) P_D,
where its finite-color meaning is k rho_D with the fixed physical volume calibration. The actual energy sqrt on its positive band can be extended by a smooth bounded function on the whole source spectrum for the expansion. In the scalar theory use the genuine charge Q_k=P_phi/k=sqrt(2s B_k/k²) on its strictly positive pre-root band P_phi^band, and the actual ordered normalized kinetic density
    R_phi,k=(1/2) P_phi^band Q_k F(V_k)² Q_k P_phi^band.
The separate original sources give true finite centers e_k(n)=s b_k(n)/v(n) and p_k(n)=sqrt(2s b_k(n)). The corresponding central density in both ordered readouts is therefore exactly the common real finite scalar
    rho_k(n)=s b_k(n)/v(n)².
Its leading actual physical symbol is rho(n)=s b(n)/v(n)². The preceding bounded-factor expansion proves for BOTH true ordered density operators
    sqrt(k)[R_k-rho_k(n)]xi_k(n)
       = P_G L_rho(n)u_n/N0+o(1),                           (6)
where L_rho(n)=sum_a grad_a rho(n) dot (J_a^tot-k n_a)/sqrt(k). This is not obtained by differentiating an assumed commuting dust density; it uses genuine spectral functions of the original inverse-volume source and the true ordered cap readout. The actual finite scalar center is retained, because the finite intrinsic b_k-b need not be negligible after multiplying by sqrt(k).

For the original positive scalar clock also use its earlier genuine normalized ordered material lapse
    N_phi,k = P_phi^band Q_k^(-1/2) Vcap(V_k) Q_k^(-1/2) P_phi^band,
where Vcap is bounded positive and equal to genuine normalized volume near v0. This is the physical lapse V/P_phi divided by sqrt(k), exactly the readout determining the true material-proper duration of scalar sections theta=sqrt(k) Delta phi. Define
    ell_k(n)=v(n)/p_k(n),  ell(n)=v(n)/p(n), p(n)=sqrt(2s b(n)).
The same ordered expansion gives
    sqrt(k)[N_phi,k-ell_k(n)]xi_k(n)
       = P_G L_ell(n)u_n/N0+o(1).                           (7)
All these actual operators are bounded self-adjoint on their selected positive physical source band (or extended by zero outside for bounded spectral tests). The centered, sqrt(k)-scaled operators are finite self-adjoint readout generators in their own right. Equations (6)-(7) specify their actual first-order action on the genuine near-coherent physical vectors, including the exact ordered readout prescriptions used for the original finite-proper-time comparisons.

## 3. Joint true finite pulses and temporal statistics of these matter readouts

As in the genuine centered source pulse theorem, define bounded physical characteristic pulses of the actual centered density Rtilde= sqrt(k)(R_k-rho_k(n^0)) and scalar lapse Ntilde=sqrt(k)(N_phi,k-ell_k(n^0)). These pulses are geometry/matter measurement tests; they are not asserted to generate natural source time evolution. The near-coherent vector action residual (6)-(7) allows exactly the same norm comparison to collective grouped linear pulses generated by grad rho(n^0) or grad ell(n^0). Indeed along the corresponding unprojected linear group rotation the axes change by O(k^-1/2), and the first change of the actual finite center cancels the change of the centered magnetic Z_a as in the previous true source comparison. Their finite centers have tangent derivative converging to the leading one (from the genuine finite b_k derivative estimate and regular volume). The actual bounded readout unitary Duhamel estimate then transfers the first-order residual uniformly over finite readout pulse parameters. No approximation of the full source outside the physical states tested here is required.

Every such pulse preserves the near-coherent comparison form after projection in the limit, so the actual bounded mixed sequence norm proof of alm-real-clock-absolute-energy-and-mesoscopic-shape-joint-weyl.md extends to the new readout generators. The same genuine reduced Gauss Weyl state gives every fixed finite mixed test of actual source frequency, normalized grouped shape pulses, and scaled density/lapse readout pulses. For the positive-band compressed readout one can work in the inherited full physical source Hilbert with the specified compression. Equation (4) ensures that inserting the fixed original positive spectral band projector at finite stages causes no leading mesoscopic error on the explicit near-coherent comparisons. The actual original physical preparations projected into the selected positive band differ from the bare coherent state by a norm tending to zero (indeed with the stronger bound (4)); bounded pulse tests have the same limits.

At actual dust proper t=T the density pulse is the true original (U_D(T)^* exp(iu Rtilde_D) U_D(T)), not an independently postulated matter Hamiltonian. The joint law gives its genuine limiting characteristic function
    exp[i u T Omega(v_rho,v_D)] exp[-u² C_phys(v_rho,v_rho)/2],
where v_rho=grad rho, v_D=grad h_D with h_D=s b/(hbar v). At the actual scalar section theta independently calibrated to common proper duration T by theta=(p0/v0)T, its original evolution is (U_phi(theta)^* exp(iu Rtilde_phi) U_phi(theta)), yielding
    exp[i u (p0/v0) T Omega(v_rho,v_phi)]
                        exp[-u² C_phys(v_rho,v_rho)/2].     (8)
Here v_phi=grad(p/hbar). Thus both independently quantized true matter densities have the same mesoscopic Gaussian variance at this reference shape and already matched leading positive mean density, but their Gaussian displacement coefficient can differ in the same independently calibrated material proper duration.

The difference of these actual mean displacements is
    T Omega(v_rho, v_D-(p0/v0) v_phi)
      = - (T s b0/(hbar v0²)) Omega(grad rho,grad v)
      = - (T s² b0/(hbar v0⁴)) Omega(grad b,grad v).         (9)
This is the physical symbol derivative of the original dust inverse-volume sandwich as seen by an actual matter-density observable at nonzero original time. It would be incorrect to infer equal mesoscopic matter histories merely from the matched leading e0/v0=p0²/(2v0²). We next show that (9) is genuinely nonzero at some regular shapes of the original physical sector, rather than a formal expression which might vanish identically.

## 4. Concrete nonzero intrinsic/volume bracket in the actual regular shape manifold

For the four equal-unit flux closure manifold let x=n1 dot n2, y=n2 dot n3, z=-1-x-y be the other distinct pair dot. The genuine oriented triple square is 2(1+x)(1+y)(1+z) on the selected nondegenerate branch. In the all-negative pair region the actual intrinsic b(n) is a fixed positive multiple of
    f(x)+f(y)+f(z),
    f(d)=sqrt(1-d²) [arccos d-pi/3],
including the same fixed ordered cross-pair coefficient. This regular shape has three opposite equal dot pairs; all are eligible by the original four distinct tangent rays. The genuine volume v is a fixed positive multiple of [2(1+x)(1+y)(1+z)]^(1/4). The physical symplectic bracket in these two real shape coordinates is Omega(v_X,v_Y)=-q0!=0; hence nonparallel gradients of b and v give a nonzero bracket.

Up to the fixed nonzero constants and v/4, the determinant of their gradients is
    D=(f'(x)-f'(z)) [1/(1+y)-1/(1+z)]
       -(f'(y)-f'(z)) [1/(1+x)-1/(1+z)].                    (10)
This is the actual closure geometry derivative, not an arbitrary independent shape-coordinate variation. Consider x=-1+epsilon, y=-a epsilon, z=-(1-a)epsilon for fixed 0<a<1, a!=1/2 and small epsilon>0. All three pair dots are regular negative interior points and the oriented triple square is positive; after selecting one sufficiently small fixed epsilon the entire construction stays on a fixed nondegenerate patch. The actual f derivative obeys f'(x)=O(epsilon^(-1/2)) near x=-1, directly by differentiating its true cross-angle function,
    f'(d)= -d[arccos d-pi/3]/sqrt(1-d²)-1.
The first bracket of inverse denominators in (10) is O(epsilon), so the first product tends to zero. At the regular origin f''(0)=-pi/6, by differentiating this same expression. Therefore
    f'(y)-f'(z)=f''(0)(1-2a)epsilon+o(epsilon),
whereas the second inverse denominator bracket is 1/epsilon+O(1). Consequently
    D -> -f''(0)(1-2a) = (pi/6)(1-2a) !=0.
Thus for sufficiently small but FIXED positive epsilon equation (10) is nonzero at a real nondegenerate admissible closed shape. Both b0 and v0 are strictly positive there. Its signed q0 is nonzero. It follows that the actual density displacement difference (9) is nonzero at common finite material proper duration T!=0 on this physical shape family. This is a real difference of the original two source/readout histories, not a numerical or sign artifact at exactly degenerate volume.

## 5. Actual scalar matter lapse fluctuation and its proper-duration tests

The true scalar ordered lapse symbol ell=v/p and the same physical kinetic density rho=p²/(2v²) obey the exact relation
    rho=1/(2 ell²),    grad rho= -ell^(-3) grad ell.
Their leading nontrivial quantum fluctuation coefficients in the actual joint Weyl state are thus collinear with negative factor: at any genuine fixed scalar section their limiting centered measurement laws are perfectly anticorrelated commuting Gaussian statistics. More precisely all finite mixed bounded pulses of those two actual ordered readout generators converge to the corresponding commuting linear combination of the same reduced physical Gaussian variable plus their genuine section-dependent deterministic phase translations. The finite-color ordered operators need not commute; their actual joint pulse limit is what is asserted.

At a true scalar section theta, (7) and the genuine mixed pulse proof give the ordered lapse characteristic function
    exp[iu theta Omega(v_ell,v_phi)] exp[-u² C_phys(v_ell,v_ell)/2].
At finitely many scalar sections theta_i, all mixed time-evolved lapse pulses may be treated by inserting the genuine original scalar source unitaries between the actual ordered lapse probes. Each corresponding limiting linear lapse coefficient is the same v_ell, with its own phase shift theta_i Omega(v_ell,v_phi). The exact material-time pulse at each section is defined using the actual original scalar-clock evolution and the old positive-band ordered lapse readout, not an external classical random time.

In particular define a bounded sequential proper-duration characteristic test using the actual lapse readouts at midpoint quadrature sections of a fixed partition of [0,Theta]. For partition steps d_i and midpoints theta_i, use the ordered product of genuine physical pulses
    product_i exp[i tau d_i U_phi(theta_i)^* Ntilde_phi,k U_phi(theta_i)].
For each FIXED finite partition this is an actual bounded operator made of the original source's true unitaries and the true ordered lapse's bounded functions. The computed limiting mixed pulse law gives its physical expectation
    exp[i tau (sum_i d_i theta_i) Omega(v_ell,v_phi)]
       exp[-tau² (sum_i d_i)^2 C_phys(v_ell,v_ell)/2].
The exact midpoint identity sum_i d_i theta_i=Theta²/2 (for uniform or arbitrary complete midpoint partition) and sum_i d_i=Theta imply the same Gaussian characteristic for the accumulated fluctuation already at each fixed midpoint partition in the large-spin limit. Sending further partition fineness to zero after this limit therefore yields the operational proper-duration fluctuation with mean Theta² Omega(v_ell,v_phi)/2 and variance Theta² C_phys(v_ell,v_ell). Its leading unscaled duration is the independently proved true material lapse integral ell0 Theta; the finite fluctuation centering here uses the genuine deterministic ell_k(n^0). This is an iterated bounded sequential characteristic test of the time-integrated local readout; because the limiting lapse coefficients commute at all those sections, their order is irrelevant in that limit.

We do NOT identify this result with the spectral law of the exact strong-integral proper-duration operator centered and scaled by sqrt(k) in a simultaneous arbitrary partition/high-spin limit. That stronger result would require controlling Trotter/readout commutators uniformly before the high-spin limit or a separate strong operator integration theorem. The earlier genuine unscaled ordered integral convergence remains valid. The present result provides actual finite-time joint lapse observations and their well-defined iterated duration characteristic tests, rather than treating the normalized scalar lapse fluctuations as a deterministic number or assuming a joint exact PVM with geometric observables.

The ordinary dust time parameter is already material proper time, and has no analogous internal lapse readout spread in that deparametrization. This explicit difference, together with (8)-(9), is a matter-sensitive physical distinction of the two original local quantum models despite their matched leading metric and density horizon. No general spatial propagation, full continuum vacuum GR, or universal equivalence/no-equivalence theorem of both clocks is inferred.

**Verification.** ALMRealMesoscopicDensityLapse.lean checks the near/far first-action spectral Taylor error, exact ordered-readout first variation, true positive matter density/lapse algebra and derivative, reduction of the density displacement difference to the intrinsic-volume symplectic bracket, nonzero near-flat bracket coefficient and exact midpoint proper-duration fluctuation quadrature. The actual derivative-vector spectral concentration and true bounded positive-band readout expansion, joint real source/readout pulse norm limits, explicit regular physical gradient argument and finite sampled lapse characteristic law are the analytic proof above, using the original verified simultaneous source comparisons.
