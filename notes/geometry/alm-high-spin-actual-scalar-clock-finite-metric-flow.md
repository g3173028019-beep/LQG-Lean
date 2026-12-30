[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Controlled high-spin normalized interior geometry motion at finite original scalar time

We construct a genuine semiclassical local geometry trajectory for the actual positive ALM scalar clock on a nondegenerate closed four-ray star, in the explicit regime
    k -> infinity, lambda_k=(1+beta_k²)^(-1) ->0, k lambda_k ->0.
The original scalar field time is kept fixed, not rescaled by k. The true normalized AL volume, pair flux Gram data, and positive matter charge have deterministic limits along a nonconstant classical shape orbit. The source is the full original graph-changing positive square root; a graph-preserving intrinsic dynamics is used only as a controlled comparison. This is a double-scale large-spin/large-beta result, NOT a fixed-beta semiclassical limit or a spatially propagating Einstein continuum theorem.

## 1. Original colored root and limiting scalar symbol

Use the genuine selected common QSD/Master original physical graph sector with all four old-link spins equal to the high integer k at a surrounding noncoplanar four-ray star and the unchanged allowed spin-two special loops. Put L=2 C_L, E=C_E+C_E^dagger, B_k=L+lambda_k E, as in the original arXiv:1702.01688 I.14–I.19, II.5. Keep alpha=3, the averaging constants fixed and positive intrinsic kappa_2, and the stated original permitted loop contact convention. The true scalar frequency is

    A_phi,k = sqrt(2s_k)/hbar sqrt((B_k)_+),
    s_k=(1+beta_k²)/(32 pi G beta_k²).

In this regime c_k=sqrt(2s_k)/hbar tends c_0=sqrt(2/(32 pi G))/hbar; the difference is O(lambda_k). The area/volume units involving beta_k are retained when normalizing the metric, not used as an additional time adjustment.

The true L on the ordinary bare graph preserves its finite invariant intertwiner block. To analyze it we first work on the full four-spin magnetic tensor before the Gauss projection. Let F_i^a=J_i^a/k, with ||F_i^a||<=1, [F_i^a,F_j^b]=(i/k)delta_ij epsilon_abc F_i^c and F_i²=1+1/k. For i!=j put D_ij=F_i dot F_j, a bounded self-adjoint polynomial. The exact old-root normalized intrinsic operator is

    L/k² = L^act_k = kappa_2 sum_(ordered i!=j) ell_k(D_ij),
    ell_k(d)=sqrt((1+1/k)^2-d²-d/k²)
                 [-pi/3+arccos(d/(1+1/k))].                   (1)

The sqrt and arccos here are the actual pair spectral functions on their allowed finite channel spectra. In particular the quantum -d/k² cross-norm term is included. The operators L^act_k are uniformly bounded on this root. On compact subintervals of (-1,1), ell_k and all fixed derivatives converge with O(1/k) to

    ell(d)=sqrt(1-d²)[-pi/3+arccos d].

The classical limiting function L_cl=kappa_2 sum_ordered ell(f_i dot f_j) is the genuine original intrinsic source symbol. On closed equal-length unit face fluxes, X=f1 dot f2=f3 dot f4, Y=f1 dot f3=f2 dot f4, Z=f1 dot f4=f2 dot f3=-1-X-Y. Thus L_cl=4 kappa_2[ell(X)+ell(Y)+ell(Z)]. The limiting ORIGINAL scalar-time Hamilton symbol is h=c_0 sqrt(L_cl) on a positive regular region. This scale follows because the true intrinsic frequency is k times the normalized square root and the normalized spin commutators are 1/k; no time rescaling is introduced.

## 2. An actual nonconstant classical shape orbit in the regular region

Choose positive a,b,c with a²=5/16, b²=27/80, c²=7/20. Their squares sum to one. Take the surrounding closed face vectors

    f1=(a,b,c), f2=(a,-b,-c), f3=(-a,b,-c), f4=(-a,-b,c).

They are unit, sum to zero and have oriented normalized triple W=f1 dot(f2 cross f3)=4abc>0. Their three pair coordinates are X=-3/8, Y=-13/40, Z=-3/10. The initial L_cl is strictly positive because all these d are negative and each original intrinsic angle factor is positive. All pair labels lie in a regular compact interval bounded away from the parallel or antiparallel singularities, and W is nonzero.

Use the product spin Lie-Poisson bracket {f_i^a,f_j^b}=delta_ij epsilon_abc f_i^c. Rotational invariance of h preserves closure; each spin length is conserved. On closed equal unit shapes direct vector differentiation gives

    {X,Y}=W,
    {X,W}=(1+X)(Z-Y),
    {Y,W}=(1+Y)(X-Z),
    {Z,W}=(1+Z)(Y-X),
    W²=1+2XYZ-X²-Y²-Z²=2(1+X)(1+Y)(1+Z).

Hence {L_cl,W}/(4 kappa_2)=g(X)(Z-Y)+g(Y)(X-Z)+g(Z)(Y-X), where g(x)=(1+x)ell'(x).

This expression is strictly nonzero for the given shape, by an exact sign bound rather than a numerical derivative. Write A(x)=arccos x-pi/3 and t(x)=sqrt((1+x)/(1-x)). Then g(x)=-(1+x)-A(x)x t(x). Differentiating gives the sign of g'' as the sign of

    (2+2x-x²)sqrt(1-x²)-A(x)(2+x).

Indeed the omitted positive factor is t(x)/(1-x²)^2. On [-2/5,-3/10], the first factor is at most (131/100)(24/25)=3144/2500, while A(x)>=pi/6+(-x)>=4/5 by arcsin u>=u and pi>3, so the second product is at least (4/5)(8/5)=32/25. Their difference is <=-14/625. Thus g is strictly concave on the interval containing the three strictly ordered pair values X<Y<Z. The cyclic expression is (Y-X)(Z-Y) times the difference of successive secant slopes of g, which is strictly negative. Consequently the actual classical scalar Hamilton equation dot W={W,h} is nonzero at preparation, with sign positive for the chosen convention. Smooth ODE existence and continuity yield a fixed nonzero time interval [-T0,T0] over which all pair coordinates remain in a slightly larger compact regular interval, L_cl stays at its positive initial value e0 by Hamiltonian conservation, and the volume symbol sqrt(|W(t)|) changes by a nonzero finite amount independent of k at some fixed t0>0. This supplies an actual nonconstant classical solution; the following steps verify that the original quantum state approaches it on the whole interval, not just at its initial derivative.

## 3. A smooth intermediate magnetic Hamiltonian and uniform high-order localization

Here are the analytic estimates needed to control actual nonsmooth inverse square-root/angle spectral endpoints, rather than assuming global smoothness of (1).

Choose smooth compactly supported extensions ell^sm_k on R agreeing with ell_k on a compact subinterval of (-1,1) containing all the pair trajectory values with a fixed guard gap. This may be done by a fixed smooth cutoff equal to one on that interval and zero near endpoints, using the actual formula on its support. Their derivatives of every fixed order are uniformly bounded, and the extensions and fixed derivatives differ by O(1/k) from the corresponding limiting ell extension. Put L^sm_k=kappa_2 sum_ordered ell^sm_k(D_ij), a bounded self-adjoint operator on the full magnetic tensor. Choose a smooth compactly supported function h_k equal to c_k sqrt(x) on a fixed positive interval around e0, and zero away from a larger positive interval. Its fixed derivatives are also uniformly bounded and differ by O(1/k) from their limits, since lambda_k=o(1/k). Let

    psi_sm,k(t)=exp[-it k h_k(L^sm_k)] psi_prod,k

with the initial ordinary product of the four genuine SU(2) spin coherent vectors peaked at the four f_i(0). These modified functions and this unitary are only an intermediate comparison; their gauge projection and eventual replacement by the actual source will be controlled below.

For clarity the required high-order concentration is proved here. Index the twelve coordinates by alpha. Set Y_alpha=F_alpha-f_alpha(t). Call a uniformly bounded operator family C smooth for these coordinates if every iterated commutator of order r with the F_alpha has norm O(k^(-r)), with constants for each fixed r. Polynomials in F satisfy this by their exact su(2) brackets and Leibniz. Products and adjoints preserve the class. Smooth functions of bounded self-adjoint operators in the class also do: Fourier functional calculus and Duhamel for exp(iu A) express each repeated coordinate commutator as finite sums of time-ordered products of coordinate commutators of A, with powers of |u| bounded by the number of commutators. Integration against the Schwartz Fourier transform controls every order. The same reasoning gives polynomial growth of these commutator seminorms in |u| for exp(iu L^sm_k).

For a fixed polynomial P(F), (k/i)[P,F_alpha] is exactly a finite polynomial, with classical symbol {p,f_alpha}, from the generator Leibniz rule. For a smooth function g(P), Duhamel and moving the bounded leading commutator through its exponentials gives
    (k/i)[g(P),F_alpha]
      = g'(P)(k/i)[P,F_alpha]+k^(-1) R,
where R is smooth in the above sense with each fixed seminorm uniformly bounded. To justify the extra order, [P,C] for any smooth C is k^(-1) times a smooth family by the polynomial Leibniz rule. Therefore moving C=(k/i)[P,F_alpha] through exp(iuP) has that extra order, and Fourier integration controls its seminorms. The argument applies to all ell^sm_k(D_ij). Similarly [L^sm_k,C] gains k^(-1) for smooth C by summing those functional-calculus commutator identities. Applying the same procedure once more to h_k(L^sm_k) gives the leading Heisenberg coordinate derivative G_alpha(F) in the algebra of finite products of polynomials and uniformly smooth spectral functions, plus k^(-1) times a smooth remainder. Its classical symbol is exactly dot f_alpha={f_alpha,h}, with O(1/k) errors in the k-dependent smoothed symbols on the chosen trajectory.

More specifically,
    i k [h_k(L^sm_k),F_alpha] - dot f_alpha(t)
        = sum_beta C_alpha,beta(t) Y_beta + k^(-1) R_alpha(t),     (2)
with all coefficients smooth and uniform in t in the fixed regular interval. To see the right-centered decomposition, for polynomial products telescope against their classical scalar values so that the one centered coordinate is rightmost. For a bounded self-adjoint P and classical value p the identity
    g(P)-g(p)= [(g(P)-g(p))/(P-p)] (P-p)
uses a smooth divided-difference function, defined continuously by g'(p), with uniformly bounded fixed derivatives on the bounded spectral interval. Multiplying and telescoping again produces the indicated centered decomposition. Any classical coefficient discrepancy O(1/k) is included in R_alpha.

At the initial product coherent vector, the norm of a word of m centered coordinates is O_m(k^(-m/2)). In each spin frame rotated to its own north pole, Y_z=-r/k on excitation number r and transverse centered components are J_±/(2k) combinations; a word of length at most m starting at the highest-weight vector stays in r<=m and each centered factor has norm O_m(k^(-1/2)) there. A fixed Cartesian rotation gives the same bound, including words on different tensor factors.

For a word w of length m of centered coordinates consider Y_w psi_sm,k(t) in the interaction picture. Its derivative norm is bounded by the sum of Leibniz terms in which a centered coordinate is replaced by (2). Move each smooth coefficient to the left through its preceding centered coordinates, using [Y_alpha,C]=[F_alpha,C]=k^(-1) times a smooth family. Each such move loses at most one centered factor and gains one factor k^(-1). Therefore with M_m(t) the maximum norm over the finitely many words of length m (M_0=1), its integral inequality on a fixed time interval is

    M_m(t) <= M_m(0)+C_m integral_0^|t|
                     [M_m(u)+sum_(r=1)^m k^(-r) M_(m-r)(u)] du.

For negative times use the same bound with the reversed trajectory. Induction in m and Gronwall give
    sup_|t|<=T0 M_m(t)=O_m(k^(-m/2))                                  (3)
for every fixed m. This proof uses no commutation assumption between the pair operators and no propagation assumption for the true unbounded graph generator. The same bound holds for those words applied to any uniformly smooth coefficient times psi_sm,k(t), by moving that coefficient left, with constants controlled by finitely many seminorms. This also applies to exp(iu L^sm_k) with constants growing only polynomially in |u|.

Any bounded polynomial in F differs from its classical value by the right-centered expression above. Products of m such differences satisfy (3) by the same finite reordering argument. The statement likewise holds for smooth functions of such polynomials, including L^sm_k-e0 (its scalar evaluated value differs from e0 by O(1/k)). This supplies all-order localization of the flux Gram and the signed cubic on the genuine finite magnetic tensor comparison.

## 4. Remove the smooth extensions at the genuine graph-preserving root

Let R_k=L^act_k-L^sm_k. It is a finite sum of actual pair spectral functions that vanish on the fixed regular interval surrounding all relevant classical D_ij(t), and are uniformly bounded outside that interval on the actual finite channel spectra. If B is any uniformly smooth coefficient, the spectral theorem and fixed guard distance d>0 show for every m
    ||R_k B psi_sm,k(t)|| <= C_m sum_pairs
                 ||(D_ij-d_ij(t))^m B psi_sm,k(t)||
              = O_m(k^(-m/2)),                                (4)
where d_ij(t)=f_i(t) dot f_j(t). Constants include the fixed inverse guard-distance power. This remains true for B=exp(iu L^sm_k), with polynomial dependence on |u|.

The actual normalized L^act_k is uniformly bounded. Telescoping the difference of (L^act_k-e0)^m and (L^sm_k-e0)^m gives a sum with R_k acting on fixed powers of the smooth operator L^sm_k-e0 at the right, with uniformly bounded actual powers on the left. By (4) and (3),
    ||(L^act_k-e0)^m psi_sm,k(t)||=O_m(k^(-m/2)).
Hence the true spectral probability is concentrated near positive e0 to arbitrary polynomial order. In particular replacing the literal positive-part square-root h^act_k(x)=c_k sqrt(max(x,0)) by the smooth h_k at L^act_k has error norm O_m(k^(-m/2)) on these states: the two functions agree on the positive interval and are uniformly bounded on the actual bounded spectra.

To compare h_k(L^act_k) with h_k(L^sm_k) use Fourier Duhamel for the difference of their exponentials. R_k occurs to the left of exp(iu L^sm_k) acting on the actual comparison vector, and (4) bounds the integrand by k^(-m/2) times a fixed polynomial in the Fourier times. The Schwartz Fourier transform of h_k, uniformly bounded in its fixed seminorms, gives an error O_m(k^(-m/2)). Thus the true normalized square root differs from the smooth intermediate operator on the evolving comparison vectors by O_m(k^(-m/2)), even though it may be nonsmooth on other parts of the spectrum.

Multiplying by the physical factor k and applying unitary Duhamel gives
    sup_|t|<=T0 || exp[-it k c_k sqrt((L^act_k)_+)] psi_prod,k
                    - psi_sm,k(t)|| = O_m(k^(1-m/2)).
Here the exact original graph-preserving positive-root unitary appears on the first term. Choose m as large as needed; no growing high-spin time interval occurs in this estimate.

## 5. The genuine Gauss-invariant physical initial packet and observable limits

Both the true old-root L and all smooth intermediate functions are invariant under simultaneous SU(2) rotations on the four factors. They commute with the orthogonal Gauss Haar projector Pi. For the chosen noncollinear strictly closed coherent tuple the actual projection success probability satisfies ||Pi psi_prod,k||²>=c k^(-3/2). This is the ordinary genuine projected coherent-state norm estimate: in the Haar overlap integral the linear phase vanishes by closure, the rotational Hessian at identity is positive (the normals do not lie on a single axis), and the only common rotation extrema are the two SU(2) centers. Gaussian stationary phase gives the nonzero k^(-3/2) leading coefficient; away from their neighborhoods the overlap is exponentially small. This is the same actual closure estimate used in the earlier coherent physical graph packets, not an assumption that a gauge-invariant state has a sharp Cartesian magnetic vector.

Normalize psi_G,k=Pi psi_prod,k/||Pi psi_prod,k||, the true group-invariant coherent old-root state in the rigid physical graph norm. The comparison error after projection is at most the preceding norm error times O(k^(3/4)); choosing m>=6 makes it vanish. Pair D_ij and the signed triple Q/k³ are themselves gauge invariant actual polynomials. Their high-order deviation probabilities on psi_sm,k are O_m(k^(-m)) for fixed thresholds by (3). Conditioning with Pi cannot increase their unnormalized joint norm and costs at most O(k^(3/2)) in normalized probability. Thus their spectral deviations on the projected comparison vectors tend to zero uniformly over the fixed clock interval. The same is then true on the exact original graph-preserving positive-root evolved psi_G,k by its norm approximation.

The actual signed AL cubic on the invariant four-ray root reduces to the fixed nonzero tangent constant times Q, by the previously authenticated Gauss reduction. Restoring the corresponding positive quantum-volume unit nu_k, the true AL volume divided by nu_k k^(3/2) is sqrt(|Q/k³|). Since W(t) stays separated from zero on the chosen interval, these bounded spectral convergence statements show
    V/(nu_k k^(3/2)) -> sqrt(|W(t)|) in probability,
    D_ij -> f_i(t) dot f_j(t) in probability,
uniformly over the interval. Incompatible pair readouts need not admit a joint sharp PVM; individual bounded spectral tests converge. In particular this is real limiting normalized interior volume motion at fixed ORIGINAL scalar-field time, for the intrinsic comparison source.

## 6. Put back the ENTIRE graph-changing original scalar source

At each finite k, normalize the actual pre-root by k² in the real all-loop sector:
    A_B,k=B_k/k² = A_L,k + lambda_k E/k²,     A_L,k=L/k².
A_B,k is the chosen actual self-adjoint realization, and A_L,k is the actual graph-preserving direct sum. On the bare root, E/k² has uniformly bounded operator norm into the actual finite one-loop source images: the number of old wedge pairs is fixed, angular momentum factors cost at most k² and the true allowed spin-two Haar coefficient is fixed. The reverse deletion cannot act on the bare root. Genuine graph averaging is a contraction on each finite representative term. No assertion of boundedness on the rest of the graph space is required.

For any fixed smooth compact spectral function g, Duhamel against the actual exp(iu A_L,k) on a bare root vector (it stays entirely within that root) implies
    ||[g(A_B,k)-g(A_L,k)]u|| <= C_g lambda_k ||u||
uniformly for the entire bare root. This follows by integrating the true self-adjoint Duhamel norm bound C lambda_k |u_time| against the fixed Fourier transform of g. There is no uniform operator bound for A_B,k or its whole contact tower.

The prepared projected root state has spectral concentration of A_L,k at positive e0, from the initial version of section 4. Project it to a compact interval I strictly within the positive spectrum near e0 and normalize; call the result u_k. The difference tends to zero and its true intrinsic unitary orbit retains all established metric limits. Choose a smooth bounded cutoff chi, compactly supported in strictly positive normalized frequency, identically one near I. Set C_k=chi(A_B,k) on the old-root A_L,k band I. The preceding Fourier estimate gives ||C_k u-u||<=C lambda_k||u|| on this band, so normalized C_k u_k is an actual strictly positive scalar physical state. Its source spectral band has positive scalar momentum of order k. The actual original scalar generator in frequency units is K_B,k=k c_k sqrt((A_B,k)_+).

Crucially one need not estimate a rapidly oscillatory Fourier cutoff with frequency k. Let K_L,k=k c_k sqrt(A_L,k) on the chosen root band I. The fixed smooth functions chi(x) and c_k sqrt(x) chi(x), supported strictly away from zero, give
    || K_B,k C_k u - C_k K_L,k u || <= C k lambda_k ||u||.      (5)
Indeed the first term divided by k is the smooth spectral function c_k sqrt(x)chi(x) of actual A_B,k; compare it by the preceding estimate to the same function of A_L,k, equal there to c_k sqrt(A_L,k). The second term divided by k is C_k times this bounded root function; its difference from the same root vector is again O(lambda_k). The compact positive cutoff places C_k u in the genuine K_B,k domain. The root trajectory exp(-it K_L,k)u_k stays in I and is differentiable; (5) is its actual full-source residual. True self-adjoint Duhamel now yields
    || exp(-it K_B,k) C_k u_k - C_k exp(-it K_L,k)u_k ||
        <= C |t| k lambda_k.
Normalizing the initial vector costs O(lambda_k). Thus, with lambda_k k->0, the exact FULL original positive scalar unitary on its strictly positive physical preparation approaches the genuine intrinsic root trajectory in norm, uniformly over the chosen finite actual scalar time interval. No source term is removed. The beta dependence is the original explicit lambda factor; the comparison does not tune the regulator coefficients per shape or invert volume by fiat.

This proves the volume and flux limits of section 5 for the actual matter-coupled, graph-changing scalar source on its true inherited positive physical sector. The limit retains all original QSD/Master point conditions of this selected sector, and strictly positive scalar charge at finite k before taking any limit.

## 7. Genuine matter readout following the changing interior geometry

The actual positive scalar momentum is P_phi,k= hbar K_B,k. The compact positive spectral preparation above and the initial concentration of A_L,k imply
    P_phi,k/k -> sqrt(2 s_0 e0) =: p0 >0
in spectral probability and squared norm on the prepared state, uniformly throughout its true evolution, since the charge is exactly conserved. For example smooth spectral tests of actual A_B,k on the cutoff root vectors have the same limits as A_L,k by the same bounded Fourier comparison, and the fixed compact cutoff controls second moments. Meanwhile the true normalized AL volume follows v(t)=sqrt(|W(t)|), strictly nonconstant within the actual finite clock interval and separated from zero.

An honest regular ordered scalar kinetic density readout is available without assuming that charge and volume commute. Choose bounded smooth F on the normalized volume spectrum, equal to 1/x throughout a fixed neighborhood of all tracked positive v(t). On these compact-energy states the positive quadratic expression
    (1/2) || F(V/(nu_k k^(3/2))) (P_phi,k/k) psi_k(t) ||²
has limit p0²/[2 v(t)²], by the established charge norm and true volume bounded-function concentration. This is the dimensionless form of the ordered density with physical scale nu_k² k restored; it does not assert that the unregularized inverse-volume quadratic expectation over all possible rare tails is finite, or that this is the unique local quantum density ordering. The matter charge is genuinely the original clock momentum and its conserved value couples to the actual changing interior volume. The physical density variation is not introduced through a different matter Hamiltonian.

The theorem is local and its initial normalized shape, limiting Hamilton flow, value of normalized volume and scalar momentum are explicit. It uses the original fixed alpha=3 and genuine large-integer-spin/large-beta regime lambda_k k->0; beta is fixed during each actual trajectory but grows across the comparison sequence. Since the physical volume quantum unit nu_k may itself depend on beta_k, this is explicitly a normalized semiclassical statement, not fixed Planck-unit small-cell refinement. Fixed finite beta as k->infinity leaves an uncontrolled E effect at this original clock scale. Also, the fixed-color local product source does not supply the spatially propagating GR continuum dynamics discussed separately. None of those more ambitious statements is inferred.

**Verification.** ALMScalarFiniteClockSemiclassicalRoot.lean checks the genuine closed equal-unit flux configuration and three target shape values, positive cubic expression, Gram identity, true spin Poisson bracket polynomials, strict concavity bound and cyclic nonzero sign, and ordered charge/volume scalar comparison algebra. The smooth magnetic commutator calculus, all-order moment Gronwall, gauge projection, removal of smooth cutoffs, genuine full-source Duhamel residual and scalar charge/volume limits are detailed analytic arguments here. No full project build or uncontrolled higher proper-time jets are used.
