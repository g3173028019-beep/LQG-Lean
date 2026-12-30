[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A globally regular two-ended adaptive dressed metric and its actual tensor ultraviolet scattering

CP13 analytic result, complementary to the fixed-volume-cutoff obstructions. This constructs a specific smooth clock-dependent extension of the proposed generalized dressed-metric family, uses the original exact quantum sLQC physical wavefunctions, and proves genuine global properties of *that metric*. It is an explicit candidate repair, not a statement that an inequivalent regulator has been derived from the full LQG Hamiltonian or that the source's fixed-cutoff prescription is already the same. For original source and coefficient issue see arXiv:1912.02556 Eq.19,21,23 and the preceding packets.

## Actual all-time bounded metric reconstruction

In the original epsilon=0 parity-folded positive-frequency sLQC Hilbert space, a_N=a_* N^(1/3), N>=1. The physical clock s=sqrt(12pi G) Delta phi multiplies the spectral f(k) by exp(i s k). Take any normalized physical f real in this spectral representation, with all k^m f in the physical Hilbert space. This ensures the time differentiability used below; the actual smallest-volume vector f=1 is an explicit example since the physical weight 8k³/sinh(pi k) decays exponentially at infinity. Smooth rapidly decreasing resolved profiles are another class. The scalar H_o^-1 expectation is assumed finite and positive, which is also true for the first site and the smooth profiles discussed earlier.

Define a global, positive, even clock-regulator function
```
A(s)=A_0 (2 cosh s)^(1/3),  A_0>0,
F_s(a)=[1+(a/A(s))²]^-2.
```
Use the actual Bohr-lattice geometry probabilities in the bounded expectation definitions
```
d(s)=< F_s(a) >_s,
j(s)=< F_s(a) a⁴ >/A(s)⁴,
a_ad(s)= A(s) [j(s)/d(s)]^(1/4).
```
Both d and j are strictly positive at every finite s because the state is nonzero, each N has a_N>0, and the weighting functions of N are strictly positive. Both are smooth: their position multipliers and all scalar-clock derivatives are bounded operators locally and uniformly in N, since the multipliers are smooth rational functions of (a_N/A(s))² and derivatives of log A(s) are bounded. The evolving state is in Dom(k^m) for each needed derivative. No unbounded positive volume moment is hidden in these definitions. Since the real spectral eigenmode coefficients give psi_N(-s)=conjugate(psi_N(s)), the two positive expectations and a_ad are even.

For s→±infty, A(s)~A_0 exp(|s|/3). Thus the genuine past/future moving log-volume weak distributions proved in SolvableClockWDWSharpDetector and WDWRadiationTightness give positive limits d_±,j_± for the two bounded functions of log(4N)-|s|. For a real state, the two limits agree by time reflection. The cross distribution derivative argument in slqc-dressed-adaptive-curvature.md gives d^(m),j^(m)→0 at both ends, for all fixed positive m. For this smooth even variation A(s), the multipliers differ from the pure exponential-regulator functions by a scalar displacement log[(2cosh s)^1/3 exp(-|s|/3)] with all derivatives vanishing exponentially at either end; the bounded multiplier derivatives and the same crossed clock expectation estimates therefore preserve those limits. If f is not resolved but has all required polynomial physical k moments, extend the cross weak limits from resolved profiles by Hilbert-norm density, as in the already proved all_states_tight and ordinary detector limits: approximate each spectral vector and its finite insertions independently in physical norm, use the bounded detector norm and the isometry of their outgoing physical wave envelopes. This covers the f=1 first-site example without imposing a false unweighted spectral moment on it.

Consequently d,j are bounded away from zero globally, all their derivatives are bounded, and a_ad(s)∼a_c e^(|s|/3) with a_c>0 and the curvature derivative limits established previously. For either the literal generalized lapse N_s=C d a_ad³ or the alternate coefficient-normalized lapse N_s=C' a_ad³, take the proper time tau(s)=int_0^s N_s(r)dr. The lapse is smooth, strictly positive and even, tau is odd and ranges over all real numbers because N_s∼N_c e^|s| at the ends. Thus a_ad(tau) is a smooth even positive function, tends to infinity as |tau|→infty with asymptotic scale |tau|^(1/3), and has a strictly positive global minimum. All flat-FLRW curvature components stay bounded on compact proper-time intervals and decay at either end by the earlier exact curvature analysis. This is a genuinely nonsingular two-ended reconstructed metric, not merely a finite value of a at the point of scalar-time bounce.

## An explicit strict bounce for the lowest-volume physical state

For the exact first-site volume state at s=0, a_ad(0)=a_1 independently of the regulator size, since the numerator and denominator have exactly the same volume support. For any state at any s the ratio <F_s a⁴>/<F_s> is a positive weighted mean of a_N⁴, hence at least a_1⁴. For s≠0 the evolved first-site state cannot equal that basis vector times any global phase: its actual spectral representative is exp(i s k) times a constant on the continuous positive energy band, which is not constant almost everywhere at any nonzero s. All cutoff weights F_s(a_N) are positive, so the strict inequality a_ad(s)>a_1 holds for every s≠0.

There is also a nondegenerate second-derivative bounce. Write K for multiplication by k in the physical spectral transform, let |1> be the first actual volume basis vector, and write C_N=<N,K 1>. Since the state is in Dom K², its exact clock derivative at zero gives psi_N(s)=delta_N1+i s C_N+O(s²) in Hilbert norm. Form the difference of the numerator and a_1⁴ times denominator:
```
sum_N F_s(a_N)(a_N⁴-a_1⁴)|psi_N(s)|².
```
The bounded coefficient is zero at N=1 and strictly positive otherwise. Because F_s a⁴ is bounded locally uniformly and smooth in s, its second-order expansion on the actual clock vectors yields
```
d_s² [a_ad(s)^4]|_(s=0)
 = 2/F_0(a_1) sum_{N>1} F_0(a_N)(a_N⁴-a_1⁴)|C_N|² >0.
```
At least one C_N≠0 for N>1, since the first-site state is not an eigenvector of the scalar-clock generator with continuous spectral support. This is a positive finite coefficient. The varying A(s) terms for the first site cancel exactly in the ratio; the other terms enter only at higher order because their initial amplitudes are zero. Thus a_ad'(0)=0 and a_ad''(0)>0, including after smooth conversion to proper time. This microscopic example is not asserted to model a semiclassical cosmological vacuum; it demonstrates that the bounded reconstruction yields a mathematically real strict bounce for a simple exact physical state. For any normalized real state satisfying the above differentiability/norm assumptions the two-ended smooth positive metric has at least a global minimum, though not necessarily uniquely at s=0.

## Geodesic completeness of the resulting actual dressed metric

The reconstructed spatially flat line element in proper time is -d tau²+a_ad(tau)² dx² with tau covering all real values and a_ad>=a_min>0. Its coefficients are smooth and invariant under spatial translations. Let p_i=a_ad² dx^i/dlambda be the conserved spatial momenta of a geodesic with affine parameter lambda, and p²=sum p_i². The normalizing constant epsilon is -1,0,+1 for timelike, null, spacelike respectively, giving
```
(d tau/d lambda)²=p²/a_ad²-epsilon.
```
For future/past unit timelike geodesics, d tau/dlambda is bounded above by sqrt(1+p²/a_min²), so infinite positive/negative tau requires infinite affine proper length, and there is no finite-tau velocity blowup. For nonzero null geodesics, p>0 and |d lambda/d tau|=a_ad/|p|; its integral diverges in both directions (even the constant lower bound suffices). Spatial momenta and velocities stay bounded on compact tau intervals. Spacelike geodesics require a_ad≤|p| and are thus confined in a compact tau range (since a_ad→infty at both ends); their time and space velocities remain bounded. The geodesic ODE has smooth bounded coefficients on the relevant tau intervals, independent of x, and a finite affine span keeps x bounded by these velocity bounds. Hence no geodesic can cease at finite affine parameter. This proves full affine completeness (in particular causal completeness) for the candidate metric, without inferring it merely from finite scalar curvature invariants.

## Actual tensor wave equation and ultraviolet scattering

Use conformal time eta=tau-integral d tau/a_ad, ranging over both full real ends since a_ad~const |tau|^(1/3). A massless tensor polarization on this smooth reconstructed metric has canonical equation
```
mu''+(k_mode²-V(eta)) mu=0, V=a_ad''/a_ad,
```
with primes in eta. The full derivative estimates from the actual bounded cutoff expectations ensure V is smooth and
```
partial_eta^m V = O((1+|eta|)^(-2-m))
```
for each finite fixed m. To see it, all derivatives of d,j are bounded and these functions are bounded away from zero, so all scalar-clock relative derivatives of a_ad and N_s are bounded. Their asymptotic exponentials give a_ad/N_s=O(e^(-2|s|/3)) with all relative scalar-clock derivatives bounded. Thus applying partial_eta=(a_ad/N_s) partial_s to the scale's smooth relative derivatives produces one such decaying factor per differentiation. In particular V has two such factors and each successive eta derivative adds one. Since |eta|~const e^(2|s|/3), the stated estimates follow. The earlier adaptive curvature proof gives the sharper leading eta² V→-1/4 at both ends. All this is derived from the actual clock-state expectations and their cross limits.

In particular V,V',V'' are integrable over the full conformal line. Hence for each k=k_mode>0, the exact Jost Volterra equation on this real smooth potential defines in/out plane-wave states and the usual conserved Wronskian with |alpha(k)|²-|beta(k)|²=1. We provide an explicit ultraviolet estimate strong enough for finite high-frequency particle number and energy.

Write the left Jost state as e^(-ik eta)m(eta) with m→1 on the left. Its Volterra equation uses the kernel of modulus at most 1/k proportional to [1-e^(2ik(eta-y))]/(2ik); standard Volterra iteration bounds ||m||_infty≤exp(||V||_1/k) uniformly for k large. Differentiating gives, up to an immaterial sign convention,
```
m'(eta)= ± int_{-infty}^eta exp(2ik(eta-y)) V(y)m(y) dy.
```
This first bounds ||m'||_infty uniformly. One integration by parts in y using V',m' then improves it to O(k^-1) (boundary V(eta)m(eta) plus derivative integral, all uniformly bounded). From the exact differential equation m''-2ik m'=V m, m'' is uniformly O(1). Therefore (V m)''=V''m+2V'm'+V m'' is integrable with uniform L¹ bound, and the first derivatives vanish at the ends because V,V' decay and m,m' are bounded. The reflection coefficient is proportional to
```
beta(k)=(1/(2ik)) int_R exp(-2ik y) V(y)m(y) dy
```
up to phase/sign convention. Twice integration by parts in y consequently gives beta(k)=O(k^-3). In three spatial dimensions the ultraviolet parts of both integral k² |beta|² dk and integral k³ |beta|² dk converge. The former is the high-frequency Fock particle count, the latter high-frequency produced energy measure; no infrared Fock conclusion follows from this estimate. A separate small-k analysis of the critical inverse-square tails is needed to claim finite total production or a precise low-frequency spectrum.

These are real all-time test-mode scattering equations on one globally regular metric reconstructed from actual quantum bounded expectations. They are not a proof of full tensor/geometry coupled constraint evolution or of standard GR Friedmann dynamics at the finite bounce. The positive result is the existence, for this explicitly declared new clock-dependent regulator candidate, of a complete smooth dressed spacetime and its well-defined high-frequency tensor scattering, while the preceding fixed-cutoff failures remain true for that different prescription.
