[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Positive produced stress on the actual adaptive dressed metric and the long-time test-field limitation

CP13 analytical result following the explicit new adaptive-cutoff global metric and its complete in/out tensor scattering. Earlier project lqc-massless-produced-radiation.md analyzed the ordinary effective kinetic LQC bounce; here the same physical question is answered for the different, actual bounded-expectation reconstructed sLQC adaptive metric. It is not an assumed effective Friedmann substitution or a full coupled matter-gravity solution.

Let a(eta) be the positive smooth adaptive dressed FLRW scale reconstructed from the exact sLQC state; earlier notes proved a~C_± sqrt(|eta|), V=a''/a, all V derivatives O(|eta|^-2-m), UV Jost and IR log mixing beta/log(1/k)→-i(C_+/C_-+C_-/C_+)/pi≠0. A minimally coupled massless scalar spectator (not an ambiguous gravitational-wave stress tensor) has canonical modes solving mu''+(k²−V)mu=0 with the same in/out mixing. We prove that its actual stress difference between the in and out vacua has positive late-time radiation coefficient,
```
lim_{eta→+infty} a^4 (rho_in-rho_out)
 = (1/(2pi²)) int_0^infty k³ |beta(k)|² dk >0 .
```
This is a difference of states on the same smooth background, so a common renormalization subtraction cancels; we need not assign an absolute local vacuum energy from particle number alone.

## UV: all-order decay for the actual scattering problem

For the left or right Jost mode write mu=e^(±ik eta)m/sqrt(2k). Its finite-frequency Volterra equation has kernel bounded in modulus by 1/k. Thus m is uniformly bounded for k>=1 by exp(||V||_1/k). Its derivative is, up to sign conventions, the Volterra integral
```
m'(eta)= ± int_from_end^eta exp(±2ik(eta-y)) V(y)m(y) dy .
```
The derivative expression may be integrated by parts when V' is integrable; all V derivatives are integrable in this metric. More generally successive derivatives can be expressed with the same oscillatory integral and (V m)^(r-1), by transferring the derivative to the y integrand and canceling the moving-endpoint term. This is justified inductively since the integrand and its previous derivatives tend to zero at the relevant infinity (all V derivatives decay).

For fixed r, if all m derivatives up to r-1 are bounded independently of large k, then the r-th derivative integral with (V m)^(r-1) immediately gives a uniform bound, because V through V^(r-1) are L¹. Integrate by parts in that r-th derivative integral once more: its boundary (V m)^(r-1) and integral of (V m)^r are uniformly bounded using the just-established r-th derivative bound. It follows that every fixed derivative m^(r) for r>=1 is also O(k^-1), though boundedness alone suffices. Induction begins with m's Volterra bound. Therefore (V m)^(r) has uniform L¹ bounds for every finite r. The mixing integral beta=(constant/(2ik)) int e^(±2ik eta) V m d eta can be integrated by parts arbitrarily many times, with zero endpoint terms. Consequently beta(k)=O(k^-M) for each chosen finite M. This improves the prior direct O(k^-3) estimate and controls the anomalous stress cross terms, which contain one beta rather than its square. For fixed positive finite k the Volterra solutions and scattering coefficients are continuous on compact k intervals.

## Actual energy expression and uniform infrared bound

For this minimally coupled massless spectator, with canonically normalized mu, define the out-mode energy integrand
```
E_k(eta)=|mu_out' - Hconf mu_out|² + k² |mu_out|²,
Hconf=a'/a.
```
Its exact energy density in the usual mode representation has prefactor 1/(4pi² a^4) times int k² E_k dk before the common state-independent ultraviolet subtraction. The state difference is well defined by the following convergence estimates. We are not treating gravitational perturbation stress as a local scalar stress tensor; the spectator satisfies the same mode equation but has the standard local matter stress.

At all late eta>=eta_0 chosen on the asymptotic positive tail, E_k is uniformly dominated in the two regimes:
* If k eta>=1, the right outgoing Jost Volterra equation and the bound int_eta^infty |V|/k<=C/(k eta)≤C give |mu_out|≤C/sqrt(k), |mu_out'|≤C sqrt(k). Also |Hconf|≤C/eta≤C k, hence E_k≤C k.
* If k eta<=1 and eta>=eta_0, use the preceding exact inward transfer from x=1/k toward eta in variables T=mu/a and P=a² T'. On the positive tail, a²~C eta, and in r=log(1/(k eta)) the same Gronwall gives |P|≤C and |T|≤C(1+r) with constants independent of k and eta. Initial matching at 1/k is uniformly bounded by the right-tail Jost estimate and the a,a' asymptotics. Now D mu=mu'-Hconf mu=a T'=P/a, so
```
E_k <= C/eta + C k² eta (1+log(1/(k eta)))²
    <= C(1/eta+k) <= C(1+k)
```
using that z(1+log(1/z))² is bounded on 0<z≤1. This is an infrared bound uniform on the whole relevant future half-line, not an illicit fixed-mode interchange.

The finite-k continuity and previous beta=O(1+|log k|) at zero give |alpha beta|+|beta|²=O((1+|log k|)²) there by |alpha|²=1+|beta|². Combined with E_k≤C(1+k), this is integrable after the k² measure near zero. At high k use E_k≤Ck and all-order beta decay to control both cross and occupation terms with the k³ measure. All bounds are uniform in late eta.

## Late-time state-dependent stress

For the actual mode relation mu_in=alpha mu_out+beta conjugate(mu_out), the energy integrand difference is exactly
```
E_in-E_out=2|beta|² E_out
 + 2 Re[alpha conjugate(beta) ((mu_out'-Hconf mu_out)²+k² mu_out²)].
```
This follows by expanding squares and the conserved normalization |alpha|²-|beta|²=1. Pointwise at each fixed k>0, mu_out and derivative approach their normalized positive-frequency plane waves at eta→infty, Hconf→0, hence E_out→k. The anomalous term in square brackets tends to zero: the two leading plane-wave contributions have coefficients (-ik)² and +k², which cancel. The uniform ultraviolet/infrared estimates above, and |bracket|≤E_out by the triangle inequality, justify dominated convergence of the difference. Thus
```
a^4 Δrho(eta)
 -> (1/(4pi²)) int k² (2k |beta|²) dk
 = E_prod>0.
```
Strict positivity follows directly from the nonzero leading log infrared coefficient, ensuring |beta| is bounded away from zero on a sufficiently small nonzero k interval. This result is compatible with any common local covariant vacuum subtraction, since it concerns the finite state-dependent difference; it does not determine the absolute out-vacuum polarization contribution.

The adaptive reconstructed metric has H_proper tau→1/3 and a(tau)~const tau^(1/3), proved from actual bounded expectation derivatives. Its reference stiff GR density 3H²/(8pi G) is therefore asymptotically proportional to a^-6 (and the leading homogeneous massless scalar momentum density on this asymptotic metric has that behavior). The ratio of the produced state-dependent excess radiation to that stiff reference grows proportional to a² and diverges. In other words, even with mathematically well-defined modes, finite total production and a globally regular adaptive metric, the long-time in-vacuum spectator excess cannot remain a negligible fraction of a pure stiff background forever.

This is a test-field consistency criterion, not a derivation of the actual nonlinear backreacted late cosmology. It does not claim a physical violation of the small-backreaction assumption at the bounce, any particular absolute renormalized out-vacuum stress, or the coupled LQC/perturbation equation after the radiation becomes significant. It establishes a positive, scheme-independent state-difference coefficient and its asymptotic competition with the reference stiff background, in the stated new regulator test problem.
