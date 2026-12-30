[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual massive Ω-LQC elliptic boundary propagation with a cubic signature crossing: tensor and scalar trace powers and Gaussian squeeze mismatch

Use the original regular scalar/tensor physical charts and actual simple/cubic turning analysis of deformed-massive-scalar-global-constraints.md and deformed-massive-cubic-turning-prefactor.md. The prior massless/simple tensor packet proved a positive Euclidean boundary action and Gaussian kernel, distinct from the Cauchy transfer. Here give the corresponding **massive degenerate physical** high-frequency boundary problem, for both genuine scalar and tensor modes, including exact change of trace order, exponential cross-boundary suppression, and the normalized Euclidean Gaussian Fock mismatch. This is an explicitly chosen real Gaussian boundary interpretation of the original effective equation, not asserted the physical law demanded by LQG.

## 1. Positive elliptic boundary problem including the smooth scalar lower-order mass

Let I=[η_-,η_+] be the true Euclidean interval of the massive source, f=−Ω>0 inside, with odd endpoint orders m_±∈{1,3}, leading positive inward coefficients s_±. Tensor canonical physical h,q=−p satisfies
h'=f q/a², q'=a² k² h.
Its actual positive Dirichlet form is 1/2∫[a²/f h'^2+a² k²h²]dη, with its finite-action trace endpoints. As in the previous exact tensor boundary proof, the regular first-order solution has h'∼f q and q finite, so admits arbitrary prescribed endpoint h values and finite action; positive form gives unique minimizer. The regular fundamental matrix entries A,B,C,D of the cooperative (h,q) flow are positive in their required positions, B>0, determinant one. The symmetric boundary Hessian in endpoint fields is
```
Q_h=[[A/B, -1/B],[-1/B,D/B]],
```
exactly the Dirichlet outward q data, positive by the energy identity.

For the actual massive scalar use the true global high-k physical canonical y=√M_k δ and its conjugate y', with smooth g_k in y''=[k² f+g_k]y (choose the sign convention of the preceding normal-form packet); g_k and derivatives are uniformly bounded. Its real quadratic Dirichlet form is 1/2∫[y'^2+(k² f+g_k)y²]dη. Although g_k is not required nonnegative, this form is strictly positive for all sufficiently high k, even without enforcing endpoint zero. Indeed let m_max=max(m_-,m_+), δ=k^-2/(m_max+2). Outside δ neighborhoods of endpoints, k² f≥c δ^-2 because f has lower linear or cubic bound. For a function y on either endpoint strip, the elementary 1d inequality
```
∫_0^δ |y|² ≤ C∫_δ^(2δ)|y|² + C δ²∫_0^(2δ)|y'|²
```
follows by the fundamental theorem of calculus averaged over a point in the next strip. Use the interior mass control on that next strip and the derivative form to get
∫(|y'|²+k² f y²)≥c δ^-2∫|y|².
Thus subtracting bounded negative g_k does not break positivity at high k. The original scalar high-k Dirichlet minimizer and boundary Hessian in y,y' are actual positive unique and given by the same transfer A/B,D/B,−1/B formula. Finitely many low k may require a separate check of positivity; we do not silently treat negative scalar modes by this positive Gaussian prescription.

In both problems the original Lorentzian symplectic variables remain fixed. Boundary value solving is not Cauchy evolution; both endpoint field values are inputs rather than arbitrary data at a single boundary.

## 2. General odd-turning model constants fix the exact trace powers

For each endpoint let ν=1/(m+2), a_m=(m+2)/2 and use the signed Liouville/Bessel normalization of the preceding cubic packet. Define
```
c_m=(m+2)^(2ν) Γ(1+ν)/Γ(1−ν)>0,
γ_m=√[(m+2)/(4π)] Γ(1−ν)/(m+2)^ν,
γ_m'=γ_m c_m.
```
In the local forbidden scaled model the real constant/linear solutions are E=√ξ I_-ν(ξ^a_m/a_m), O=√ξ I_ν(...). Their initial constant and slope are E0=(m+2)^ν/Γ(1−ν), O'_0=(m+2)^-ν/Γ(1+ν), and both have growing WKB amplitude √[(m+2)/(4π)]. Ratios of growing amplitude to E0 and O'_0 give γ_m,γ'_m exactly. Equivalently the inward decaying K_ν solution satisfies −D(0)/D'(0)=c_m by the exact small-argument K expansion. The previous matched Liouville-transfer proof shows these real boundary data propagate to true fixed Euclidean interior with the stated growing coefficients; bounded g_k has vanishing leading effect. The Wronskian calculation below uses the opposing inward growing derivatives from each actual endpoint, not an ill-conditioned cancellation.

For the tensor dual u=q/(a k), with h=(u'+H u)/(a k), endpoint h=0,q=1 prescribes u=1/(a_± k) and a bounded derivative/value ratio. Under scaling ξ=k^(2ν) s^ν x, the derivative component in normalized ξ tends to zero, so the growing coefficient at that endpoint in physical WKB q-dual norm is
```
G_(q,±) = γ_(m_±) a_±^-1 k^(ν_±−1) s_±^(ν_±/2) (1+o(1)).
```
Replacing with h=1,q=0 gives u=0 and inward derivative ±a_± k (sign by orientation). Its growing modulus is instead γ'_(m_±) a_± k^(1−ν_±) s_±^(−ν_±/2). Exact Wronskian of the left and right h=0,q=1 auxiliary solutions equals B, as in the prior simple tensor proof. At the midpoint it is the sum of the two opposite-sign growing derivative products. Thus
```
B_h ~ 2 γ_- γ_+ (a_- a_+)^-1 k^(ν_-+ν_+−2)
            (s_-^(ν_-/2) s_+^(ν_+/2)) e^(kS),
α_(h,±) ~ c_(m_±) a_±² s_±^(−ν_±) k^(2−2ν_±),
β_h=1/B_h,  S=∫_I √f.
```
The diagonal α entries are the ratios of the h=1,q=0 vs h=0,q=1 growing amplitudes at each endpoint with outward sign. This extends the true tensor trace order 4/3 at simple root to **8/5 at an actual cubic root**. Corresponding physical Fourier boundary trace norms are H^(1−ν_±) at the two ends (2/3 or 4/5), and the cross part exponentially smoothing.

For scalar canonical y Dirichlet data the endpoint y=0,y'=1 directly probes the linear model. Its growing coefficient is γ'_(m) k^-ν s^(-ν/2), and the constant model y=1,y'=0 has γ_m k^ν s^(ν/2). The same exact Wronskian and ratios give
```
B_y ~ 2 γ'_- γ'_+ k^(-ν_-−ν_+) s_-^(-ν_-/2)s_+^(-ν_+/2)e^(kS),
α_(y,±) ~ (1/c_m) s_±^ν k^(2ν_±),  β_y=1/B_y.
```
The scalar trace norm on each endpoint is H^ν (1/3 or 1/5) in true regular scalar y. This difference from tensor h is a physical canonical-coordinate distinction: tensor original h is recovered via a derivative of its regular dual, while scalar y is itself the smooth canonical Dirichlet coordinate. The original scalar v at regular Lorentzian endpoints is asymptotically equivalent to y as established previously; the physical y chart at Ω=0 avoids the disappearing u or H conditions.

## 3. True universal cross-boundary singular value and Gaussian contraction

For either field denote the two positive diagonal boundary Hessian entries by α_-,α_+, the positive cross coupling magnitude by β=-offdiag. From the exact constants above and Euler reflection,
```
γ_m² c_m = [(m+2)/(4π)] Γ(1−ν)Γ(1+ν)
          = 1/(4 sin(πν)).
```
It follows for both fields, regardless of differing root orders, that
```
β/√(α_- α_+) ~ 2 √[sin(πν_-) sin(πν_+)] e^(-kS).
```
This cross suppression is independent of the trace powers and agrees with the previous exact simple/symmetric tensor result when ν_±=1/3.

Choose the real positive finite-cutoff boundary Gaussian kernel exp[−(α_- x²+α_+ y²)/2+βxy], normalized so its largest singular value is one. With q=√(1−β²/(α_-α_+)), let g_-=q α_-, g_+=q α_+, and
```
r=β/[√(α_-α_+)(1+q)] ∈ (0,1).
```
Rescale x,y to their respective oscillator widths g_-,g_+; the kernel is the standard symmetric Mehler kernel between two unit oscillator references under independent unitary dilations. Its singular values are exactly r^n and its normalized leading singular pair is the real Gaussian of widths g_-,g_+. Thus
```
r_k ~ √[sin(πν_-) sin(πν_+)] e^(-kS).
```
For cubic/simple there is a definite change of constant but the same exponential smoothing. On the true torus high-mode product, Σ r_k<∞ so the tensor product contraction is trace class after identifying its natural differing input/output Gaussian-reference Fock spaces via their modal occupation bases. This is not claimed as a unitary Lorentzian Fock evolution. For any incoming Gaussian of width Γ_in with positive real part, the output width is exactly Γ_out=α_+−β²/(α_-+Γ_in), so Γ_out/α_+→1 independently of incoming Gaussian widths. The cross-boundary smoothing and Gaussian loss of high-frequency input covariance are genuine features of this specified boundary problem.

## 4. Actual conventional Lorentzian endpoint state and cubic enhanced residual population

The outgoing positive physical Lorentzian canonical mode on a fixed regular right Lorentzian slice, propagated backwards to the real turning surface, has the allowed connection coefficients of the prior cubic packet: ratio O/E coefficient B/A=e^(+iπν) for the right inward coordinate. Near the boundary this gives the inward dual/model derivative-to-value ratio k^(2ν) s^ν c_m^-1 e^(iπν). In the original scalar y (physical derivative opposite inward) the canonical p/y ratio is thus −α_(y,+) e^(iπν)+o(α). The corresponding conventional adiabatic vacuum Gaussian width satisfies
```
Γ_ad/α_(y,+) → sin(πν)+i cos(πν),
```
since Γ=−i conjugate(p/y). For tensor h recovered from q dual, the right p_h/h ratio instead has α_(h,+)e^(-iπν) (q=−p_h, h=(u'+H u)/(ak)), giving width Γ_ad/α_(h,+)→sin(πν)−i cos(πν). These are the true endpoint covariance mismatches, not phase differences of equivalent states. Both yield the same physical particle overlap relative to the real Euclidean Gaussian output, by the normalized one-mode width formula
```
N_rel=|Γ_1−Γ_2|²/(4 Re Γ_1 Re Γ_2)
  → 1/[2 sin(πν_+)]−1/2.
```
For a simple output ν=1/3 this recovers 1/√3−1/2. At a true cubic output ν=1/5 it is 1/[2 sin(π/5)]−1/2≈0.35065, a strictly larger residual occupation. It survives any common subsequent actual Lorentzian symplectic transfer since the normalized symplectic overlap is invariant. On the original torus the continuum normalized Euclidean output is therefore not in the conventional output adiabatic Fock representation as a Hilbert–Schmidt vacuum change, regardless of which admitted turning order occurs, despite the trace-class contraction on its own reference Fock spaces. The cubic root does not restore standard physical unitary evolution; it changes the precise trace and mismatch exponents/constants.

## Scope

For the actual massive source with genuine simple/cubic signature changes, the high-frequency tensor and scalar elliptic Dirichlet problems, trace spaces, cross-coupling and selected real Gaussian kernel are now quantified. At low finite scalar modes a positivity decision is still needed, and no dominant source rule for the elliptic quantum state is inferred. Complex boundary modifications or a distinct positive frequency matching prescription might produce a different operator but must be justified separately. This result complements the actual no-division Cauchy phase space and Bessel squeezing prefactor without assuming that either elliptic prescription is required by the microscopic theory.

Lean boundary: DeformedMassiveCubicEllipticKernel.lean checks finite Gaussian update, source connection coefficient cancellation, covariance mismatch and Mehler algebra. Actual endpoint transfer, positivity estimate, spectral trace powers, Gaussian Hilbert/Fock conclusions are analytic proofs.
