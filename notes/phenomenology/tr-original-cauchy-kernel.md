[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# An all-clock original-volume propagator and an exact obstruction to reconstructing the physical evolution by local moments

For the original positive 4n mLQC-I Hamiltonian [Assanioussi et al., arXiv:1906.05315v1, §§III–IV](https://arxiv.org/html/1906.05315v1#S3), the physical time evolution is the positive-frequency propagator, whereas the unconstrained gravitational operator H=Θ/(12πG) also has negative spectrum. The distinction here is measurable with the very first volume ket. We compute the *entire real part of every original geometric clock kernel*, including all separated extensions and all scalar times; we do not replace negative eigenvalues by extra physical histories.

## Closed true positive propagator

Begin in the rigorously normalized radial realization with real test vectors `g_p(s)=s exp(−p s)` for p>0. Let x=arsinh(p), y=arsinh(t), S=x+y>0, D=x−y, and let a∈(0,2] represent 1+2β/π modulo 2, so the true negative orders are ν_j=a+2j. Define
```
 L(v)=sech²(v/2)/4,
 F_a(v)=exp(−a v)[a+(2−a)exp(−2v)]/[1−exp(−2v)]², v≠0,
 I_a(v)=1/[4sinh²(v/2)]−2F_a(v),
 I_a(0)=a²/2−a+1/4.
```
F_a is the actual positive-sum `Σν_j exp(−vν_j)` only for v>0; its continued value for v<0 is not a summation of divergent modes. For real scalar clock u the unnormalized, physical, postselected cosine matrix element is
```
 ⟨g_p, Π cos(u√H₊) Π g_t⟩
 = [L(D+u)+L(D−u)+I_a(S+u)+I_a(S−u)]/[2cosh x cosh y].   (1)
```
`Π` applies to the external states, `H₊` acts on its positive range. To condition on successful preparation, divide by the appropriate projected norms; use u=0 for their squared values. Every pair of original volume labels follows by finite Laguerre differentiation: `Ue_n=−(2/γ√n) L¹_(n−1)(−(2/γ)∂p) g_p|_(p=1/γ)` with `2/(γ√n)` understood. No volume continuum limit is needed. The imaginary (sine) part of the positive *unitary* propagator is the Hilbert transform in u of (1) (real probes, convention `exp(+iku)`); equivalently the full amplitude is the positive analytic signal of the displayed real function. This does not make a lone real amplitude into a survival probability.

To prove (1), multiply the direct/reflected integrands in [the mixed resolution](tr-mixed-plancherel.md) by cos(ku). Product to sum yields the two time shifts. The direct cosine transform is L, and the reflected transform at v>0 is the already derived contour image I_a. At all real v the reflected integral converges absolutely and is real analytic, more precisely holomorphic after symmetrizing the exponential on the strip |Im v|<π because of k/sinh πk and the bounded real-axis reflection factor. The analytic continuation of I_a across v=0 has the displayed finite value: if q=e^-v, its numerator over (1−q²)² is `q(1+q)²−2 q^a[a+(2−a)q²]`, with a double zero at q=1. There are no further singularities on the real line; for v<0 it equals I_(2−a)(−v), allowing offset 0 (whose order-zero term would have weight zero). This proves (1) even when S−|u| has changed sign. For a=1,2 the reflected images are respectively −L and +L. Generic tilted boundary conditions require the full I_a; arbitrary original-site pairs, not only the special-endpoint first-site survival, are covered. Equation (1) decays exponentially at either distant real time for fixed sites; the imaginary part may nevertheless have the previously derived power-law tail.

## Local signed clock versus positive physical clock: two different thresholds

On the *full* gravitational spectrum use the real entire Cauchy cosine `C(u,λ)=cos(u√λ)` for λ≥0 and `cosh(u√(−λ))` for negative λ. This is a densely defined generally unbounded multiplier. For |u|<S its form matrix element between g_p,g_t exists and equals
```
 [ L(D+u)+L(D−u) +1/(4sinh²((S+u)/2))+1/(4sinh²((S−u)/2)) ]
 /[2cosh x cosh y].                                          (2)
```
Indeed the normalized negative Bessel modes add exactly `[F_a(S+u)+F_a(S−u)]/(cosh x cosh y)` to (1). These are actual convergent spectral sums here. The result does not depend on β. At |u|≥S the positive tail of the negative-mode cosh sum diverges for these probes: one may not analytically continue (2) and call the result a matrix element of the original Cauchy wave.

At p=t=1/γ the actual e₁ equals −(2/γ)g_p, ℓ=arsinh(1/γ), A=1+γ². Thus
```
 ⟨e₁,C(u,H)e₁⟩_form = [sech²(u/2)+{csch²(ℓ+u/2)+csch²(ℓ−u/2)}/2]/A,
                         |u|<2ℓ.                              (3)
```
This equals one at u=0. The full **vector** C(u,H)e₁ exists only for |u|<ℓ, since the squared norm weights the tower by cosh²(νu). Within this smaller interval its squared norm is `[1+(3) evaluated at 2u]/2`, and as |u|↑ℓ is asymptotic to `1/[4A(ℓ−|u|)²]`. The larger interval |u|<2ℓ is the domain of the positive-negative spectral *form expectation*, not the vector domain. The physical positive propagator (1) and its sine part have neither of these finite-real-time failures.

In fact **for every nonzero finite original geometric tape f**, C(u,Hβ)f exists exactly for |u|<ℓ, and the vectors for different separated β are then *identical on the same tape*. If n is the largest occupied index, its Bessel overlap is exp(−ℓν) times a polynomial of degree n−1 in ν with nonzero leading coefficient, by the finite derivatives of exp(−ν arsinh p)/√(1+p²); lower sites cannot cancel it. The tower weights of f therefore grow as a positive constant times `ν^(2n−1) exp(−2ℓν)` before the cosh factors. This proves both threshold statements, including divergence exactly at the endpoint. To prove vector equality below the threshold, pair with each finite e_m, differentiate (2) in a small neighborhood of p=t=1/γ (the spectral sums there converge absolutely with every fixed derivative), and use completeness of the geometric basis. At any larger time the same statement cannot be claimed as a vector identity. This is a property of the signed second-order gravitational equation with finite initial tapes, not finite proper-time chronology of physical cosmological histories.

This also exhibits a concrete indeterminate *gravitational* moment problem. Every finite ket and every power Hβ^j lie in the common finite stencil; consequently all polynomial matrix elements are independent of β. Nevertheless at γ=1 the first-site projection weights are 1/4 for horizontal β and 3/4 for vertical β and their physical propagators differ. More precisely the equality of all local moments gives the identical signed wave throughout its initial existence interval, but cannot recover the global positive projection. In a resolvent measurement on the same site the actual difference is beyond all inverse powers: the rank-one Green response in tr-relative-spectral-trace.md gives, ν=√(−z), Re ν>0,
```
 m_f(z)−m_i(z)= [2π/(1+γ²)] sin(β_f−β_i) exp(−2ℓν)
               /[cos(πν/2−β_f) cos(πν/2−β_i)].
```
Here m=(e₁,(H−z)⁻¹e₁), not the resolvent of the physical density. On z=iR², its absolute magnitude times `exp[(2ℓ+π)R/√2]` tends to `8π|sin(β_f−β_i)|/(1+γ²)` for any two distinct extensions. This fixes the nonperturbative scale directly on the actual tape; it is not a numerical claim about nearly coincident moments.

Kernel boundary: `ThiemannOriginalCauchyKernel` adab6dd96af7 proves the time-weighted finite tower, exact terminal tail, continuing-image reflection and the cancelled double zero over an arbitrary field. Positive Fourier transform, Bessel realization, Hilbert domains and full wave equalities use the written analytic proof, not a full Lean verification.
