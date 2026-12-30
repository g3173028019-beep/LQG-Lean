[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact evolution on the physical side of the all-extension sign cut

**Result.** In the original symmetric densitized 4ℕ sector of [Assanioussi–Dapor–Liegener–Pawłowski, arXiv:1906.05315v1](https://arxiv.org/pdf/1906.05315v1), fix a quantization γ₀>0 and let a∈(0,2] be the first negative order (1+2β/π mod 2). Set μ=a−1. In the calibrated coordinate t=exp(ℓ)/γ₀ the gravitational sign is literally t>1. On this physical interval the full dimensionless gravitational generator H=Θ/(12πG) is unitarily equivalent, with r=arcosh t, to
```
  −∂ᵣ² − 1/(4 sinh²r) + (1/4−μ²)/cosh²r,    r>0,
  no √r log r term at r=0.
```
The corresponding regular wall-normalized continuum has measure k tanh(πk/2)/Dβ(k)² dk. For every 0<a<2 the two mirror orders a and 2−a have **identical clock evolution and sequential sign-cut measurements after the canonical matching of their scale waves**, despite their different original-volume preparations and signed complementary towers. Two separated scale-bin packets have sharply finite speed for the real second-order Cauchy evolution, but the actual positive-frequency scalar half-wave couples them to first order at arbitrarily short clock times. The scale coordinate compares gravitational sign tests for different quantization parameters on one common tape; it is not spatial distance or a claim of acausal signalling.

## 1. Identify the previously abstract scale transform on the real original tape

The [Laguerre transform](tr-laguerre-liouville.md) sends the volume Hilbert space to L²(ds/s), where H=−(s∂ₛ)²−s² and volume row n is −X exp(−X/2)L¹_(n−1)(X)/√n, X=2s/γ₀. The real Dirichlet disk reproducer −log(1−zζ) goes exactly to exp(−ws/γ₀)−exp(−s/γ₀), w=(1+z)/(1−z): differentiate the generating series in z using Σ L¹_j(X)zʲ=(1−z)⁻²exp(−Xz/(1−z)), then match its value at 0. These reproducing tests with real |z|<1 are total by analyticity.

Define B_μ h(t)=∫₀∞h(s)J_μ(st)ds on these tests. The ordinary scalar Bessel Laplace transform from the earlier original Liouville proof gives
```
  ∫₀∞e^(−ps) J_μ(ts) ds = t⁻¹ F_a(p/t),
  F_a(p)=exp[−μ arsinh(p)]/√(1+p²),    p>0, μ>−1.
```
Thus on every anchored reproducer, t B_μ h(t) is *exactly* the scale kernel ψ_(a,ℓ) constructed by summing the whole negative tower in the [all-extension projector proof](tr-all-extension-cut-spectrum.md), ℓ=log(γ₀ t). That prior isometry and its onto proof now imply B_μ:L²(ds/s)→L²(t dt) is unitary and sign-positive precisely on t>1, **also for −1<μ<−1/2**. There is no tacit restriction to the usual nonnegative-order Fourier–Bessel theorem. For a different γ' on the same original volume tape its positive sign test becomes t>γ'/γ₀ in this same coordinate.

Here the negative side can even be inverted directly. Let P_j=P_j^(μ,0). Then
```
   B_μ[J_(a+2j)](t)=1_(0,1)(t)·t^μ P_j(1−2t²).
```
Indeed for a compact test the adjoint kernel is s∫t f(t)J_μ(st)dt, by Fubini against the anchored Laplace tests. The same formula for these compactly supported polynomials follows by truncation or direct Fubini (near 0 the power is t^(2μ+1), integrable for every μ>−1). For n≥j the monomial moment of t^(2μ+1+2n)P_j(1−2t²) on (0,1) equals (−1)ʲn!Γ(n+μ+1)/[2(n−j)!Γ(n+μ+j+2)], and for n<j it vanishes. Substitute x=t² and integrate the shifted Jacobi Rodrigues formula j times; all endpoint terms vanish. Inserting these moments into the convergent Bessel series of the adjoint integral leaves exactly J_(μ+1+2j)(s). The same weighted norm is 1/[2(a+2j)], the known true negative-mode normalization, not a continuum delta normalization. This explicitly identifies both sides of the same transform.

## 2. The actual domains at the split and the propagation distance

Bessel's equation intertwines multiplication by s² with −∂ₜ²−t⁻¹∂ₜ+μ²/t². Integration by parts intertwines s∂ₛ with −(t∂ₜ+1). Hence before restriction
```
 L f=(1/t)∂ₜ[t(1−t²)f']−(1+μ²/t²)f .
```
The outside is already a reducing spectral subspace. Its transformed SA operator extends this formally symmetric expression on all C_c^∞(1,∞): the inverse Hankel image is s∫tf(t)J_μ(st)dt, O(s^(μ+1)) at zero with the same bound after log derivatives, and rapidly decreasing at infinity with its derivatives by repeated integration of the t-Bessel operator on the compact interior support. It lies in the original minimal domain. Testing against these compact vectors gives the expression distributionally on the whole transformed domain. At t=1 the regular-singular solutions are a finite trace and a logarithm (both in L²(tdt)); infinity is limit-point, as is also manifest from the decaying half-line Schrödinger potential below. Which log boundary does the source choose? The rapidly decaying original h(s)=s e^(−ps) lies in every original extension's domain. Its actual positive projection has exterior value −∂ₚ[t⁻¹F_a(p/t)], smooth at t=1 and nonzero there for some p because F_a is not constant. Every selfadjoint scalar wall boundary is a line in the constant/logarithmic boundary data. This single true-domain test forces the line with zero log coefficient, not a Robin condition assumed by analogy. At the different interior endpoint t=0 the actual powers are t^μ, even when μ is negative.

For t=cosh r the Hilbert measure is sinh r cosh r dr. Conjugating by its square root gives the operator in the opening and the claimed critical no-log wall. In the original exterior t-wave, the ground-state identity for regular compactly supported tests at infinity is
```
  ⟨f,L f⟩ = ∫₁∞ (t²−1)/t · |(tf)'|² dt
              +(1−μ²)∫₁∞ |f|²/t dt .
```
Indeed the discrepancy of integrands before integration is ∂ₜ[(t²−1)|f|²], whose endpoint terms vanish. The true nonnegative regular extension is the closure of this no-log form: interior cutoffs approaching the wall with logarithmically spread slope have energy cost O(1/|log ε|), so they approximate bounded traces; logarithmic singular solutions have infinite energy. Infinity is limit-point. The critical μ=1 gives an explicit bounded wall-normalized zero solution 1/t with logarithmically infinite L²(t dt) norm; it is a resonance, not a physical atom.

Consequently matching identical exterior Hankel waves intertwines every bounded Borel function of the clock generators for a and 2−a, because both their differential expressions AND their domains coincide. It also intertwines the whole family of scale gates t>c, c≥1, hence arbitrary finite sequential records formed from these gates and the clock at a fixed γ₀. Preparations made instead by projecting the same original volume tape in the two quantizations need not have identical scale profiles, and the actual original volume operators are not being equated. At a=2 there is no second normalizable first order 0 to compare.

## 3. Absolute continuum normalization independently at the physical wall

The unit-wall-value regular solution of L f=k² f, k>0, is
```
  φ_k(t)=t^μ ₂F₁((a+ik)/2,(a−ik)/2;1;1−t²).
```
Substitution gives the Gauss equation; Euler transformation directly agrees with the mirror a→2−a. At r→∞ it has waves c_a(k)e^((−1+ik)r) plus its conjugate, with
```
 c_a(k)=2^(1−ik) Γ(ik)/[Γ((a+ik)/2)Γ((2−a+ik)/2)] .
```
This is the ordinary Gauss connection formula on the negative-real argument. Reflection and |Γ(ik)|²=π/(k sinhπk) give |c_a|²=2Dβ²/[πk tanh(πk/2)], where Dβ²=cos²β+sin²β·tanh²(πk/2) and sin²(πa/2)=cos²β. The mass Jacobian's square root behaves as eʳ/2, so the outgoing coefficient of the ordinary half-line Schrödinger wave is c_a/2 and its real standing amplitude is |c_a|. The Wronskian normalization to dk is therefore √(2/π)/|c_a|, giving the measure announced above. On compact positive-energy intervals the short-range infinity potential gives ordinary continuous Jost boundary values and no poles on the real axis (nonzero incoming and outgoing coefficient). Together with the already normalized original positive/negative decomposition and absence of a zero atom this exhausts the actual physical generator. This does not assign the same density to an arbitrary fixed volume row; its overlap with φ_k is required.

As a useful consequence for compact positive-bin tests f,g, let m_f=∫₁∞φ₀(t)f(t)t dt. If the threshold overlaps do not vanish, their matrix element of exp(−uH) behaves for u→∞ as
```
  √π (π/2)/(4 sin²(πa/2)) · conj(m_g)m_f u^(−3/2),   0<a<2;
  conj(m_g)m_f/√(πu),                                   a=2.
```
This follows from analyticity of φ_k on compact t-sets at k=0 and the explicit normalized measure. It is the clock-square semigroup, not real-time expansion. Thus two mirror orders have the same regular threshold law while the unpaired resonant extension has a genuinely different power.

## 4. Exact difference between physical positive frequency and a local Cauchy wave

For f,g smooth nonnegative, nonzero, supported in disjoint compact exterior bins at separation R in r, the matrix elements of cos(τ√H) and sin(τ√H)/√H vanish for |τ|<R. The ground-state divergence form gives the real local wave equation at unit characteristic speed in r. The usual truncated-cone energy identity applies first to compact interior intervals and then to the regular boundary by form approximation; reflection there cannot shorten any r distance. Equivalently the local ground-transformed diffusion form has intrinsic path length dt/√(t²−1)=dr, giving the same cosine support bound. By contrast,
```
   d/dτ ⟨g,e^(iτ√H)f⟩|₀ = i⟨g,√H f⟩ ≠ 0 .
```
For disjoint supports the negative of the real scalar on the right is (2√π)⁻¹∫₀∞ u^(−3/2)⟨g,e^(−uH)f⟩du, by the scalar square-root subordination formula and ⟨g,f⟩=0. The integrand is strictly positive: the ground-state transformed regular form is a positivity-preserving diffusion with nonnegative killing (1−μ²), and the heat kernel killed on any connected compact interior interval containing both supports is strictly positive and bounded above by the regular half-line kernel on positive tests. Spectral-domain regularity gives convergence of the subordination pairing. The actual positive-frequency **amplitude** therefore opens linearly, its squared overlap quadratically. A scale sign gate can be written as the difference of two of the original nested positive projectors. This is a statement about the original model comparison observable, not about signals in FRW spacetime.

**Verification split.** Stock Lean 4.37.1 `ThiemannPhysicalClockHankel` 5ce01c042533 proves the transformed differential and ground-state identities, complete Gauss ODE substitution and wall normalization algebra, and constructs the entire compact finite-mode coefficient sequence with exact termination and eigenvalue for *all* degrees at every positive rational a. The Hankel unitarity, source domain, selfadjoint functional calculus, spectral measure and propagation results above are analytic, not claimed as full Lean Hilbert-space proofs. The positive-sector clock is distinct from the literal signed matter density in printed Eq.(67).

**Native all-degree Bessel binding.** Stock `ThiemannHankelBesselMoments` 13bc76676e2c implements the entire weighted shifted-Rodrigues polynomial at arbitrary positive rational a, evaluates its actual beta moments and proves zero for *every* Taylor power n<j and the correct signed factorial/gamma ratio for *every* n≥j. Thus the two sides of the explicit original negative-mode Hankel integral above have coefficientwise matching constructed Taylor series, not just the same ODE/eigenvalue. Convergence/interchange and positive-spectrum continuum are still analytic. The rational algebra extends to real a>0 coefficientwise by continuity of the two rational functions, not via an imported Mathlib Hilbert-space axiom.
