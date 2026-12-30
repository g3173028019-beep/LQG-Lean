[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A finite incompatibility survives arbitrarily large scalar energy

In the actual broad-wall limit of [the normalized mLQC-I observables](tr-broad-wall-observables.md), put F(q)=√q e^(−q²/4), u=0, Lγ=(1+γ²)/γ and S=physical Hubble/Hds. Take the original binary volume effect Q_m=J⁎1_{N≤m K² Lγ}J for m>0. As K→∞,
```
 ⟨i[S,Q_m]⟩ → (4/π²) Σ_(n≥1,odd) sin(2n atan m)/n² .
```
The expression is strictly positive for all finite m>0; the median m=1 maximizes it, with value 4 Catalan/π²≈0.3712. At m=1 limiting Var(S)=1/2, Var(Q_1)=1/8 and the *binary outcome* variance of the volume measurement is 1/4. Noncommutation is a property of the physical projection and not a finite-energy correction: the kinematic wall symbols are both ordinary multiplication operators. It obstructs a joint POVM with the **sharp spectral measurement of the physical Hubble operator** and this volume effect. This is not a claim that noncommutation alone forbids every joint approximate measurement of two unsharp quantities. Narrow-relative-width packets used in the earlier calculation do not see this broad-profile limit.

In fact for this one explicit family, the spectral measure of the **effect regarded as an operator**, distinct from the physical yes/no output distribution, is Beta(p,1−p), where p=2 atan(m)/π. More generally this holds for any binary wall-symbol region with Cauchy measure p∈(0,1), e.g. finite unions of original scaled volume bins. There is an explicit scalar-resolvent formula for arbitrary bounded real functions of kinematic wall volume and sign before their physical compression.

## Why there is no joint-measurement shortcut

By the true positive and negative limiting transformations, unweighted angular Fourier inversion gives the Hardy subspace of ℱ_+H on R, p>0. The chosen state has wave Φ(x)=1/[√π(1−ix)]. Explicit Cayley unitary from H² of the circle to this subspace sends f(e^(iθ)) to Φ(x) f((x−i)/(x+i)): the boundary measures match by x=−cot(θ/2), dθ/(2π)=dx/[π(1+x²)]. It is onto: equivalently Cayley composition with the standard Cauchy kernel prefactor maps analytic Hardy functions in the upper half-plane isometrically onto disc H², with an explicit inverse composition. One can also check the Fourier images of the circle monomials by the Laguerre orthogonal basis on p>0. Thus the chosen state is the constant 1. The physical Hubble and volume operators become Toeplitz compressions T_f,T_g, f=sgn x=−sgn(sinθ), g=1_{|θ|≤α} on (−π,π), α=2atan m. For the gate, which is discontinuous, the limiting sign/volume Fourier multiplication still converges strongly: approximate the interval by bounded continuous cutoffs; its two boundary points carry zero mass for each fixed L² Fourier packet. Apply the general two-sheet strong projector result before taking products.

For n≥1 odd, f_n=2i/(πn), and f_n=0 for even n and zero; g_0=p, g_n=sin(nα)/(πn) for n≥1. Since the vacuum expectations of T_fT_g and T_gT_f are the two conjugate **positive-frequency-only** sums, their signed difference gives the above series. Restoring the missing negative frequencies would wrongly give zero. For α∈(0,π), differentiation on compact subintervals gives
```
 d/dα [Σ_(odd n) sin(nα)/n²] = (1/2)log cot(α/2);
```
obtain it from the absolutely convergent Abel logarithm with its boundary limit. With both endpoint values zero this proves strict positivity and the maximum at α=π/2. There the alternating odd-square sum is Catalan's constant; each pair 1/(4j+1)²−1/(4j+3)² is positive. The source model specifies the Hubble sign convention i[N,D] and the scalar phase e^(iku); reversing the Hubble sign would reverse the commutator sign, not its size.

## Spectral readout of any single compressed wall test

For a bounded real kinematic symbol a(θ), set z>−ess inf a. The physical one-observable limit in this state obeys
```
 ⟨1,(z+T_a)⁻¹1⟩ = exp[−∫ log(z+a(θ)) dθ/(2π)] .               (1)
```
Indeed let U(w) be the exponential of one half of the analytic Poisson integral of log(z+a) on the disk, normalized U(0)>0. Its boundary modulus squared equals z+a; both U and 1/U are bounded analytic since the log data are bounded. On Hardy space z+T_a=T_U⁎T_U, and T_U⁎1=conj(U(0))1. Taking the inverse yields precisely 1/|U(0)|², (1). This determines the spectral measure via the ordinary scalar resolvent, **not** by applying the spectral function directly before compression. Applied to a=1_E with angular measure p it yields z^(p−1)(1+z)^(−p), the Stieltjes transform of x^(p−1)(1−x)^(−p) sin(πp) dx/π on (0,1). This is Beta(p,1−p). In particular E Q²=p(p+1)/2, rather than p for a projection. For m=1, S and 2Q_1−I each have the same one-variable arcsine law, yet their physical commutator in the same state is nonzero.

For finitely many outcome regions with angular weights p_i and distinct real values a_i, (1) is ∏(z+a_i)^(−p_i); equivalently the spectral law of this *one* compressed linear test is that of Σ a_i Y_i for a Dirichlet random vector of parameters p_i (omit empty regions, Σp_i=1). An elementary verification integrates exp[−Σ(z+a_i)t_i]∏t_i^(p_i−1)/Γ(p_i) over t_i>0, then uses t_i=T Y_i and the one-dimensional T integral. This scalar representation of each linear test does not provide a joint sharp spectral measure of all the physical operators; the explicit Catalan witness above tests the lost information. The two unbounded limits (Hardy density and strong-resolvent questions) are not required for (1).

The physical wall identifications, Hardy factorization and limiting functional calculus here are analytic. Native ThiemannProjectedGateInterference 12bf46c62e60 verifies arbitrary finite complex Fourier contractions with the physical sign, exact all-pair numerator/reciprocal algebra, and positive-mode gate second moment.
