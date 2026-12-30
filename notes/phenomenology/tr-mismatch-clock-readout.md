[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# What the exactly distinguishable original state actually measures: scalar-frequency tail and geometric cost

For 0<a<b≤2, d=(b−a)/2>1/2, [the exact unique original mismatch state](tr-all-extension-cut-spectrum.md) f is in the positive continuum of the b gravitational realization and the negative tower of a. Here the **b side is a genuine scalar-clock universe**; no physical clock is assigned to the negative a tower. Write B(a,r) for Euler's beta function, t_k=tanh(πk/2), D_b(k)²=cos²β_b+sin²β_b·t_k². On the unit f the actual positive continuum dk probability density is
```
 ρ_b(k)=C₀ [k t_k/D_b(k)²] · |Γ((a+ik)/2)/Γ((b+ik)/2)|⁴, k>0,
 C₀=Γ(d)²/[2Γ(1−d)² B(a,2d−1)] .
```
At a generic b<2 it vanishes quadratically near k=0; at b=2 it has a finite positive threshold value. At infinity ρ_b(k)∼C∞ k^(−1−α) with α=4d−2∈(0,2) and C∞=2^(4d)C₀. Thus the actual scalar frequency k has finite pth moments exactly for 0≤p<α. No finite second moment is possible; even its mean diverges if d≤3/4. These are properties of the specific exact readout, not a pathology asserted for ordinary semiclassical states.

**Derivation.** Let h=v^a ₂F₁(a,1−d;a+d;−v²), anchored by subtracting h(0_z). Its original a-tower coefficients in normalized gravitational modes are (−1)^j A_j √((a+2j)/2), A_j=(a)_j(1−d)_j/[(a+d)_j j!]. Its squared norm N is
```
 N=Γ(a+d)² B(a,2d−1)/[2 Γ(a)² Γ(d)²].
```
To see this without borrowing a target continuum norm, use the known half-line cut profile q(t)=2exp(−at)(1−exp(−2t))^(d−1)/Γ(d) for t>0, reflected and translated on the a side. It has squared norm 2B(a,2d−1)/Γ(d)². The common one-dimensional space identifies its inverse transform with a scalar multiple of h. At w→+∞ the unanchored F_a(w e^(−ℓ))∼2^(1−a)(w e^(−ℓ))^(−a); after dropping the w-independent anchor the coefficient is found by ∫₀∞ q(t)exp(−at)dt=Γ(a)/Γ(a+d). Since v^a∼(γ/(2w))^a the multiple is 2Γ(a)/Γ(a+d), giving N as stated. Dominated convergence at this end is direct for ℓ≤logγ, w>0.

The [true Bessel Wronskian](tr-extension-transfer-preparation.md) for incoming normalized a-order ν into extension b gives −(2√(2ν)/π) cos(β_b−πν/2) √(k t_k)/[D_b(k)(ν²+k²)]. Multiplying by the raw coefficients and summing cancels their alternating sign. The full meromorphic beta double-integral identity in the [mismatch construction](tr-all-extension-cut-spectrum.md) at s=ik sums ∑ν A_j/(ν²+k²) to Γ(a+d)Γ(d)/(4Γ(a)) times |Γ((a+ik)/2)/Γ((b+ik)/2)|². The sum is locally absolutely convergent, and the original finite truncations converge in the true spectral Hilbert space since d>1/2. Divide by √N, square, and use cos²(β_b−πa/2)=sin²πd and Euler reflection. This gives the displayed fully normalized continuum, not a spectral shape with an unfixed constant.

The discrete negative tower in the a realization carries probabilities p_j=(a+2j)A_j²/(2N). Although it is purely discrete and its signed energy is negative, its absolute frequencies ν=a+2j satisfy the same leading tail as the positive continuum:
```
 p_j∼4 C₀ j^(1−4d),       Pr_a[ν>K]∼Pr_b[k>K]∼ (C∞/α) K^(−α).
```
The spacing of ν is exactly two, essential for the equality. The signed a-side cosh evolution of this particular raw state is not defined as a finite-norm vector for any nonzero scalar time because of these algebraic weights. In the b quantization unitary physical evolution exists at every clock. In units of the dimensionless scalar time of the original transform its actual survival obeys
```
  1−|⟨f,e^(iτ√H_b)f⟩|² ∼ π C∞ |τ|^α/[Γ(1+α) sin(πα/2)] .
```
Indeed rescale the cosine deficit integral against ρ_b and use ∫₀∞(1−cos u)u^(−1−α)du=π/[2Γ(1+α)sin(πα/2)]; the bounded low-energy region is O(τ²). The imaginary part squared is smaller using the bound min(1,k|τ|), with a possible |τ|log(1/|τ|) at α=1. This is a genuine nonquadratic physical readout.

**Price in actual original volume.** At the original GR endpoint z=1, v(z) has a simple zero, so h has a nonanalytic term with exponent a∈(0,1). At the two wall points v=±i, the hypergeometric connection at −v²=1 has its first nonanalytic term with nonzero coefficient Γ(a+d)Γ(1−2d)/[Γ(a)Γ(1−d)] and exponent 2d−1. The original disk coordinate of 1+v² is square-root in the distance to each wall, giving the exponent d−1/2∈(0,1/2); the smoother first square-root term cannot cancel it. Those are the only singularities on the original unit circle. Standard Darboux coefficient extraction of the local Puiseux expansions gives, after the **actual** ket weighting √n, a GR carrier of order n^(−a−1/2) and two wall carriers of order n^(−d). The leading carriers have distinct unit-modulus phases (γ fixed in (0,∞)). Their squared trigonometric sum has strictly positive Cesàro mean, including at exponent ties; summation by parts gives the actual power-tail criterion
```
        ⟨N^p⟩ finite  ⇔  0≤p<p₀=min(2a,2d−1).
```
In particular the **mean original volume is infinite** in the exact discriminator. This does not prevent finite laboratories in the formal model from approximating that distinction: truncate f at labels n≤M and normalize. Its lost norm-squared δ_M is Θ(M^(−p₀)), by the same positive average. The normalized truncation has fidelity squared 1−δ_M with f; its probability for the wrong sign in either realization is at most δ_M. This is an explicit finite-window approximation cost, not a lower bound on every possible experiment or an observation of a varying Immirzi parameter.

**Verification scope.** ThiemannMismatchClock d710e0058228 (stock Lean 4.37.1) checks the two independent norm/continuum prefactors, exact matching of the spacing-two tail coefficients, and the full strict moment thresholds. Original disk singularity analysis, Γ/Bessel transform, Hilbert-space and scalar-time limit are analytic.
