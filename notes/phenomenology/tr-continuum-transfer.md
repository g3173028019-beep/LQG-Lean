[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The missing continuum-to-continuum block on the same original volume tape

**Meaning of the comparison.** Prepare a positive scalar-frequency state in extension βi with spectral profile h(l) and retain the same kinematic original 4n tape when evaluating the positive and negative outputs of extension βf. This does **not** transport the state by the incoming scattering isometry, which would preserve the energy label by construction. Let J_i,J_f:L²(dk)→ℓ²(4ℕ) be the actual positive spectral inverses. The positive output before renormalizing is J_f*J_i h; its squared norm is the success probability. The other output is the full true negative Bessel tower of f. γ is fixed.

## Exact positive-to-positive kernel, including the diagonal term
Write t=tanh(πk/2), Dβ(k)²=cos²β+sin²β t² and Nβ(k)²=k t/Dβ(k)². On k,l>0 the distribution kernel of J_f*J_i is
```
 C_fi(k,l) = [cosβf cosβi+sinβf sinβi t(k)²]/[Df(k)Di(k)] δ(k−l)
       +(2/π) sin(βf−βi) Nf(k)Ni(l) PV[1/(l²−k²)] .
```
The principal value uses the symmetric simple-pole convention in l−k, equivalently smooth multiplication by 1/(l+k) there. Formula first on smooth compact supports in the open half-line, then as the bounded contraction J_f*J_i. A π change of extension representative can flip an overall real spectral convention; probabilities remain unchanged.

Proof: The calibrated real generalized wave at x=log s→+∞ has leading √(2/π)Nβ(k)s⁻¹ᐟ² sin(s−π/4−β). For u=e_f(k),v=e_i(l), (u′v−uv′)′=(l²−k²)uv. Thus the upper boundary gives +(2/π)sin(βf−βi)Nf(k)Ni(l). At the left endpoint the asymptotic is (2π)⁻¹ᐟ²[Uβ(k)e^(ikx)+conj(Uβ(k))e^(−ikx)], up to O(e^(2x)) and likewise differentiated, uniformly on any compact positive k band. Here Uβ=(Tβ/|Tβ|)2^(−ik)|Γ(1+ik)|/Γ(1+ik) is unit modulus. The remaining piece of the integrated Wronskian at x=−L→−∞ tends weakly to zero before dividing by l²−k², by oscillation against smooth compact spectral tests. Hence (l²−k²)C_fi is the displayed smooth RHS. The only residual distribution in the interior can be a diagonal δ with scalar density, not δ′: multiplication by l−k kills it. Its coefficient must be Re[U_f(k)conj(U_i(k))], obtained separately by integrating the two left plane waves on (−∞,0]. In fact ∫_{−∞}⁰e^(i(k−l)x)dx=πδ(k−l)−iPV[1/(k−l)]; the opposite exponent is its conjugate. The regularized left remainder is integrable and the right portion is locally integrable/smooth in energy, hence neither contributes a δ. At the pole Im[U_f conj U_i]=−sin(βf−βi)t/(DfDi), exactly the Wronskian PV sign already obtained. This also checks that C_if is the adjoint transpose. Along with the earlier [true tower-to-continuum](tr-extension-transfer-preparation.md) and tower-to-tower Wronskian formulas, this supplies all four changes of spectral block for the actual original operator.

## The two outgoing gravitational **signs** share a sharp ultraviolet tail
Take any nonzero h∈L² supported on [u,v], 0<u<v<∞; no endpoint smoothness is needed here. Assume βf and βi are distinct modulo π. Let M_j=∫ᵤᵛ Ni(l)h(l) l^(2j) dl for integer j. There is a least m≥0 with M_m≠0 (polynomials in l² separate points and are dense on this band, Ni>0), and a least r≥0 with M_{−1−r}≠0 by the same argument in 1/l². On all intervals exterior to the input band the δ and PV disappear. Thus
```
 (C_fi h)(k)=−(2/π)sinΔ Nf(k) k⁻² Σ_{j≥0} M_j k^(−2j)   (k>v),
 (C_fi h)(k)= +(2/π)sinΔ Nf(k)      Σ_{j≥0} M_{−1−j} k^(2j) (0<k<u).
```
Both series converge normally away from their respective band endpoints. In particular each exterior open interval has strictly positive spectral weight; isolated roots are allowed. Initial sharp bandlimitation is genuinely destroyed. At large k, Nf²∼k and
```
 ρ₊(k) ∼ (4/π²)sin²Δ |M_m|² k^(−3−4m).
```
Independently the actual target negative level a_j=a₀+2j has amplitude obtained by pairing h with −(2√(2a_j)/π)cos(βi−πa_j/2)Ni(l)/(a_j²+l²). Expanding as a_j→∞ instead gives
```
 pⱼ⁻ ∼ (8/π²)sin²Δ |M_m|² a_j^(−3−4m).
```
The identical M_m enters because the alternating factors in 1/(a_j²+l²) do not change its absolute square. There are only half as many negative order labels per unit order as continuum dk. Consequently the true unconditioned probabilities above a common absolute-frequency cutoff R obey
```
 ∫_{R}^{∞}ρ₊(k)dk ∼ Σ_{a_j≥R}pⱼ⁻ ∼
 [4sin²Δ |M_m|²/(π²(2+4m))] R^(−2−4m).
```
This is exact leading equal sharing at *high magnitude* of the two gravitational energy signs for each nonzero compact-band preparation, regardless of its first nonvanishing moment. It does not say the total two probabilities are equal or that the target scalar propagates a negative state. Both outputs have strictly positive norm, hence 0<‖J_f*J_i h‖²<1 for a normalized incoming packet. Above energy |H|>E use R=√E. Conditional on success, positive scalar-frequency moments of orders <2+4m survive, those ≥2+4m diverge (the endpoint logarithmically), though the original incoming state had compact frequency support.

The new infrared readout obeys ρ₊(k)∼const·k^(4r) for a vertical target and const·k^(4r+2) otherwise. These soft and ultraviolet cutoffs can be tuned **independently** by actual band packets: choose any positive smooth weight compactly supported on a subinterval, project the Laurent monomials l^(2m) and l^(−2−2r) off the span of the unwanted positive and negative monomials in that weight's L². The two residuals are independent since distinct Laurent monomials are independent on an interval. An appropriate linear combination has nonzero pairing with both, zero with every unwanted one; multiply by the weight/Ni to obtain h. This gives the stated m,r without an unnormalizable monochromatic preparation. An arbitrary spectral weighting of finite detection probabilities is not the cause; the Cauchy tails are fixed by the actual domain change.

## Fully specified positive input and independent closure of both output signs
For an example with no free packet fitting, take βi=0 (horizontal), βf=π/2 (vertical), h(l)=1/N_i(l) on [1,2] and zero otherwise, then divide it by its exact norm √Z, Z=∫₁² coth(πl/2)dl/l. The diagonal δ term here vanishes identically. Before division by √Z the actual positive profile and individual negative weights are
```
 h₊(k) = N_f(k)/(πk) log abs[(2−k)(1+k)/((2+k)(1−k))],
 p⁻(a) = 8/[π²a] · arctan²[a/(a²+2)],    a=2,4,6,…
```
The two band-edge log singularities are square integrable. Directly integrating |h₊|², independently summing the negative weights, and independently integrating Z yields normalized probabilities **0.917706505531831** versus **0.082293494468169**; the raw Parseval residual was <10⁻³⁰. At the common high-frequency cutoff R=100, the actual negative-to-positive tail ratio is 1.01971922 (the predicted limit is 1, not the total-yield ratio). Reproducible focused check: [check-tr-same-tape-transfer.py] (archive reference: check-tr-same-tape-transfer.py). This tests the distribution kernel, its calibration and the negative lattice spacing together; neither output is computed by subtracting the other from one.

A second, entirely **rational** certificate brackets the positive probability in [0.9177065003, 0.9177065459] and the negative probability in [0.0822934541, 0.0822934997]. It encloses π by Machin plus alternating arctangent remainders, bounds the incoming convex norm-integral by midpoint/trapezoid sums with outward-rounded exponential Taylor bounds, and bounds the true unsummed tower tail by 1/(2π²J²). This tighter error control uses complementary probabilities *only in the rational certificate*, not in the independent two-output Parseval audit above. See [certify-tr-band-transfer.py] (archive reference: certify-tr-band-transfer.py). These are interval proofs conditional on the established spectral formulas, not observational data.

**Verification boundary.** The real distribution/PV, spectral unitary and analytic tail classification with actual measures are proved here, not a claimed full new kernel proof. The isolated all-order stock leaf checks the matching phase quadratures, signed finite Cauchy expansions and spacing factor.

Stock Lean 4.37.1 ThiemannContinuumTransfer fd0bdee4882581031db67aecb79d34ac0394a2f65d4f0347b936c4535f170cf2.

The actual rational certificate’s infinite-tail inequality now has a separate stock kernel proof for **all finite truncations**: from a_j=2j, θ=arctan(a/(a²+2))≤1/(2j), and π²p_j=4θ²/j, bound each weighted level by j⁻³ and telescope to Σ_{j>J}π²p_j≤1/(2J²), then take the increasing limit. ThiemannBandTransferTail e663073fe5cd322ffd024117f79071dc0ca56fe53df8573f36c5c87e8ef206ba. This does not purport to formalize the arctangent waveform itself.

## What the newly opened soft continuum does to the full scalar rigging
The old state g=J_i h here is already normalized in a true positive compact band: unlike a finite volume tape it has **no** incoming gravity component near zero or at negative energy. This does not protect the *same tape* from a target quadratic-group-averaging threshold. Write c₀=√(12πG), let s(p) be bounded, square-integrable, continuous and nonzero at p=0, and use the positive scalar momentum shell. In the target extension the raw shell norm cutoff at k=ε is ∫_{ε}∞ |s(c₀k)(C_fi h)(k)|²dk/(2c₀k). For a vertical target with M_{−1}≠0 its logarithmic coefficient is
```
        4 sin²(βf−βi)|M_{−1}s(0)|²/(π³ c₀).
```
Here coefficient means the limit after division by log(1/ε); for s smooth/Lipschitz at 0 the subtracted remainder is bounded. At the old band there was exactly no such divergence. If r≥1 for a vertical target the contribution from (0,ε) instead is O(ε^{4r}); for a fixed nonvertical target it is O(ε^{4r+2}). The two inverse-moment and high-frequency-moment controls in the preceding construction are independent, so eliminating this raw singularity does not necessitate losing the ultraviolet selection. No claim of failure of the consistently dressed physical Hilbert space.

The [finite-resolution full-constraint crossover](tr-threshold-resolved-rigging.md) now also holds for this separately useful family of initial physical band tapes, with its *actual* b_g(0) computable without extending the finite-tape hypothesis by density. Namely, for ν>0 the complementary tower-to-continuum Wronskian gives
```
 b_g(ν)=−(2/π)cos(βi−πν/2) ∫ᵤᵛ Ni(l)h(l)/(l²+ν²)dl,
 b_g(0)=−(2/π)cosβi M_{−1} .
```
For β±=π/2±πκ/2, κ=λ√ε/c₀, their full regulated raw-gain difference therefore has the box and Abel profile from that note, with prefactor A=4cos²βi |M_{−1}s(0)|²/(π²c₀). On k<u/2 the exact Cauchy integral for the positive output is uniformly bounded and N_+=N_−, while the two sin(β±−βi)² differ by O(κ); hence their density difference contributes at most O(κ log(1/ε)). On k≥u/2 the common δ/PV Cauchy representation gives an O(κ) difference in L²: the coefficient of h has that uniform difference; the other term is a fixed transform multiplied by O(κ) after its N factor. For clarity, the common N(k)/(l+k) PV(1/(l−k)) operator is uniformly bounded on this cutoff and input band: split off the ordinary restricted Hilbert transform on a compact interval, with smooth bounded weight plus a regular kernel, and bound the large-k tail by O(k⁻³ᐟ²)‖Ni h‖₁. The positive scalar shell multiplier there is uniformly bounded. Cauchy–Schwarz and the contraction norm then give O(κ) in the weighted density integral. Remaining deep negative modes satisfy the same total-norm estimate as before. This proves the full comparison for band tapes, including sharp-edged L² bands, rather than assuming pointwise convergence of their Hilbert transforms near the endpoints. If βi is itself vertical or M_{−1}=0 the leading asymmetry is zero. On the normalized [1,2] horizontal test above A=|s(0)|²/(π²c₀ Z), and the raw vertical log coefficient is A/π.
