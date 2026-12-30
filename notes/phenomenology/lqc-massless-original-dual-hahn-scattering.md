[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original massless LQC exact continuous dual Hahn physical spectral resolution, scalar-clock reflection and volume readout

This is a positive explicit solution of the actual original massless homogeneous constraint of arXiv:1307.5222v2 Eqs. (39),(41)–(46), continuing the already constructed common ordinary undensitized and densitized physical scalar-clock Hilbert space and its genuine log-volume scattering. It replaces the previously implicit genuine regular-column coefficient A_d by an exact gamma-function expression; gives the full source spectral measure and both clock-frequency physical rigging densities explicitly; and constructs exact bounded relational volume matrix elements at every scalar time. It is not an extension of the separately recorded ordinary-volume moment-domain restriction, nor a new assumption about full massive/hybrid interactions.

## 1. Exact original Jacobi row and normalized polynomial solution

Use the genuine common source geometry operator Θ=a J₀, a=12πG, on the positive semilattice n≥1, volume V_n=V_*n. At x=ν²=p²/a its regular column has f₁=1 and

```
(J₀ f)_n=2n²f_n−(n+1/2)√[n(n+1)] f_(n+1)
                −(n−1/2)√[n(n−1)] f_(n−1),
χ_n=√n f_n,  χ₀=0,  χ₁=1,
n(n+1/2)χ_(n+1)+n(n−1/2)χ_(n−1)=(2n²−ν²)χ_n.
```

The coefficients above are the actual original row and not a slowly varying asymptotic reference. Put j=n−1. They exactly agree with the continuous dual Hahn polynomials with parameters α=1/2, b=c=1. Specifically define the terminating polynomial

```
S_j(ν²)=(3/2)_j² ³F₂(−j,1/2+iν,1/2−iν;3/2,3/2;1),
P_j(ν²)=S_j(ν²)/[(3/2)_j j! √(j+1)].
```

The normalized continuous dual Hahn Jacobi recurrence has diagonal A_j+C_j−α² and off-diagonal −√(A_j C_(j+1)), with A_j=(j+α+b)(j+α+c), C_j=j(j+b+c−1), and C₀=0. Here these are exactly 2(j+1)² and −(j+3/2)√((j+1)(j+2)); thus the normalized Jacobi row, including its actual left boundary, gives f_n=P_(n−1) by uniqueness of the regular recursion. These identities may also be proved without citing the recurrence by the following generating ODE. They check the specific radical-free source polynomials, for instance

```
χ₂=(4−2x)/3,
χ₃=(2x²−20x+23)/15,
χ₄=−4(x−6)(x²−22x+22)/315.
```

For direct generating verification put H(t)=∑_(n≥1) χ_n t^(n−1). Multiplying the above original row by t^(n−1) and formally summing yields

```
t(1−t)² H'' +(3/2−6t+9t²/2)H' +(3t−2+ν²)H=0.
```

Indeed the raising term gives t H''+3H'/2, the lowering term gives t³H''+(9/2)t²H'+3tH, and the middle term gives 2t²H''+6tH'+(2−ν²)H. Substituting H=(1−t)^r F with r=−1+iν cancels a factor 1−t and gives the Gauss equation with parameters A=1/2+iν, B=1+iν, C=3/2:

```
t(1−t)F''+[3/2−(5/2+2iν)t]F'−(1/2+iν)(1+iν)F=0.
```

The original χ₁=1 uniquely determines its analytic-at-zero solution. Hence

```
H(t)=(1−t)^(−1+iν) ²F₁(1/2+iν,1+iν;3/2;t),    |t|<1.
```

This independent original-row derivation verifies the continuous dual Hahn identification using the standard generating identity and fixes all normalization conventions. In the notation of DLMF, the polynomial is exactly §18.26.2 with α,b,c above and the generating formula is §18.26.19 (https://dlmf.nist.gov/18.26.E19).

## 2. Full exact original geometry spectral density and raw physical rigging weight

The continuous dual Hahn orthogonality on ν>0 has normalized e₁ density

```
μ(ν)=1/[2π Γ(3/2)² Γ(2)]
      |Γ(1/2+iν) Γ(1+iν)² / Γ(2iν)|².
```

This is the normalized DLMF §18.25.2, §18.25.6–8 continuous dual Hahn weight, with norm ratios h_j/h₀=j!(3/2)_j²(2)_j (https://dlmf.nist.gov/18.25.E8). Since (2)_j=(j+1)j!, our P_j really is the orthonormal normalization for this probability measure, rather than monic or unnormalized polynomials. Explicit reflection/duplication gamma identities give

```
|Γ(1/2+iν)|²=π/cosh(πν),
|Γ(1+iν)|²=πν/sinh(πν),
|Γ(2iν)|²=π/[2ν sinh(2πν)],
μ(ν)=8ν³/sinh(πν).
```

For completeness one does not need to assume polynomial completeness of an arbitrary Stieltjes measure with moments growing at this rate. The actual J₀ essentially selfadjoint minimal finite-support core was already proved by its true nonreal tail. The orthogonality identifies an isometry U from that source core into L²(μ), intertwining the minimal source with the multiplication operator ν² there. Its closure intertwines the self-adjoint source J₀ with the closed multiplication operator. For any nonreal z, the source resolvent exists; applying the ambient multiplication resolvent proves that the closed image is invariant by both multiplication resolvents (z and conjugate z). So that image is reducing for the full multiplication spectral measure. It contains the constant 1 (e₁). All bounded multiplication indicators in ν² applied to 1 are therefore in the image. Since ν² is injective on ν>0 and the finite measure is a probability, their span is dense in L²(μ), proving U onto. This identifies the **actual original full** source geometry spectral measure, not just one orthogonality measure of a formal Jacobi recurrence.

Equivalently in physical energy λ=p²=aν² the true cyclic e₁ density is

```
w(λ)=4ν²/[a sinh(πν)],
ν=√(λ/a), λ>0,
σ(Θ)=[0,∞), multiplicity 1, purely absolutely continuous.
```

This explicitly identifies the density reached independently by the original complex tail Weyl analysis. In particular as p→0, w(p²)∼4p/(π a√a), with no point mass at zero. The previously proved ordinary raw group-average pairing in the original non-densitized test variables F,G, fixed finite volume support, compact scalar momentum support, now has the exact closed coefficient (with both momentum signs and ν=|p|/√a):

```
η_und(F,G)=∫_R [4ν²/(a b₁ sinh(πν))] conj(g_F(p)) g_G(p) dp,
g_F(p)=Σ_n f_n^u(p) F_n(p),  f_n^u(p)=√(b₁/b_n) P_(n−1)(ν²).
```

Here b_n is the actual inverse-volume coefficient of the original undensitized constraint. The exact earlier original congruence to the densitized test rigging multiplies by b₁ as required; the physical half-density map to common Θ spectral initial data is still g(p)/√(2p b₁) on the positive frequency sector. Thus both the absolute physical rigging normalization and the entire observable Hilbert spectral measure no longer require an unknown amplitude or numerical fitting.

## 3. Actual tail coefficient from the source generating connection

The earlier original source tail transfer theorem proved the exact large-n regular solution, uniformly on compact ν>0 intervals,

```
f_n=n^(-1/2)[A_d(ν)n^(iν)+conj(A_d(ν))n^(−iν)] +O(n^(-5/2)).
```

To identify A_d itself (including its phase fixed by the actual n^{±iν} convention, not merely its modulus), use the original H(t) just obtained. The Gauss connection at t=1 for t real below 1 has nonintegral exponent difference −2iν. Its analytic factors in 1−t have value one at zero, yielding

```
H(t)=C_+(ν)(1−t)^(−1−iν)[1+O(1−t)]
    +C_−(ν)(1−t)^(−1+iν)[1+O(1−t)],
C_+(ν)=Γ(3/2)Γ(2iν)/[Γ(1/2+iν)Γ(1+iν)],
C_−(ν)=conj(C_+(ν)).
```

This is the standard Gauss two-solution connection (DLMF §15.10.21 and the analytic solutions at z=1, https://dlmf.nist.gov/15.10). It can be matched to the previously proved **actual discrete** asymptotic by Abel extraction on the real axis. For δ=−log t→0+,

```
∑_(n≥1) n^(±iν)t^(n−1)
 = (1−t)^(−1∓iν) [Γ(1±iν)+o(1)].
```

To prove this, first write δ^(1±iν) e^(−δ) times the sum as δ∑(δn)^(±iν)e^(−δ n). Restrict to compact s=δn away from zero and infinity for ordinary Riemann-sum convergence; small s is bounded uniformly by the interval length plus δ (the oscillatory factor has modulus 1), and large s by its geometric exponential tail. The limit is exactly ∫_0∞s^(±iν)e^−s ds, and δ/(1−t)→1. The summable O(n^-2) remainder in χ_n from the actual source tail contributes a uniformly bounded Abel sum. Comparing the two expansions of (1−t)H(t) gives a two-phase combination of the difference between A_dΓ(1+iν) and C_+ and its conjugate tending to zero. Along t sequences such that −ν log(1−t) is respectively 0 and π/2 modulo 2π this forces both real and imaginary parts of that difference to vanish. Thus the **actual source coefficient** is

```
A_d(ν)=Γ(3/2)Γ(2iν)/[Γ(1/2+iν) Γ(1+iν)²]
      =2^(2iν−2)/[iν Γ(1+iν)].
```

The second equality is immediate from gamma duplication and Γ(1+iν)=iνΓ(iν). It gives |A_d|²=sinh(πν)/(16πν³), matching 1/(4π aν|A_d|²)=w(aν²) from the independent actual Weyl current. At threshold this gives A_d∼−i/(4ν), with the expected χ_n leading coefficient (1/2)log n in the zero-energy solution after adding its conjugate. The two-branch amplitude and phase are both now exact.

## 4. Exact physical reflection and a uniform genuine log-volume fluctuation estimate

Retain the genuine scalar-clock Fourier conventions used in the existing scattering proof: the incoming log-volume wave uses q(ν)e^(iθ(ν))e^(iν y) and the outgoing uses q(ν)e^(−iθ(ν))e^(−iν y), with θ=arg A_d and q normalized in L²(dν). The exact reflection after real-space orientation reversal is multiplication by

```
S(ν)=exp(−2iθ(ν))=−2^(−4iν) Γ(1+iν)/Γ(1−iν), ν>0.
```

This is the original physical scalar-clock reflection (unitary on the entire positive-frequency physical momentum Hilbert space), not an adjustable effective bounce parameter. Its phase derivative is explicitly

```
Y(ν)=θ'(ν)=2 log 2−Re ψ(1+iν),
ψ=Γ'/Γ.
```

The existing actual all-centered-polynomial log-volume moment scattering theorem on compact smooth positive-frequency preparations then identifies the physical sum of incoming and outgoing asymptotic centered log N means as

```
μ_in+μ_out=−2⟨Y⟩=2⟨Re ψ(1+iν)⟩−4 log 2.
```

These are genuine discrete volume PVM means on the true physical wavefunction at both time ends (not merely asymptotic continuum model predictions). For a narrow high-momentum preparation the phase shift is approximately 2⟨logν⟩−4log2+O(ν_min^−2) by Stirling's digamma expansion; at low momentum it tends to −2γ_E−4log2 with O(ν_max²). No assumption about momentum peakedness is needed for the exact formula.

A quantitative positive control of the actual asymptotic log-volume dispersions also follows from the exact phase. The absolutely convergent digamma expansion (DLMF §5.7.6, https://dlmf.nist.gov/5.7.E6) gives

```
D(ν)=Re ψ(1+iν)=−γ_E+∑_(k≥1) ν²/[k(k²+ν²)],
ν D'(ν)=2ν²∑_(k≥1) k/(k²+ν²)²>0.
```

Termwise differentiation is justified uniformly on compact ν intervals. A simple global bound suffices. For 0<ν≤1 the first summand is at most 1/2, by (1+ν²)^2≥4ν²; the remaining summands total ≤2ν²∑_(k≥2)k^−3≤2∫_1∞x^−3dx=1. For ν≥1 let g(x)=2ν² x/(x²+ν²)^2 on x≥0. It is nonnegative smooth unimodal, ∫_0∞g(x)dx=1, maximum 9/(8√3 ν)<1. The integral sum inequality ∑g(k)≤∫g+max g follows by summing g(k)−g(x)≤∫_(k−1)^k(g')_+ over each unit interval and then using its total positive variation. Therefore νD'(ν)≤2 uniformly. This proves Y as a multiplier is globally Lipschitz with constant 2 in log ν. For any compact smooth normalized q and independent ν,ν′ with distribution |q|²dν, the variance identity gives

```
Var(Y)=1/2 E|Y(ν)−Y(ν′)|²≤4 Var(logν).
```

The actual phase dispersion triangle bound already proved on the source then gives the uniform physical relation

```
|σ_out(log N)−σ_in(log N)| ≤ 4 σ(logν),
```

for the true asymptotic centered log-volume readouts on those preparations. This explicit constant is a valid global bound, not asserted sharp. No high-frequency estimate was used to derive it. The bounded probability propagation and exact unitary reflection retain their earlier entire physical Hilbert scope.

## 5. Bounded original volume readout and exact scalar time from the minimum-volume state

As an explicit bounded relational observable, start with the normalized original clock-reference volume eigenstate e₁, not a continuum trial profile. Measure the true projection onto V=V_* at later scalar time φ. Its exact physical survival amplitude and probability in the common undensitized/densitized physical Hilbert representations are

```
T=√a φ,
K₁₁(T)=⟨e₁,e^(i√Θ φ)e₁⟩=∫_0∞ [8ν³/sinh(πν)]e^(iνT)dν,
P(V=V_* at φ | e₁ at 0)=|K₁₁(T)|².
```

Using 1/sinh(πν)=2∑_(m≥0)e^(−(2m+1)πν) and integrating each exponential gives the exact absolutely convergent sum for all T real:

```
K₁₁(T)=96∑_(m≥0) [(2m+1)π−iT]^−4.
```

The integral exchange is justified by the absolute integrated series, since ∑ 1/(2m+1)^4<∞. This returns K₁₁(0)=1 using the odd fourth-power sum. A controlled computational error is available directly: truncating at m=M−1, its absolute tail ≤96π^-4∑_(m≥M)(2m+1)^−4 ≤ 16/[π⁴(2M−1)^3] for M≥1 by monotonic integral comparison. Thus this exact source survival observable is calculable to any specified tolerance at any finite scalar time, with no volume lattice cutoff.

Its real part simplifies entirely: combine positive and negative odd m to get Re K₁₁=48∑_(m∈Z)[(2m+1)π−iT]^−4. The meromorphic cosecant pole identity gives ∑_(m∈Z)[(2m+1)π−iT]^−2=(1/4)sech²(T/2). Differentiating twice (the series of derivatives converges uniformly on compact T) yields, with s=sech²(T/2),

```
Re K₁₁=−2 d²s/dT²=3s²−2s.
```

For the imaginary part the actual low momentum endpoint is retained: μ(ν)=(8/π)ν²+O(ν⁴); its derivatives decay exponentially at infinity. Integrating by parts gives K₁₁(T)=−16i/(π T³)+O(T^−5) as T→+∞ (conjugate for T<0); Re K decays exponentially as above. Consequently the genuine probability of returning to the original minimum volume from that exact initial state is asymptotic to 256/(π² T^6). This is a bounded original clock projection and has no unbounded-volume-domain issue.

In fact all volume transition amplitudes are explicitly recovered by finite differentiation of this same exact source function:

```
K_nm(T)=P_(n−1)(−∂_T²) P_(m−1)(−∂_T²) K₁₁(T).
```

This follows from the actual full spectral transform and ordinary dominated differentiation (the density decays exponentially, and each fixed finite-volume f_n is a polynomial). The formula connects every original volume eigenstate and therefore gives every finite-window PVM expectation for any fixed finite-support physical initial geometry state. More general normalized physical states follow by the actual unitary and approximation in physical norm for every bounded PVM or bounded function of volume. This is a closed computable positive construction of genuine physical scalar-clock dynamics and its bounded relational geometric readout everywhere in the original massless model.

## Scope and provenance

The full massless homogeneous positive-semilattice quantum geometry and its common ordinary physical scalar-clock rigging have explicit continuous dual Hahn polynomials, closed spectral weight, exact unitary reflection, phase shift, controlled physical log-volume dispersions and exact bounded relational volume transitions. The infinite-dimensional unitary and ordinary spectral/analytic estimates are written analytically here, with the exact source finite polynomial coefficients, generating-ODE factorization, phase/density normalization and clock expression arithmetic kernel-checked in the companion Lean file. The positive construction is specific to the original massless sector with constant scalar momentum. It does not identify the preferred self-adjoint extension of the actual full coupled signed massive/Gowdy constraint or its physical zero spectral measure. Relevant standard-function references: DLMF §18.25.6–8, §18.26.2 and 19; §15.10, gamma reflection/duplication §5.5, digamma expansion §5.7 and asymptotics §5.11; the genuine LQC source is arXiv:1307.5222v2 as above. Previous original proof packets used explicitly: lqc-massless-original-undensitized-momentum-zero-rigging.md, lqc-massless-original-zero-momentum-threshold.md, lqc-massless-original-physical-clock-volume-scattering.md, and lqc-massless-original-log-volume-moments.md.
