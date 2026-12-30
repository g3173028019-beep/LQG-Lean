[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A self-adjoint volume moment at each clock, but not a common two-clock domain

**What is being quantized?** Let Jβ:L²(k>0,dk)→ℓ²(n≥1) be the isometric embedding of the positive physical sector into genuine geometric volumes |ν|=4n with fixed γ, β. Let Uτf(k)=e^(iτk)f(k). The physical volume measurement at a chosen clock is the positive operator-valued measure (POVM) Uτ*Jβ*1_D JβUτ on volume outcomes D. For each a>0 its positive moment form is
```
 Q_{a,τ}(f)=Σₙ (4n)^a |(Jβ Uτ f)ₙ|² .
```
No assertion that the compressed POVM is projection-valued, and no interchange of two incompatible unbounded readings. The [two-clock theorem](tr-volume-domain-escape.md) means that Dom Q_{a,τ} and Dom Q_{b,s} intersect only in zero whenever τ≠s and a,b>0. This alone does *not* prove density, which is needed to define a bona fide self-adjoint form operator at one chosen instant.

## 1. Explicit dense set with controlled volume moments on any one slice
Write N=Nβ=√(2k/sinh πk)/|T|>0 for the actual positive-real calibration, T=−sinβ/cosh(wk)−i cosβ/sinh(wk), w=π/2. In particular N(k)∼√k at +∞ for *every* β. Fix t>0 and prepare continuum packets
```
 F_P(k)=S(k)e^(−t k²)P(k²),    S(k)=k sinh(wk)cosh(wk)/N(k),
```
with an arbitrary complex polynomial P. These are positive-frequency states; the positive weight S is locally integrable at 0, behaving as O(k) in a nonvertical extension and O(k²) in the vertical one. Its exponential growth at ∞ is dominated by the Gaussian. No continuation of N or its modulus through zero is used.

Let p=1/γ, D(z)=(1−z)²+p²(1+z)², v(z)=arsinh[p(1+z)/(1−z)], d_z=√D(z)/[p(1+z)]. By the true fixed-row generator and its two order components, the actual positive lattice generating function Σ√n (JβF_P)ₙz^(n−1) is
```
 −p H_P(v(z))/[(1−z)√D(z)],
 H_P(v)=∫_ℝ e^(−ikv) Eβ(k) e^(−t k²)P(k²) dk,
 Eβ(k)=−sinβ k sinh(wk)−i cosβ k cosh(wk).
```
This is obtained by substituting F_P N T on the positive ray and its reflected coefficient on the negative ray. P is *not* conjugated. Both half-line integrals combine because Eβ(−k)=conj(Eβ(k)). The original geometric series/interchange for |z| small is bounded by the polynomial times Gaussian and e^(C|k|); the analytic identity extends to the disk. H_P is a finite linear combination of derivatives of the ordinary Gaussians exp[−(v±iw)²/(4t)]. Consequently H_P decays faster than e^(−b Re v) for any fixed b as Re v→+∞ with bounded Im v, along with every fixed derivative. At z=1 this makes the entire GR contribution flat to every fixed algebraic order, even when β is nonvertical. At z=−1 there is no singularity.

At the two de Sitter walls write v=±iw+artanh(d_z) with the real-in-disk continuation; indeed E=e^(−v)→∓i and E²=(d_z−1)/(d_z+1). The local square-root coordinate d_z changes sign across that wall. For h≥0,
```
 H_P^(2h)(±iw)=−2(−1)^h [sinβ ± i cosβ] · M_h(F_P),
 M_h(F)=∫₀∞ F(k) N(k) k^(2h) dk .
```
The two constants never vanish. This equality comes from summing Eβ(k)e^(±wk)+Eβ(−k)e^(∓wk) before integrating; a delicate absolute-value analytic continuation has not been assumed. If M₀ through M_{r−1} vanish, division by the root leaves an analytic-in-z part plus O((1−z/z_wall)^(r−1/2)) at both walls. The coefficient estimate in [the finite-tape derivation](tr-finite-tape-domains.md), with arbitrary-order flat remainder instead of any GR endpoint term, gives (JβF_P)ₙ=O(n^(−r−1)). Therefore every a<2r+1 has Q_{a,0}(F_P)<∞. A time translate gives the same construction at any chosen instant.

**Why imposing these r moment cancellations costs no Hilbert-space density.** If h∈L² is perpendicular to every polynomial packet satisfying the finite list, elementary finite-dimensional factorization through P↦(M₀,…,M_{r−1}) gives constants c_j with
```
 ∫₀∞ [conj(h(k))−N(k)Σ_{j<r}c_j k^(2j)] S(k)e^(−t k²)P(k²) dk=0
```
for every polynomial (factor through its image if the moments are dependent). The bracket times S e^(−t k²) defines an L¹ density η with a finite e^(ε k²) moment for each 0<ε<t, by Cauchy–Schwarz, N∼√k and the Gaussian. It annihilates all powers of k². Its Laplace transform ∫η(k)e^(−z k²)dk is holomorphic for Re z>−t; every derivative vanishes at 0. By the identity theorem it vanishes on the imaginary axis. Fourier uniqueness for the finite measure pushed forward under k↦k² gives η=0 a.e.; S never vanishes on k>0. Since N(k) times a nonzero polynomial in k² is not square integrable at ∞, all representing coefficients must vanish and h=0. This proves density of the **actual** good packets at each fixed a. There is no claim of density of their intersection over different clocks.

## 2. Compact point-clock form operators; calibration versus probability
Let W_a be diagonal multiplication by (4n)^(a/2). W_a is closed and JβUτ is bounded/isometric. Thus W_aJβUτ is closed on its dense domain just proved, and Q_{a,τ}=‖W_aJβUτ⋅‖² is a densely defined closed positive form. Its unique associated positive self-adjoint operator is (W_aJβUτ)*(W_aJβUτ), unitarily conjugate across clocks. This is an operator representing the **moment quadratic form**, not a replacement of the physical POVM with its own spectral measurement. For example a physical POVM can assign positive probability to a single bare label even when this label is below the first-moment operator's spectrum.

These form operators have compact resolvent: on the unit form-norm ball the squared-norm tail beyond n=M is uniformly ≤[4(M+1)]^(−a), and the first M geometric coordinates have finite dimension. The isometric range is closed, so the form embedding into the physical Hilbert space is compact. Each operator has only discrete eigenvalues of finite multiplicity tending to ∞. Its j-th eigenvalue is strictly greater than (4j)^a: constrain each trial state to be orthogonal to the first j−1 geometric coordinates after embedding (at most j−1 independent conditions). Its physical probability at j is at most p_j=‖Π⁺e_j‖²<1, by the strict finite-tape projection proof. Therefore its form is ≥(4j)^a+[(4(j+1))^a−(4j)^a](1−p_j); apply the min–max characterization. This bound is not an identification of individual eigenvectors with bare geometric sites.

**A numerical scale with exact bounds, γ=1, β=π/2, a=1.** The compressed physical geometric projectors give Pr(n>1)≥1/4, Pr(n>2)≥(13−3√17)/32, at every clock for any state. The mean is 4 times the sum of all tail probabilities, so the ground eigenvalue λ₁ satisfies
```
 (53−3√17)/8 ≤ λ₁ ≤ 434646031/74317824
        ≈ 5.0788354 (lower),    5.8484763 (upper).
```
For the upper bound use the actual ψ+ of [the two-site note](tr-two-site-power-tails.md) as a variational test. It has p₁=25/42 and p₂=121/336. The exact central-binomial rows give Σ_{n=1}^{11} n pₙ=5353055/3670016. At m=⌊(n+2)/2⌋≥7, both parity multipliers of Hₘ are at most 6/(2m−3)≤4/m in absolute value, and |Hₘ|²≤1/(3m+1)<1/(3m). For the latter start at m=0 and use the exact squared update [(2m+1)/(2m+2)]²: the slack in (2m+2)²(3m+1)−(2m+1)²(3m+4) is exactly m≥0. Consequently n pₙ≤8/(63m³) for each parity. Two n per m and the elementary integral test give a total remaining mean of n at most 2/567. This yields the stated rational upper bound, not a truncated-matrix eigenspectrum or an unjustified full-space upper estimate.

## 3. Finite clock resolution: even cutoff-dependent preparations cannot keep the readout bounded
Let μ be *any* clock probability law on ℝ not concentrated at one instant (two distinct clock atoms of positive weight suffice). Consider the actual bounded, clipped readout
```
 M_L(τ,f)=Σ min((4n)^a,L) |(JβUτ f)ₙ|²,        ‖f‖=1.
```
This is a continuous bounded function of τ for each f, hence measurable. For each nonzero f the limiting Q_{a,τ}(f) can be finite at at most one instant, so the average ∫M_L dμ→∞. The statement is in fact **uniform over all normalized states**:
```
 lim_{L→∞} inf_{‖f‖=1} ∫M_L(τ,f) dμ(τ)=+∞ .
```
Proof by contradiction: choose L_j→∞ and unit f_j with bounded averaged readout. Fatou applied in τ to the nonnegative functions M_{L_j}(τ,f_j) gives at least one clock τ₀ and an infinite subsequence on which the actual clipped readouts there remain bounded, say by C. At τ₀ the tail n>M of the embedded f_j has probability ≤C/min((4(M+1))^a,L_j). Hence these unit vectors are norm-precompact along that subsequence (choose M then j; the finitely many early j cost nothing). Extract f_j→f strongly in the physical Hilbert space, ‖f‖=1. At every clock and fixed cutoff K, M_K(τ,f_j)→M_K(τ,f), bounded by K. Integrating, then letting K↑∞ and using L_j≥K eventually, gives ∫Q_{a,τ}(f)dμ≤C' <∞. The two-clock theorem contradicts this because μ is not a point mass. This excludes evasion by a state changing with detector saturation. It is not a lower growth *rate*, nor a statement about analytic smearing of arbitrary amplitudes in Hilbert space; it concerns positive clock averaging of measured moments.

All functional-analytic and spectral implications above are written analytic proofs, not fresh full kernel verifications. Earlier receipts check only identified algebraic pieces or the exact finite-volume projectors. No claim about the unreduced full LQG volume or all cosmological prescriptions.

Stock Lean ThiemannPhysicalVolumeFormBounds (60cdc71377a80f0716a9e464bf34ac62eb7a07bf063d1a434b50044762fe01af) additionally checks the common two-wall Gaussian moment, elementary binomial inequality update, exact rational finite trial sum, upper rational arithmetic and finite-detector lower bound; only standard logical axioms, no full analytic kernel replay.
