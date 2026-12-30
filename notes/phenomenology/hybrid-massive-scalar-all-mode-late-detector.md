[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual massive hybrid scalar complete late detector: fixed-mode resonance field plus finite pointwise redshift noise, with strong spatially averaged readout

Use the genuine massive effective hybrid scalar wave on the actual expanding quadratic-inflaton LQC tail (hybrid-massive-scalar-global-resonance.md), the exact high-frequency detuning/resonance crossover (hybrid-massive-scalar-resonant-crossover.md), and the actual single-mode physical flat-field and cycle curvature reading (hybrid-massive-scalar-cycle-physical-readout.md). Those results determine the growing scalar coefficient for each fixed mode and its suppressed high-k asymptotics, but do not license interchanging t→∞ with the entire infinite-mode sum in a point detector. Here construct a positive smooth time-window physical detector on the original compact scalar model, rigorously control every true mode, and determine its actual all-mode quantum limit. There is finite residual noise from modes whose physical momentum stays finite while their comoving label goes to infinity. Fixed smooth comoving spatial averaging removes this noise. This concerns the original effective linear scalar on the bona fide massive homogeneous solution and its quantized perturbations, not nonlinear background backreaction or a microscopic total-constraint state selection.

## 1. Source scalar field and genuine early-to-late two-scale bounds

Use original regular Mukhanov canonical v and physical flat-gauge matter perturbation Q=v/a, cosmic variable q=√a v=a^(3/2)Q. On the true expanding late massive end,
```
a(t)=a_inf t^(2/3)(1+O(t^-1)), H=2/(3t)+O(t^-2), ψ=mt+θ_inf,
q_k''(t) + [m²+k²/a²+4m sin(2ψ)/t+O(t^-2)] q_k(t)=0 .
```
Here primes in this note on q are physical cosmic derivatives, the O(t^-2) residual independent of k when k²/a² is kept exactly. This is the actual original hybrid scalar mass tail, not a WKB replacement of the mode equation. Fix a genuine finite-time normalized positive adiabatic high-k mode on the actual source, with its full exact propagation from that fixed slice. On the original scalar torus quantize using those normalized complex solutions q_k; arbitrary finite low-mode positive data do not enter ultraviolet asymptotics. Denote their genuine asymptotic growing mode amplitude by C_+(k), so for fixed k
```
Q_k(t) = a_inf^(-3/2) C_+(k) cos ψ + o(1).
```
This follows from the true real normalized pair q_+~t cosψ, q_-~t^-1 sinψ with Wronskian m. The prior actual matched theorem proves |C_+(k)|~C_* k^-6 with C_*=[15/√(2m)](2m a_inf²/3)^3 and true finite-time adiabatic preparation, hence the coefficients are square summable on the whole actual compact 3d mode lattice.

We will need actual **uniform** bounds, not this fixed-k statement alone. Write Λ=k²/(2m a_inf²), t_e=Λ², z=3Λ t^-1/3. For k sufficiently high the previous real detuned-tail theorem gives on the interval before t_e the exact WKB representation with oscillator frequency ω(t)=√(m²+k²/a²) and amplitudes bounded uniformly (indeed positive and negative amplitudes (1,0)+o(1) uniformly there in the rotating WKB frame as k→∞). Therefore
```
|q_k(t)| ≤ C ω(t)^(-1/2)              (late t≤t_e).
```
After t_e the actual averaging transform Y=(1+Q₀)Z is uniformly near the identity; the exact z-system is limiting Riccati-Bessel [−J−3D/z] plus E_k(z), with ||E_k||≤CΛ^-3 z²(1+z+z²). On 1≤z≤z_e=3Λ^(1/3) the limiting fundamental matrix and inverse are bounded and ∫||E||=O(Λ^-4/3), so Z and thus q amplitudes are uniformly bounded. On 0<z≤1 the actual fundamental transfer can be bounded through the limiting Volterra formula with bound C[z^-3 w³+ z³ w^-3] for 0<z≤w≤1. Multiply the backward integral equation from 1 by z³ and estimate the unknown z³|Z(z)|: the error term is bounded by
```
C Λ^-3 ∫_z^1 w² [w³ |Z(w)|] dw .
```
Indeed the ratio (z/w)^6 in the second term is ≤1. A backward Gronwall bound gives |Z(z)|≤C z^-3. Since z^-3=t/(3Λ)^3=O(t k^-6), this proves the actual uniform latter-half estimate
```
|q_k(t)| ≤ C (1+t k^-6)                (late t≥t_e).
```
The same reasoning applies to qdot with scale m, but only q is needed here. Combining the source scale factor a^(3/2)∼a_inf^(3/2) t with both bounds proves, for every sufficiently large t and high k, actual physical Q_k amplitude bounded by C(t^-1+k^-6) on the post-t_e sector and C a^-3/2 (m²+k²/a²)^−1/4 on the pre-t_e sector. Near t_e (t~const k^4), both bound q by a constant. Finite lower k modes carry their true fixed-mode estimates and do not affect these high-k bounds. This is the nonuniform late-time crossover t~k^6 of the actual original source made uniform enough for all-mode readouts.

## 2. True smooth phase-locked point detector

Let χ(s) be any fixed real nonnegative smooth compactly supported temporal window with
```
∫χ(s) ds=2,        ∫χ(s) exp(2ims) ds=0 .
```
For example convolve the centered interval indicator on one actual massive period 2π/m, normalized to integral 2, with a fixed smooth nonnegative compact unit-integral mollifier. Its Fourier moment at 2m remains zero. Consequently for every phase θ, ∫χ cos²(θ+ms)=1 and ∫χ cos(θ+ms)sin(θ+ms)=0. This is a specified smooth phase-locked physical field measurement, insensitive to phase position within the chosen time window; it is not a change of the perturbation equation.

On the actual comoving torus of volume V₀ use spatial real harmonics Y_(n,±)=√(2/V₀) cos/sin(k_n·x) with one positive representative per ± wavevector, and k=|k_n|=2π|n|/l₀. Distinct original real modes have independent oscillator annihilators b_(n,ε) in the chosen fixed physical reference Fock state. At late T define the genuine time-smoothed original physical field detector
```
D_T(x) = ∫ χ(s) cos[ψ(T)+ms] Q(T+s,x) ds .
```
For each real mode its complex coefficient is
```
d_(T,k) = ∫ χ(s) cos[ψ(T)+ms] q_k(T+s)/a(T+s)^(3/2) ds.
```
Thus the quantum D_T(x) is the usual real Segal field with one-particle coefficients d_(T,k)Y_(n,ε)(x) once their square summability is shown. At every fixed k,
```
d_(T,k) → a_inf^(-3/2) C_+(k)
```
by the exact fixed-mode real tail and the normalization of χ, with no division through the actual matter-clock turns of the homogeneous scalar.

For high k physically relativistic over the window k/a(T)≥1, this time smearing gives uniform arbitrary inverse momentum suppression. In detail the actual equation is q_k''+Ω_k² q_k=0 where on that bounded physical window Ω²=m²+k²/a(t)²+R(t), R=O(1/t) from the true massive source, smooth. For every fixed derivative order, its derivatives there are bounded by C_j(1+p²), p=k/a(T), with constants uniform for large T. This follows directly from the actual polar background ODE Rdot,θdot, H and the exact mass expression in trigonometric polar functions, positive ρ and the tail; repeated fixed ODE derivatives are bounded, and each derivative of a(T)/a(t) on a fixed bounded window is bounded by constants depending only on that order. For p≥1 and T sufficiently large, Ω²≥c p², and every fixed derivative of its reciprocal is also O(p^-2) by the quotient rule and those coefficient bounds. Write f_T(s)=χ(s)cos[ψ(T)+ms]/a(T+s)^(3/2). Then each fixed derivative of f_T is bounded by C_j a(T)^-3/2. Since f_T has compact support, twice integration by parts using the **actual** equation gives
```
∫ f_T q_k = − ∫ (f_T/Ω²)'' q_k .
```
Repeat N times. Each coefficient incurs another uniform p^-2 and remains smooth compact in the same window. For p≥1, k≥a(T) and hence (for large T) T+s<t_e=const·k^4, so the preceding true pre-t_e WKB amplitude bound gives |q_k|≤C p^-1/2 there. Consequently
```
|d_(T,k)| ≤ C_N a(T)^(-3/2) p^(-2N−1/2),     p≥1 .
```
Every fixed large T detector coefficient sequence is therefore square summable, including actual point x (real harmonic values bounded). This proves genuine self-adjoint Segal field realization, not just a symbolic time averaging of a pointwise distribution that did not exist. The smoothing in physical time supplies the legitimate point measurement.

## 3. Genuine high comoving-momentum asymptotics with fixed physical momentum

Now let T→∞, k/a(T) in a fixed annulus 0<δ≤p≤P<∞. Then k→∞ like a(T)∼T^(2/3), so T≪t_e∼k^4; the exact previously proved early-to-detuned WKB amplitudes stay (1,0)+o(1) uniformly on this whole physical momentum annulus. On the compact s window the true Ω and baseline ω converge to ω_p=√(m²+p²), and a(T+s)/a(T)→1 uniformly. More precisely the positive baseline phase Θ_k(T+s)−Θ_k(T) converges uniformly to ω_p s because a(T+s)/a(T)→1; the actual adiabatic amplitudes are close to one and zero from the original nonstationary transport estimate. Thus for some real accumulated phase ξ_(T,k) independent of s,
```
d_(T,k) =
 a(T)^(-3/2) exp(i ξ_(T,k))/sqrt(2ω_p)
        F_{ϑ_T}(ω_p) + o(a(T)^(-3/2)),
F_ϑ(ω)=∫ χ(s) cos(ϑ+ms) exp(−iω s) ds,
ϑ_T=ψ(T) mod 2π .
```
The error is uniform on every fixed positive physical momentum annulus. This uses the actual dynamics long before that mode's resonant epoch, not an assumed adiabatic state independently reset at T. Note the genuine incoming high-k preparation has negligible negative-frequency component up to this region, by the exact previous WKB theorem. The accumulated phase has no effect on the contribution to covariance.

Because the original sine/cos dual harmonic values have sum of squares 2/V₀ and identical d_(T,k), the one-particle norm contribution at any fixed x is the full nonzero integer lattice sum with factor 1/V₀. On any such annulus k/a(T)∈[δ,P], for a phase subsequence ϑ_T→ϑ, the actual Riemann sum with physical mesh 2π/(l₀ a(T)) gives
```
Σ_(δ≤k/a(T)≤P, real modes) |Y_(n,ε)(x) d_(T,k)|²
 → ∫_{δ≤|p|≤P} (d³p/(2π)³) |F_ϑ(√(m²+p²))|²/(2√(m²+p²)).
```
The uniform squared error is o(a(T)^−3) over O(a(T)^3) lattice modes and hence sums to o(1). This is a real lattice limit on the original compact torus as physical momentum mesh shrinks, not a substitution of a noncompact Fock representation.

## 4. Control of all remaining modes and exact residual point noise

Let v_T(x) be the true one-particle vector with coefficients Y d_(T,k) (complex conjugation convention for the Segal field does not matter for the following norms). Let v_∞(x) have coefficients a_inf^−3/2 Y C_+(k), which is square summable because C_+=O(k^-6) at high k. We compare all of their modes:

* Any fixed finite frequency set converges componentwise and in norm to the genuine v_∞. For K<k≲T^(1/4), use the uniform actual post-t_e bound |d_(T,k)|≤C(T^-1+k^-6) from §1 (the finite-window transition t~t_e also has q bounded, so the same estimate with a fixed threshold factor holds). Its total squared contribution is bounded by C T^-2·T^(3/4)+C Σ_(k>K) k^-12≤ C T^-5/4+C K^-9, using the actual 3d lattice count. This covers the very late resonant tail and its crossover, including modes just becoming resonant t~k^6.
* For k above that threshold but p=k/a(T)≤δ, the true pre-t_e WKB (or bounded transition) yields |d|≤C a(T)^-3/2, since ω≥m. The total contribution to squared norm is at most C δ³+o(1). No uniform expansion of the mode's phase at p→0 is needed.
* On δ≤p≤P use the exact original Riemann annulus calculation of §3.
* For p>P≥1 use the integrated exact high-frequency bound §2; squared sum is bounded by C_N P^(2−4N), uniformly for large T, using lattice counting and weight a(T)^-3. Taking N≥1 controls the full ultraviolet tail. The limiting Fourier moment F_ϑ obeys the analogous rapid frequency decay uniformly in ϑ by smooth compact χ.

It follows by first large T in a fixed phase subsequence, then K,P→∞ and δ↓0, that
```
||v_T(x)||² → ||v_∞(x)||² + Noise(ϑ),
Noise(ϑ)=∫_R³ (d³p/(2π)³)
                 |F_ϑ(√(m²+|p|²))|²/(2√(m²+|p|²)).
```
This integral is finite and strictly positive for every ϑ: the Fourier transform of the nonzero compact smooth function χ(s)cos(ϑ+ms) is entire and cannot vanish identically on the continuum of positive frequencies ω≥m. The squared transform integral with positive radial measure is then nonzero. Its value is continuous in the phase by dominated rapid-decay bounds, so it is even bounded away from zero over the compact phase circle. Thus the actual pointwise detector has an unavoidable residual finite noise under this specified time-window measurement on the physical evolving reference vacuum, independent of the arbitrary accumulated phases of the high-k modes.

Moreover v_T converges weakly to v_∞ in the full original one-particle Hilbert space: modewise convergence on every finite set and the uniform norm bounds just proved suffice by density. Hence along every phase subsequence
```
||v_T−v_∞||² → Noise(ϑ)>0.
```
There is no strong pointwise detector limit to the pure fixed-mode growing field, despite its square-summable actual growing coefficients. The excess arises from physically finite momentum modes whose comoving labels tend to infinity as a(T) grows and which have not yet reached the original massive resonance. It is not added external noise, a stochastic forcing, or the discarded decaying solution of any fixed mode.

## 5. Full quantum readout and the contrasting genuinely spatially smeared limit

In the regular original Fock representation write Φ(v)=a(v)+a†(v) for the real linear Segal field, with vacuum variance ||v||². The actual detector is Φ(v_T(x)), and the genuine limiting massive resonant field is Φ(v_∞(x)) (already square summable on the original torus). For every fixed real λ, along a phase subsequence,
```
exp(iλ Φ(v_T(x)))  —weak operator→
       exp(−λ² Noise(ϑ)/2) exp(iλ Φ(v_∞(x))) .
```
This follows from the exact normal-ordered Weyl matrix elements on exponential vectors: their dependence on inner products of v_T with each fixed one-particle vector converges by weak one-particle convergence, while the vacuum Gaussian factor exp(−λ²||v_T||²/2) picks up precisely the displayed residual variance. Exponential vectors have dense span and the Weyls are uniformly bounded in norm, extending the limit to all matrix elements. The right scalar factor is strictly less than one for λ≠0, confirming this is not a unitary strong limit. Consequently for every normal state in the fixed reference Fock representation, the actual point detector probability laws along that phase subsequence converge to the convolution of the true resonant A-field law with a centered Gaussian of variance Noise(ϑ) (the weak operator limit gives characteristic functions also against trace-class states by finite-rank approximation). The vacuum is a special case, and its variance decomposes as above. This noise law is derived within the original physical linear evolution and exact time-window measurement, not a claim of a nonlinear stochastic background or universal state-independent stress.

By contrast take any fixed smooth real **comoving spatial** test F(x) on the original torus and the same temporal detector. Its one-particle coefficients are multiplied by the rapidly decreasing original Fourier test coefficients ∫F Y. Uniformly for large T each |d_(T,k)| is bounded by a constant independent of k by §§1–2, with the genuine finite low modes bounded separately. Then dominated square summation gives
```
v_T(F) → v_∞(F) in the full original one-particle norm.
```
The Weyl detector converges strongly to the genuine resonant phase-locked field of §1 smeared with F, with no residual Gaussian noise. This resolves the all-mode counterpart of the preceding physical finite-harmonic cycle readout: a fixed ordinary spatially smooth detector preserves the exact true growing physical quadrature, but a pointlike detector with only finite physical time resolution sees also the redshift noise. Both are genuine operational limits of the same actual source, not contradictory state definitions.

## Scope

The actual massive scalar effective wave has a rigorously defined all-mode time-window physical field measurement and sharp distinction between large-time fixed-mode/spatially averaged and pointwise limits, retaining the true detuning/resonance crossover and ordinary original high-frequency initial data. The residual-noise integral is explicitly fixed by the finite time-resolution detector and genuine high-comoving/finite-physical-frequency modes; no noncompact Fock unitarity claim or microscopic signed-constraint zero measure or complete backreaction is inferred. Lean verifies the true rotating amplitude power rescalings, phase normalization, finite cutoff sector powers, spectral norm decomposition and Gaussian variance algebra; all-mode asymptotic bounds and physical Fock limits are analytical.
