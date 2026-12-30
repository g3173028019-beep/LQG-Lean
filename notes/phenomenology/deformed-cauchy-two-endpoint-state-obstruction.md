[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual Ω-LQC Cauchy transfer: no state is normal on both conventional Fock endpoints, even arbitrary mixed and non-Gaussian states

The actual regular physical scalar/tensor modes of the original deformed-algebra theory on a compact three-torus have been propagated across the genuine massive effective Ω<0 interval. For every high real mode, normalize input/output canonical quadratures using the independent true Lorentzian reference vacua on fixed regular slices. The prior true massive turning calculation gives |β_k|~C exp(k S), where S=∫_(Ω<0)√(-Ω)dη>0 and C>0 is the actual simple/cubic prefactor. This already excludes standard Shale implementability of the Cauchy map. Here prove a stronger state-space consequence directly for arbitrary states, without assuming Gaussian input, finite total particle number, finite energy, modal independence, or unitary implementability. The result concerns the actual source finite-mode Cauchy rules jointly, not any alternative Euclidean boundary prescription.

## 1. Actual mode transfer and vacuum projections

For a genuine real spatial harmonic (one can use real cos/sin modes avoiding reality double-counting), write q,p for the actual input physical canonically normalized quadratures, [q,p]=i; their ordinary endpoint vacuum is the standard oscillator. The original complete scalar or tensor mode transfer is a real symplectic matrix T_k with det T_k=1. In the chosen positive-frequency quadratures its singular values are exp(±r_k), where sinh r_k=|β_k|. This follows directly from the real oscillator form α a+β a† and |α|²−|β|²=1, or from the trace T^T T=2(1+2|β|²). Hence r_k=kS+O(1). Two ordinary rotations in the real canonical plane reduce T_k to D=diag(σ,σ^-1), σ=e^r≥1; these rotations preserve the ordinary oscillator vacuum.

Let P_k be the rank-one incoming vacuum projection of this real mode, tensored with the identity on other modes. Let Q_k be the local outgoing ordinary vacuum projection pulled back to the same incoming oscillator algebra via its actual finite-mode Cauchy transfer. Neither construction requires a globally bounded Cauchy map on a continuum space: all finite sets of Fourier modes are actual independently evolved systems. Each finite oscillator algebra has its usual finite-mode Schrödinger representation and the pullback of the corresponding rank-one spectral projection is explicitly the squeezed-vacuum projector. The finite-mode normalized vacuum overlap is
```
c_k=||P_k Q_k|| = (cosh r_k)^(-1/2).
```
Indeed in a coordinate in which rotations have been removed the ground wavefunctions are π^-1/4 exp(-q²/2) and σ^-1/2 π^-1/4 exp(-q²/(2σ²)), with squared Gaussian overlap 2σ/(1+σ²)=1/cosh r_k. This formula gives the same value regardless of squeeze-axis convention.

For any two rank-one mode projectors P,Q (tensored with identity if other modes exist), their sum has maximum eigenvalue 1+||PQ||. To see this in their two-dimensional span, choose phases so overlap c∈[0,1]; the two unit vectors have coordinates (1,0),(c,√(1−c²)). The characteristic polynomial for P+Q is (λ−1−c)(λ−1+c), and its action on the orthogonal complement is zero. Thus every mode state, arbitrary density matrix and entangled with any other modes, obeys the exact finite expectation inequality
```
ω(P_k)+ω(Q_k) ≤ 1+c_k,   c_k ~ C^(-1/2) exp(−k S/2).
```

## 2. No simultaneous Fock-normal state at both ends

The finite-mode description can be made precise on the inductive quasi-local algebra of finite-mode Weyl algebras (or their finite-mode bounded oscillator closures). The source defines a symplectic evolution separately on every finite set, consistent as the finite sets increase. This defines the comparison of state restrictions even when the explosive all-mode map is not defined on the usual continuum test-function spaces. If a state admits a normal density operator with respect to the true input reference Fock space, then ω(P_k)→1 along any sequence of distinct modes tending to infinite spatial momentum. In fact P_k→I strongly on that Fock space: on every finite-mode finite-particle vector it eventually acts exactly as the identity, such vectors are dense, and ||P_k||≤1. Trace-class normality implies convergence of its expectations to 1. This requires no moment assumption and applies equally to mixed or highly entangled states.

If the same physical source-evolved state admits a normal density operator on the independently defined output Fock space, its corresponding outgoing mode-vacuum probabilities likewise tend to 1. For a state obeying the actual finite-mode Cauchy comparison, these are exactly ω(Q_k). Equality of finite-mode Weyl expectations implies the claimed projection expectations because each finite-mode restriction from a normal Fock state is normal in its Schrödinger representation, and bounded observables are recovered by its weakly dense Weyl algebra. But the finite inequality above gives limsup [ω(P_k)+ω(Q_k)]≤1, contradicting a simultaneous limit of 2. In fact input normality alone forces the output probability of its conventional single-mode vacuum to tend to zero, by the same inequality.

This proves a source-state obstruction stronger than 'the chosen input vacuum creates infinitely many particles': no physical state, pure or mixed, Gaussian or not, can satisfy the exact source Cauchy propagation on every finite mode and remain normal in both actual conventional endpoint Fock spaces. Finite particle expectation or ordinary finite energy is not being used as a surrogate for normality. Nor does a cross-mode correlated state rescue this statement. A finite ultraviolet cutoff can of course carry an ordinary unitary but cannot have such a simultaneous continuum-normal limit.

## 3. Sharp source-state-independent endpoint energy price

For completeness, within states having finite second moments per mode, let M be the real symmetric matrix of symmetrized raw moments of q,p, including the means. It is positive and det M≥1/4 (the centered covariance obeys uncertainty and adding the positive rank-one mean tensor cannot reduce its determinant). In input/output normalized oscillator units, the two exact number expectations are
```
N_in=(tr M−1)/2,
N_out=(tr T M T^T−1)/2.
```
Remove the harmless endpoint rotations and use coordinates T=D. Then
```
N_in+N_out=[(1+σ²) M_11+(1+σ^-2) M_22−2]/2
 ≥ sqrt[(1+σ²)(1+σ^-2)]/2−1
 = cosh r−1.
```
The inequality follows from weighted arithmetic–geometric means and M_11 M_22≥det M≥1/4. It is sharp, including over arbitrary non-Gaussian and correlated states, because the centered pure minimum-uncertainty squeezed oscillator with M=diag(σ^-1,σ)/2 attains it. It gives N_in=N_out=(cosh r−1)/2. Consequently the minimal possible larger endpoint number also equals (cosh r−1)/2, attained by the midpoint squeezed state. This explicit optimum distributes the actual transfer's cost evenly between ends; no other input tailoring makes both conventional endpoints inexpensive.

For real high modes of the actual massive Ω-LQC transfer we have
```
min (N_in+N_out) ~ C exp(kS),
min max(N_in,N_out) ~ (C/2) exp(kS).
```
The finite-cutoff optimal total number sum is achieved by independent midpoint squeezes; correlations cannot improve the separate mode lower bounds, since each true reduced mode obeys its own uncertainty principle. For actual weighted endpoint energy with positive asymptotic frequency proportional to k, the sum also diverges exponentially (a factor k only worsens the bound). The unweighted statement suffices to rule out finite-energy normal states at both ends, while section 2 gave the stronger normality obstruction even without energy assumptions.

## Scope

This is the actual Cauchy propagation of the original physical scalar/tensor variables, including genuine cubic massive signature crossings. The state-independent statement is about the independently fixed conventional Lorentzian endpoint Fock structures and their true source finite-mode matching. It does not prohibit selecting an inequivalent output representation transported from the input, or a separate elliptic boundary law (indeed those were constructed separately with their explicit physical costs). But no re-preparation of the initial state, including arbitrary non-Gaussian entanglement, restores ordinary Fock normality on both endpoints while keeping this source Cauchy rule. Lean checks the exact normalized eigenvalue, oscillator overlap, covariance minimizer and projector characteristic polynomial algebra. The analytic positivity, CCR representation, strong convergence, and state-normality proof are in this note.
