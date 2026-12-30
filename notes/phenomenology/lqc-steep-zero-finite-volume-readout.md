[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual fixed steep LQC zero shell: controlled finite-volume conditional detector and logarithmic-volume distribution

Use the true steep a>c fixed-domain uncalibrated raw zero sector of the original negative-exponential coupled LQC constraint. Its positive spectral filters on the genuine dense compact odd probes converge on each fixed finite scalar-clock interval to the actual even matched Hilbert-transform wave (lqc-steep-fixed-domain-ordinary-spectral-wave-synthesis.md). The actual weak inverse-energy propagation of this wave gives explicit past comparison in genuine K=ell²(n^-1) (lqc-steep-null-rigging-actual-matched-wavefunctional.md). Here convert these source estimates into a quantitative physical finite-volume readout error without equating a finite scalar-clock conditional norm with the positive half-derivative raw physical Gram.

## 1. True zero wave and normalized logarithmic detector

Take a nonzero admissible compact odd source with sufficient polynomial moments, in the already proved dense fixed-domain subclass, and write F=ℋG/π for its true even asymptotic profile (the overall factor is immaterial to conditional probabilities). It has weighted H^m_M norm finite for the chosen M≥3 and sufficiently large m, and nonzero L² norm. Let u(t)=U_F(t) be the true original coupled weak zero wave. For t=−T, y=log n−cT, choose fixed 0<δ<min(c,a−c) and the true cutoff approximation from the earlier proof,
```
u_app(−T,n)=χ((log n−cT)/T) F(log n−cT),
||u(−T)−u_app(−T)||_K ≤ C_F T^(1−M).
```
This is the actual weak inverse-energy estimate, exploiting the original lattice coefficients and genuine potential rather than replacing the wave at every finite clock by a free logarithmic translation.

Embed original K isometrically into L²(R,dy) using cells [y_n,y_(n+1)), y_n=log n−cT, lengths l_n=log(1+1/n):
```
(I_T u)(y)=u_n /(√(n l_n)) on cell n, zero for y<−cT.
```
Then ||I_T u||²=∑ |u_n|²/n exactly. This embedding is only a device to compare continuous logarithmic volume distributions; every actual volume outcome and its probability remain those of the original lattice projector.

On support of the smooth cutoff f_T(y)=χ(y/T)F(y), and on its immediately adjacent mesh cells, n≥C exp[(c−δ)T] for large T. Hence the mesh size is O(exp[−(c−δ)T]) and |(n l_n)^−1/2−1|≤C/n. The latter follows from elementary log expansion. The discrepancy between the step function f_T(y_n) and f_T(y) on each cell satisfies ∫_cell |f_T(y_n)−f_T(y)|²dy≤l_n²∫_cell |f_T'(y)|²dy by the fundamental theorem and Cauchy–Schwarz. Summing over the relevant cells, with derivative norm bounded by C||F||_H¹, gives exponential sampling error in L²; the physical weight factor discrepancy is likewise exponentially small by the bound on n and the elementary step norm estimate. Contributions outside cutoff cells vanish identically. The weighted F tail omitted by χ is O(T^-M) in L². Together with the actual weak estimate this gives
```
||I_T u(−T)−F||_L² ≤ e_T,
e_T=C_F[T^(1−M)+exp(−γT)],  γ>0.
```
Here all constants are for the fixed source, cutoff and true background, independent of T. In particular the original scalar-clock conditional norm tends to ||F||, not the raw physical half-derivative norm.

For e_T<||F|| the true wave is nonzero on the slice. Its actual probability for volume n, conditional on that clock slice, is p_n(T)=|u_n(−T)|²/[n ||u(−T)||²_K]. Spread this probability uniformly over its logarithmic cell, obtaining the density |I_T u|²/||u||². The elementary normalized-vector estimate ||u/||u||−v/||v||||≤2||u−v||/||v||, followed by Cauchy–Schwarz on the difference of their squared densities, proves the sharp controlled comparison in total variation:
```
d_TV(p_T(y)dy, |F(y)|²dy/||F||²) ≤ 2e_T/||F||.
```
The comparison is for a fixed actual physical zero probe; it is not a universal bounded observable norm estimate on its entire raw half-derivative completion. Nevertheless it controls **every** bounded logarithmic detector at once on that state, not just one chosen finite volume or one moment.

## 2. Finite original-volume cutoff and necessary scale

Let P_N project onto original lattice volumes 1≤n≤N. Its exact discarded conditional mass is
```
d_N(T)=||(1−P_N)u(−T)||²_K / ||u(−T)||²_K.
```
By the genuine cell embedding this is exactly the integral of p_T over y≥log(N+1)−cT. Therefore
```
|d_N(T) − ||F||^-2 ∫_(log(N+1)−cT)^∞ |F(y)|²dy|
 ≤ 2e_T/||F||.
```
In particular for N≥exp(cT+L), L≥0, the actual physical missing mass obeys
```
d_N(T) ≤ [||F||_(0,M)²/||F||²](1+L²)^−M + 2e_T/||F||.
```
This gives an explicit finite-volume error budget in terms of a fixed physical input's true asymptotic profile and proven weak propagation error. To compare the normalized complete geometric state and its truncated normalized detector vector, use the exact rank-one pure-state overlap: if P_Nu≠0 their overlap squared is 1−d_N(T), so their trace distance is exactly sqrt(d_N(T)). Thus all bounded normalized geometric effects on the original K conditional slice differ in probability by at most sqrt(d_N(T)); for effects diagonal in the actual volume basis the sharper total-variation error is d_N(T). These statements need no bounded-momentum assumption. The discarded tail bound controls the actual finite-volume detector, not the norm of an approximate asymptotic free packet alone.

Conversely, if a sequence of finite detectors grows so slowly that log(N(T)+1)−cT→−∞, its retained conditional mass tends to zero. If log(N(T)+1)−cT→L finite, the retained mass tends to the exact profile cumulative probability ∫_-∞^L |F|²/||F||². The physical volume scale in the true past zero wave is therefore exponentially moving, n≈exp(cT) multiplied by the genuine profile distribution. A fixed original volume detector would miss almost all conditional geometric probability in that asymptotic past, even though each finite-clock physical conditional vector is in K.

## 3. Compatibility with the actual positive spectral-filter preparation

For the same original compact odd probe the established positive raw spectral-filter theorem gives local strong L²(I;K) convergence to U_F, including arbitrary compact clock windows I. Choose I=[−T−Δ,−T+Δ], Δ fixed, and condition with any bounded nonnegative clock-window weight. On this fixed interval the true local vector convergence implies convergence of the normalized conditional detector probabilities (use the same normalized-vector and squared-density bounds in L²(I;K)), whenever the limiting weighted norm is nonzero. Moreover the moving log-cell estimate now uses y=log n+ct and holds uniformly for t∈I at sufficiently large T by the stated tail estimates. One may first remove the genuine spectral filter at fixed T and then take T or N large; no unproved uniform spectral r,T joint limit is needed. This ties the finite-volume error directly to the actual fixed-domain raw positive spectral preparation and its physical wave, not to an alternative free null state.

## Scope

The result gives quantitative controlled finite-volume conditional geometric detector probabilities and arbitrary bounded-effect approximation for the actual steep fixed-domain zero wave on its established dense probe class. It does not assert every completed half-derivative physical state has such weighted profile regularity, use conditional slice normalization as the raw physical Hilbert norm, or solve the critical/shallow domain by analogy. Lean checks exact physical log-cell weight and conditional/truncation algebra, with true weak-source estimate from the prior proof plus analytic mesh, total-variation and projection-distance arguments above.
