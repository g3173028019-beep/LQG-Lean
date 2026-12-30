[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Two-time quantum volume inspections have a bounce-separation cusp

In the actual positive-frequency flat mLQC-I model of [1906.05315v1](https://arxiv.org/abs/1906.05315), fix γ>0 and extension β. At dimensionless scalar clocks t_j=√(12πG)φ_j, inspect whether the original volume N=|v|/4 lies below r_j M (each r_j>0), using the positive-gravity volume POVM and its specified Lüders successful update. Arbitrary finite lists are allowed. For any fixed capture threshold 0<τ<1 the number of orthogonal eigenpreparations whose probability of **all** inspections succeeding is >τ equals M C+o(M), where
```
 C(t_1,…,t_m;r_1,…,r_m) = (1/π)∫_R min_j r_j D(|s+t_j|) ds,
 D(t) = γ sinh(t)/(1+γ² cosh²t),     t≥0.
```
Only o(M) eigenvalues have nontrivial transition probabilities in [ε,1−ε]. The detectors need not commute, and this does not assert that joint *unbounded* volume moments exist. It is an operational geometry law independent of β to leading order, not an assumption of a classical probability space for the exact finite-M detectors. For two equal gates the curvature of C as a function of their separation has a sharp change at exactly the time between the two effective bounces.

## Positive-frequency frame and trace, without a simultaneous-in-time domain assumption

Let Q_t=U_t⁎J⁎E_(rM)J U_t for the actual positive isometry J and scalar evolution U_t f=e^(ikt)f. Its successful Kraus operator is K=Q_t^(1/2) for the specified instrument. The all-success effect is B_M=(K_m…K₁)⁎(K_m…K₁), a positive contraction of rank O(M), with 0≤B_M≤Q_1. Choose a smooth compact unit-norm g∈L²(R). For (ξ,s)∈R² on the true k>0 Hilbert space use
```
 p_(ξ,s)(k)=M^(−1/4) g((k−Mξ)/√M)e^(iks),    k>0.
 (M/(2π))∫_R² |p_(ξ,s)⟩⟨p_(ξ,s)| dξ ds=I .
```
This is an exact weak resolution: Fourier Plancherel in s and the change of centre Mξ in the g norm give the identity, without a threshold doubling. Norms are ≤1; for fixed ξ>0 they are ultimately one, for ξ<0 eventually zero. The [actual original-wavepacket limit](tr-uniform-scalar-clock.md) says that at time t, N/M concentrates in probability on ξ/[2D(|s+t|)], including escape to infinity at zero. For almost every (ξ,s), the state therefore obeys ‖(Q_j−b_j)p‖→0 with b_j=1_{0<ξ<2r_jD(|s+t_j|)}: the bound for Q_j follows from its positivity, contraction and the expectation of the **original** gate. This holds also for its square root by scalar functional calculus, because b_j∈{0,1}. Multiplying the finitely many contractions (or reversing them) shows B_M and B_M² on p both approximate ∏b_j. Thus their frame expectations converge to the intersection indicator. No uniform estimates over all centres were tacitly substituted here.

In fact ‖⟨p,Q_1p⟩−b_1‖_(L¹(dξds))→0: the integrals of the nonnegative functions converge, by [the one-gate trace theorem](tr-physical-volume-weyl.md), to 2π r₁ fγ, *exactly* the area of the region b₁=1. Apply min(⟨p,Q_1p⟩,b₁)≤b₁ and dominated convergence to derive this L¹ assertion directly. Since 0≤B_M²≤B_M≤Q₁, pointwise convergence and that L¹ control imply both trace integrals /M tend to C. In particular Tr(B_M−B_M²)=o(M), giving the threshold statement by the finite eigenvalue inequalities of the one-gate note. The argument also works for the explicitly different successful Kraus insertion Q_j (first original projective gate and then successful positive-gravity reprojection), since its limit on these frame vectors is the same bit. Arbitrarily disturbing instruments sharing the same effects are *not* covered.

## Equal thresholds: a closed analytic answer

Take r₁=r₂=1, separation U=|t₂−t₁|. Put B(z)=atan(γ cosh z), D=B′, B₀=atan γ, B∞=π/2, A=(1+γ²)/γ², z_B=asinh√A. Let I_s and I_c be respectively one same-side contribution and the contribution of paths crossing the conformal boundary between the two inspections. Then
```
 π C₂(U)=2 I_s + I_c,
 z₀=[acosh(cosh U+2A)−U]/2,
 I_s=B(z₀)−B₀ + B∞−B(z₀+U).
```
For U=0 the same formula is valid by continuity. For U≤2z_B,
```
                       I_c=2[B(U/2)−B₀] .
```
For U>2z_B, put z₁=[U−acosh(cosh U−2A)]/2; then
```
              I_c=2[B(z₁)−B₀+B(U−z₁)−B(U/2)] .
```
Indeed for 0≤z<w the sign of D(z)−D(w) is that of sinh z sinh w−A: the positive-denominator numerator is γ³(sinh w−sinh z)(sinh z sinh w−A). On the outer part of the overlap w=z+U the product crosses A once. On the middle half interval w=U−z it increases to sinh²(U/2), which first exceeds A at **U=2z_B**, the time separation of the two actual high-frequency bounces. This proves the formulas without locating any joint quantum eigenvectors by a classical ansatz.

The reordering is a genuine second-derivative kink, not an artifact of the inverse-cosh parametrization. Write h=U/2, δ=sinh²h−A, c=1+γ². For δ>0 subtract I_c from the analytic short-separation continuation 2[B(h)−B₀]. With x=sinh(h−z), the loss is exactly
```
 4γ³ cosh(h) ∫₀^√δ x(δ−x²) dx /
       [ √(1+x²) · (c+γ²sinh²z)·(c+γ²sinh²(U−z)) ] .
```
After v=x²/δ the product in the denominator is a smooth positive function of δ,v near onset: it equals c²+2cγ²[sinh²h+(1+2sinh²h)x²]+γ⁴(sinh²h−x²)². Thus the loss is δ² times a smooth factor tending to γ³ cosh(z_B)/(4c²). In terms of U, the full C₂ lies below the analytic continuation by
```
 [(1+2γ²)^(3/2)/(4πγ²(1+γ²))] (U−2z_B)² + O((U−2z_B)³)
```
on its right, and agrees on its left. In particular the leading counting curve is C¹ but not C² there; a finite quantum gate need not have a literal nonanalyticity at this clock.

## What temporal resolution changes

For a *nested* finite family of clocks exhausting a dense set of [0,U] including its endpoints, first take M→∞ at each finite set, *then* increase its size. In the coefficient above, continuity of D discards every path crossing its zero inside the interval. On the remaining same-side intervals D is unimodal and its minimum occurs at an endpoint. The limiting coefficient is exactly C_dense=2I_s/π. This is an iterated semiclassical/dense-sampling limit, not an exact continuum-monitoring or quantum-Zeno theorem.

For fixed γ at large U the original two inspections give C₂(U)∼4e^(−U/2)/(πγ), whereas the dense coefficient is ∼4e^(−U)/(πγ). Indeed z₀,z₁=O(e^(−U)), B(z_i)−B₀=O(e^(−2U)), and B∞−B(y)∼2e^(−y)/γ. Almost the entire long-separation leading two-gate capacity consists of trajectories whose excursion past both size thresholds went undetected between the observations. At short separation C₂(0)=fγ and its right slope is −1/[π√(1+γ²)]: for the even lobe D(|s|), total variation is 4D(z_B)=2/√(1+γ²), and translation of a piecewise smooth W^(1,1) function gives the one-sided L¹ slope. These are probabilities of a stated test in the reduced model, not a claim about a physical finite-time singularity.

The true spectral isometry, coherent-frame trace and the limiting capacities above are analytic. Native Lean 4.37.1 ThiemannMulticlockVolumeCapacity 65550f8e2e4e checks the actual branch inequality, complete central numerator/denominator and cleared critical coefficient. No full Mathlib/continuum replay.
