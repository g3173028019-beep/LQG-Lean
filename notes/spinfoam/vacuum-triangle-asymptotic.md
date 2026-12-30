[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact order and constant of the physical triangle tail
For fixed real γ in the vacuum diagonal MELON and any single three-edge equal-spin cycle, with all other labels zero, A△(n) ~ Cγ/(n+1)², with a finite strictly positive constant. Consequently the undamped tail satisfies Σ_{n>K}A△(n)~Cγ/K and Z△′(q)~3 Cγ log[1/(1−q)] for per-edge damping q^n. This computes an actually sewn infinite sector, not the simultaneous six-spin asymptotic. Analytic theorem, not fully kernel-verified. Keep the project Haar normalization in the exterior multiplier; below use standard H³ curvature −1 and probability Hopf measure.

**Uniform integrability at the sharp scale.** For three nonnegative translated-cell operators S_i,S_j,S_k factor the cubic trace into the trace of (√S_i √S_j)(√S_j √S_k)(√S_k √S_i). The first two factors have Hilbert–Schmidt norms bounded by C (m_i m_j)^½ φ(r_ij) and C (m_j m_k)^½ φ(r_jk). In fact the square is Tr(S_i S_j), the integral on the two fixed-radius cells of ||T(x_i,x_j)||HS² times their weights. Its short-distance singularity r⁻² is integrable in dimension 3, and its coarse envelope at infinity is φ(r_ij)²; cell suprema of φ are comparable. The last factor has operation norm ≤C√(m_k m_i)/d by the actual local kernel estimate. Take Schatten (2,2,∞) and then the geometric mean of the three choices of the operation-norm factor. This gives
```
d |Tr(S_i S_j S_k)| ≤ C m_i m_j m_k ∏_{triangle}φ(r_ij)^(2/3).
```
The earlier K5 tree distribution with p=2/3 and σ=9/4 makes this majorant summable over all cell triples and integrable in y with φ(d(0,y)). This replaces the sub-sharp interpolation loss, and legitimizes a limit at the ACTUAL d scale in the unbounded original observable.

**Sharp compact trace law.** For smooth compact weights f,g,h on H³, set M_f=∫f(x)P_x dx. Fix a unit spinor z and any unit orthogonal u. The nearby ray is z(t/n)=(z+(t/n)u)/√(1+|t/n|²), t∈ℂ. Put a=z†H z and b=z†H u/a, H=XX†. The actual kernel gives
```
d^−1 K_f(z(t/n),z(v/n)) → k_f(z,v−t),
k_f(z,t)=∫ f(H) a^−2 exp{i[Im(t b)+γ Re(t b)]} dH .
```
Indeed at z the mixed normalized Gram entry has first derivative i Im(t b), and the log norm ratio contributes 2 Re(t b). At general bounded t,v both terms subtract the two endpoints to first order; changing local ray phase cancels in the cyclic trace. For compact H the Taylor remainders are uniform, of order O(n^−2) before raising to n. Pure conjugation/time orientation produces the same real final constant. Haar CP¹ area in this coordinate is d²t/[π n²(1+|t/n|²)²]. Apply the integral-kernel trace formula to K_f(z,w)K_g(w,v)K_h(v,z); discard the *middle* factor's decay for the domination. The first and last each have uniform bound C d (1+n |det(z,w)|)^−k, k>2, proved by the two-spinor stabilizer rotation. In the unit affine disk s≥|t|/(√2 n) hence the rescaled upper bound is integrable on ℂ². Outside that disk s≥1/√2, its integrated row tail is O(n^−k); together with the other row's O(n^−2) gain its contribution after normalization is O(n^(2−k)). DCT therefore yields
```
lim d Tr(M_f M_g M_h) = π^−2 ∫dμ(z) ∫_{ℂ²} k_f(z,t) k_g(z,v−t) k_h(z,−v) d²t d²v.
```
In the frame (z,u), H=[[a,ab],[a conj b,a⁻¹+a|b|²]], with a>0. In standard upper half-space coordinates height 1/a and horizontal coordinate b, dH=a da d²b, so k_f is exactly the two-dimensional Fourier transform of the unweighted hyperbolic geodesic integral Xf(z,b)=∫₀^∞f(H(z;a,b)) da/a. At fixed b this is a complete vertical geodesic; changing u merely rotates b and its area measure. For t=x+iy, the linear phase pairing is (γx+y)Re b+(x−γy)Im b, whose determinant is −(1+γ²). Fourier inversion with Lebesgue t,v gives
```
lim d Tr(M_f M_g M_h) = [16π²/(1+γ²)²] ∫dμ(z) ∫_ℂ Xf(z,b) Xg(z,b) Xh(z,b) d²b.
```
For compact smooth weights the transforms are smooth compact-supported in b, so the two Fourier inversions are legitimate. The normalization π⁻² from two local CP¹ area elements combines with (2π)^4 and both linear Jacobians.

**Restoring the full H³ observable.** For each y and each cell take f=χ_i w_y etc., w_y(x)=φ(d(0,x))φ(d(y,x)). Use the sharp integrable majorant to take the limit under the complete cell sum and y-integral. All limiting geodesic quantities are nonnegative, so Tonelli recombines the partition pointwise. Writing h_n as in the triangle note,
```
lim d h_n = [16π²/(1+γ²)²] ∫_{H³} φ(d(0,y)) dy ∫_{CP¹}dμ(z)∫_ℂ [Xw_y(z,b)]³ d²b ∈(0,∞).
```
Finiteness follows from the same global majorant; positivity also follows by restricting the *positive transform* to any nonempty fixed bounded balls of y and geodesics that meet a positive ball. With the original fixed positive normalization A△(n)=C_ext h_n² this proves the asserted leading law and tail. In this normalization the universal γ dependence in Cγ is (1+γ²)^−4 up to the fixed exterior/angular normalization. The full diagonal Z′ has the lower obstruction already given but no full exponent or finite Z(1) follows.

Core receipt: MelonTriangleBoundaryKernel ebe99644deda742b11a45d7922134f40950315811e55b35e3c45203625c8bf15.
