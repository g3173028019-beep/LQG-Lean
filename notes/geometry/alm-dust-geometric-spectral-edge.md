[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A genuine tetrahedron shape changes the upper spectral-edge exponent of the original scaled dust graph dynamics

On the original nondegenerate tetrahedral QSD/Master point states and the same signed spin-two ALM dust dynamics, changing just the shapes (not the regulator, ordering, source coupling, dust time variable or observables) can change the local upper energy-edge exponent from **2** to **1/2**. The critical case has a square-root/logarithm crossover. This is a quantitative consequence of the actual original-germ contact order and physical opposite-edge rate formula, not a proposed new LQG Hamiltonian. It is about the centered large-spin **local vacuum spectral measure** of the original dust operator, not the unrestricted Planck-scale spectrum.

## 1. Actual one-parameter geometry and the physical spectral branch

Use alm-dust-loop-rate-metric-and-spatial-poisson.md, alm-dust-graph-word-spectrum-and-escape.md. Take a genuine tetrahedron with an equilateral base of side q, three lateral edges of length one. Its altitude is sqrt(1−q²/3); q=1 and q=1/2 are regular nondegenerate physical shapes, all faces have positive areas and close. Fix surrounding original germs and source conventions as before, round high integer shared spins, and prepare oriented closed coherent star intertwiners; ordinary finite nonfundamental neighboring graph data complete the local star if necessary. Face vectors/length units have the known common calibration. In each of the three complementary wedge pairs exactly one changes the loop on a base edge and one on a lateral edge in the sense of the opposite-edge rate formula. Thus, in units of the common lateral wedge amplitude c_lateral and after subtracting the known scalar graph-preserving offset ell₀, the vacuum law is
  μ_q^(full)=(σ_1 * σ_q)^(⊞3);
σ_c is the semicircle of variance c², * denotes ordinary convolution and ⊞ denotes free addition. Re-inserting c_lateral scales energies by |c_lateral| and ell₀ translates them; neither changes the exponent. The law follows from actual high-color, fixed-scaled-clock convergence of the full unitary and hence of all its vacuum characteristic functions. By the continuity theorem it is also the weak limit of the true local H_v/sqrt(k) spectral probability on this selected sector. It is not a finite-k edge theorem uniform to arbitrary spectral resolution.

Let ν_q=σ_1*σ_q, supported on [−E,E], E=2(1+q), g(u)=∫(u−x)^−1 dν_q, and H(u)=3u−2/g(u). The physical solution of G(z)=g(u), z=H(u) is chosen from u~z in the upper half-plane at infinity, as established in the graph spectrum note. For u>E put m_j(u)=∫(u−x)^−j dν_q and I(u)=m_2/m_1². Then
 H'(u)=3−2I(u),      I'(u)=−2(m_1m_3−m_2²)/m_1³ < 0.
Strictness is Cauchy–Schwarz for a non-point mass, and I(∞)=1. The localized quadrant density satisfies
  ρ_ν(E−s)=a_q s²(1+O(s)),    a_q=1/(8π q^(3/2))>0.
This follows directly by convolving the two ordinary endpoint densities sqrt(y)/(π c^(3/2))(1+O(y)): ∫₀¹ sqrt(x(1−x))dx=π/8. The coefficient function multiplying s² is actually real analytic near zero, from the convergent power series of the two endpoint square roots. Both g_E:=g(E+) and m_E:=m_2(E+) are finite. We write d=3−2 m_E/g_E².

If d<0 there is one u_c>E with H'(u_c)=0 and H''(u_c)>0. If d>0 H is strictly increasing on the exterior all the way to E. In both cases the physical real inverse branch from +∞ gives no support above its terminal value. Below we exhibit a positive local density immediately below that value, so it is the actual top spectral edge, not a suggested threshold.

## 2. Two rigorous signs from elementary integrals, no quadrature

The scalar half-line measure has transform g_sc(z)=(z−sqrt(z²−4))/2 for z>2. Integrating g_sc(E−y) over ρ_{σ_q}(y) and differentiating from the exterior yields
 g_E = 1+q−[1/(4πq²)]∫₀^(4q) t sqrt((4q−t)(4+t))dt,
 m_E = [1/(4πq²)]∫₀^(4q)(2+t) sqrt((4q−t)/(4+t))dt−1/2.                 (1)
At q=1 the first integral is ∫₀⁴ t sqrt(16−t²)dt=64/3; the second, after t=4 sin θ, is ∫₀^(π/2)(8+8sin θ−16sin² θ)dθ=8. Hence
  g_E=2−16/(3π),      m_E=2/π−1/2,    I(E)=1.4945190104... <3/2 .
Strict inequality can be checked without trusting these decimals. Multiply 3g_E²−2m_E by 9π² to get 117π²−612π+768. At π_lo=333/106 the polynomial is 885/11236>0 and its derivative is 6525/53>0; it is increasing thereafter. Thus d=0.010961979... >0. The small margin matters. In these units the actual upper edge R=12−2/g_E=5.3850900138..., not the sum of the six independent half-line bandwidths.

For q=1/2 substitute x=t+1 into (1). The two integrals are, with θ=asin(1/3),
 ∫₁³ (x−1) sqrt(9−x²)dx = 19 sqrt(2)/3 + (9/2)θ − 9π/4,
 ∫₁³ (3+2x−x²)/sqrt(9−x²)dx = 3 sqrt(2) − (3/2)(π/2−θ).
Consequently
  g_E=15/4−19sqrt(2)/(3π)−9θ/(2π),
  m_E=3sqrt(2)/π−5/4+3θ/(2π),        I(E)=1.5461934504... > 3/2.
For a rational certificate take π<355/113, sqrt(2)>1.4142 and θ>0.3397; the last follows from sin(x)≤x−x³/6+x⁵/120 at x=0.3397. They imply 0<g_E<0.413, m_E>0.262, and 2(0.262)>3(0.413)². Thus this perfectly finite altitude tetrahedron (sqrt(11/12)) has d<0. By continuity of (1) for q∈[1/2,1], at least one genuine intermediate shape has d=0. No uniqueness of the critical ratio is presumed.

## 3. The inherited edge, exterior turning edge, and a physical filtered return

For d>0, the edge inherited from ν_q is R=H(E). Write w=u−E. Splitting the Cauchy integral into its endpoint part and its analytic remainder gives a sector expansion
 g(E+w) = g_E + g'_E w − a_q w² log w + b w² + O(w³(1+|log w|)),            (2)
with g'_E=−m_E, b real, and log real for w>0. To see the coefficient and branch, the local integral is ∫₀^c v² A(v)/(w+v)dv with A analytic. Subtract the numerator evaluated at v=−w; the divided difference integrates to an analytic function, while w²A(−w)[log(c+w)−log w] gives precisely (2).

It follows that H(E+w)=R+d w−(2a_q/g_E²) w² log w+B w²+O(w³(1+|log w|²)), B real. Continuing from above, invert for z=R+x:
 w=x/d+[2a_q/(g_E²d³)]x² log(x/d)+B' x²+O(x³(1+|log x|²)),
 B' real. One rigorous local inversion is the contraction w=x/d−[H(E+w)−R−dw]/d in disks of radius C|x|²(1+|log x|) about x/d; the derivative of the nonlinear remainder is O(|x|(1+|log x|)). For x approaching the negative real axis, continue the logarithm from the upper half-plane across that ray locally (argument +π). The contraction branch continues the physical real branch above R through the connected upper half-plane sector, so by uniqueness it computes the physical boundary value. In particular Im w=2πa_q x²/(g_E² d³)+o(x²)>0 at x<0. Combining with (2), the log coefficient of g(E+w(x)) is
   [2a_q g'_E/g_E²−a_q d]/d³=−3a_q/d³.
Therefore for the regular tetra and all d>0 in this family,
   ρ_full(R−s)=(3a_q/d³) s² + O(s³(1+|log s|²)).                            (3)
Although the factor can be large near d=0, it is finite at each fixed regular shape; it does not justify extrapolating this asymptotic to large distances from the edge.

For d<0 the exterior critical point u_c lies strictly beyond the quadrant support, g is real analytic there, H''(u_c)>0, and the upper endpoint is R=H(u_c). The inverse through the upper half-plane is
   u=u_c+i sqrt(2s/H''(u_c))+O(s),  z=R−s+i0,
so the density is
   ρ_full(R−s)=(|g'(u_c)|/π) sqrt(2/H''(u_c)) sqrt(s)+O(s^(3/2)).             (4)
The O(s) analytic part is real on the real axis; the next imaginary Puiseux term is order s^(3/2). Both endpoints (3) and (4) have positive density just inside. At the intermediate d=0 the leading exterior term is R+b₀w² log(1/w), b₀=2a_q/g_E². Solving on the upper branch yields
   w=i sqrt(2s/[b₀ |log s|])(1+o(1)),   ρ_full(R−s)~(|g'_E|/π)
                                   sqrt(2/b₀) sqrt(s/|log s|).
For example substitute that leading w into H−R, for which log(1/w)=(|log s|/2)(1+O(log|log s|/|log s|)) with bounded imaginary part. On fixed small relative circles about the selected square-root branch the relative analytic remainder tends uniformly to zero; Rouché's theorem gives the stated preimage, selected by continuation from exterior above. This local critical statement does not require counting the number of q's with d=0.

There is an operational discriminant. Choose a smooth nonnegative local energy window χ, equal to one at R and vanishing outside a sufficiently small edge interval. The actual limiting vacuum return amplitude after this spectral selection is proportional (with known χ normalization) to ∫χ(E')exp(−it E')ρ_full(E')dE', t=τ/hbar in these normalized energy units. For (3) its leading term is −2i(3a_q/d³) exp(−itR)t^(-3); for (4) it is the displayed square-root coefficient times Γ(3/2) exp(3πi/4) exp(−itR)t^(-3/2). These follow by cutoff Fourier endpoint integration: in (3), (2)–(3) also control derivatives of the remainders (analytic log series), so after three integrations by parts their integrable remainder tends to zero; in (4) the analytic square-root expansion gives the usual convergent endpoint Watson estimate. The unfiltered full spectrum can have other interior or opposite-edge features: these predictions pertain to the named filter. Bounded continuous scaled spectral filters and finite-time correlations are accessible in the physical high-color limit by convergence of the initial characteristic function; the subsequent long-scaled-time asymptotic is ordered after that limit. The actual time required for a fixed finite k need not obey these tails.

Thus original finite-clock graph dynamics does more than answer whether a loop appears. Its **returned spectral density is shape sensitive at the level of the type of singularity**, with differing physical geometries determined by the same six measured edge rates, not by modifying the Hamiltonian. There is no claim of a spatial phase transition of the full thermodynamic LQG vacuum or of compressed global essential self-adjointness.

**Verification.** ALMDustShapeSpectralEdge.lean checks the rational strict sign enclosures for both actual tetrahedra, their exact cleared expressions, positivity of the q=1/2 altitude, the logarithmic coefficient cancellation and derivative numerator identities. Integral evaluation, analytic branch inversion, critical crossover and filtered dynamical asymptotics are analytic arguments, not kernel-check assertions.
