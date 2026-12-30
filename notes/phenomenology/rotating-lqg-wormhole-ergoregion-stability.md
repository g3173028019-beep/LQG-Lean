[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual rotating LQG effective wormhole: ergoregion instability and two-ended scattering

## Precise scope
Use the published symmetric-bounce rotating LQG compact object (rLQGO) of Brahma, Chen and Yeom [arXiv:2012.08785v3](https://arxiv.org/abs/2012.08785v3), Eqs.2–6, Appendices C and D. It is the revised Newman–Janis effective rotating metric built from a polymerized nonrotating solution, not a proven loop quantization of Kerr; our statements concern exactly its given metric. We establish a sharp subset of its horizonless wormhole branch with an intrinsic ergoregion and unbounded scalar-wave positive energy by verifying the hypotheses of Moschidis's rigorous theorem; exhibit an actual negatively energized stable null throat orbit and derive exact ordinary real-frequency two-ended flux conservation. These complementary results distinguish physical instability from one-sided horizon superradiance. They are not a correction of the source, not a statement about all rotating LQG models, and not a claim of a calculated exponential mode growth rate.

## 1. Actual geometry and exact parameter division

Scale lengths by M_B>0 and write a=|a_phys|/M_B∈(0,1], A=A_λ>0; choose spin orientation a>0 without loss. The real, global radial coordinate y∈ℝ runs across the symmetric transition throat. Define
\[
 h=\sqrt{y²+8A},\quad h_0=\sqrt{8A},\quad b²=h²-6A=y²+2A,\quad
 P=b²+a²,\quad \rho²=b²+a²\cos²\theta .
\]
Direct simplification of the original Eqs.2–3 gives b² above and 2M(y)b=2h−6A. Thus Δ=h²−2h+a² and Σ=P²−a²Δ sin²θ. These relations are also the explicit rewritten Eqs.9–14 of the subsequent scalar study [arXiv:2310.00253](https://arxiv.org/abs/2310.00253). Its scalar calculations restrict to the black-hole branch; here we use instead the global horizonless branch of the original symmetric metric.

The line element is the actual source Eq.5:
\[
 g_{tt}=-(\Delta-a²\sin²\theta)/\rho²,\quad
 g_{t\phi}=-a(P-\Delta)\sin²\theta/\rho²,\quad
 g_{\phi\phi}=\Sigma\sin²\theta/\rho²,\quad
 g_{yy}=\rho²/\Delta,\quad g_{\theta\theta}=\rho².
\]
Let h_+=1+\sqrt{1-a²}. Choose the strict horizonless region h_0>h_+ (source Region I); then Δ=(h−h_+)(h−h_-)>0 for every y and h_->=0. The ergoregion for the Killing vector T=∂t fixed as unit timelike at both infinities is exactly
\[
 \mathcal E=\{h²-2h+a²\cos²\theta<0\}.
\]
Since h≥h0>1 and h²−2h increases strictly there, the open ergoregion exists iff h0<2 (check the equatorial throat). Accordingly the sharp strict ergoregion wormhole interval is
\[
 \frac18(1+\sqrt{1-a²})²<A<\frac12,\qquad 0<a≤1 .
\]
This interval is nonempty for every nonzero spin in the indicated range. For h0>2, T is uniformly timelike on the entire wormhole, so its conserved Klein–Gordon energy is coercive and bounds the ordinary positive energy. The exact borderline h0=2 has a null T at the equatorial throat and no open ergoregion; we do not infer uniform coercivity there.

## 2. Verify global causal and analytical hypotheses, not just a local ergosurface

First establish Σ>0 everywhere in the strict wormhole branch a≤1. Because Δ>0 the equatorial value is a lower bound:
\[
 \Sigma\ge \Sigma_\mathrm{eq}=b^4+a²(h²+2h-3h_0²/2).
\]
The bracket is increasing for h≥h0, with minimum 2h0−h0²/2. If h0≤4 it is nonnegative and b>0 yields strict positivity. If h0>4, the bracket is bounded below by −h0²/2, while b⁴≥h0⁴/16>h0²/2; since a²≤1 strict positivity holds also. This derives the full causal sign in the entire specified wormhole, not merely near the throat. In particular
\[
 g_{tt}g_{\phi\phi}-g_{t\phi}²=-\Delta\sin²\theta,\quad
 g^{tt}=-\Sigma/(\rho²\Delta)<0.
\]
At the axes the angular chart degeneracy is the ordinary smooth spherical one: gφφ/sin²θ→P=gθθ and the tφ coefficient has the requisite sin²θ factor. b>0, Δ>0, ρ²>0 and all functions are smooth real analytic in regular local coordinates on ℝ_y×S². Hence t is a global temporal function.

Write the ADM form with lapse \mathcal N=√(ρ²Δ/Σ)>0, shift \beta^\phi=g_{tφ}/gφφ, and the positive spatial metric γ induced on t=constant. The two ends have r=|y|→∞. Expanding the exact functions gives gtt=−1+2/r+O(r^-2), grr=1+2/r+O(r^-2), angular metric r²g_{S²}+O(1), tφ=O(r^-1) in angular components; all the required derivatives through fourth order have the corresponding decay. The shift behaves as O(r^-3) in its azimuthal component, as O(r^-2) in spatial norm; the stationary slice's second fundamental form is O(r^-3) in orthonormal components. Thus the two ends meet the usual asymptotically-flat initial-data and stationary metric assumptions, with the same normalized T and no asymptotic ergoregion.

On the compact interior, metric regularity gives bounds on lapse and shift and spatial metric eigenvalues; on the two ends they have uniform asymptotic bounds. In particular γ is complete, uniformly comparable to dy²+(1+y²)dΩ², lapse and shift norm are uniformly bounded. Any nonzero future causal curve can be parametrized by increasing t and satisfies |dx/dt|_γ≤\mathcal N+|\beta|_γ. An inextendible causal curve therefore cannot have a finite upper or lower t limit: a finite t interval bounds its spatial path length, hence it has a limit in the complete spatial manifold and could be extended. Each complete causal curve crosses every t=constant exactly once. This proves global hyperbolicity on the actual two-ended M=ℝ_t×ℝ_y×S², including the throat.

There is no hidden event horizon. The vector Z=T−\beta^\phi∂φ has norm −\mathcal N², and its positive radial or negative radial perturbations with |dy/dt|<Δ/√Σ are future timelike. These bounds are strictly positive on each fixed compact radial interval and tend to one asymptotically. By such curves any event can communicate both to the asymptotic region in its future and from the asymptotic region in its past at either end. A curve entering a large exterior can then follow its standard asymptotically flat future or past exit. This establishes the empty horizon of the domain of outer communications, not just Δ>0 locally.

In the strict ergoregion interval h+<h0<2, the stationary norm boundary F=h²−2h+a² cos²θ=0 is smooth analytic: ∂_y F=2(h−1)y/h, nonzero for y≠0, and at y=0 a zero has 0<cos²θ=h0(2−h0)/a²<1 because Δ(h0)>0, so its θ derivative is nonzero. It stays off both axes. Every exterior point connects to an asymptotic end by moving poleward (increasing cos²θ preserves F≥0), then going radially outward; there is also a polar route through the throat. Hence the complement of the closed ergoregion is connected and has no enclosed extra component. On the boundary, the span of the commuting Killing fields T and Φ=∂φ contains a timelike vector since the tφ-block determinant is strictly negative; Z above gives it explicitly. These observations also verify the local unique-continuation condition.

We can therefore apply G. Moschidis, [arXiv:1608.02035](https://arxiv.org/abs/1608.02035), Theorem 2.1, assumptions G1–G3 and A1, and §2.3 analytic/axisymmetric sufficient conditions. His G1 explicitly permits more than one asymptotically-flat end. Our Cauchy slices, complete stationary orbits, fourth-order metric falloffs, empty horizon, smooth compact ergoregion on each slice, strictly timelike exterior, connected complement and analytic regular stationary/axisymmetric boundary verify all the relevant conditions. A smooth stationary future timelike N equal to T at infinity exists by patching Z with T using convexity (both future timelike where patched). The theorem gives actual smooth massless scalar wave solutions with compactly supported initial data whose N-positive energy across the time-translated Cauchy slices is unbounded in limsup as t→+∞. When its construction produces a complex solution, at least one of the real/imaginary parts has unbounded positive energy by quadratic additivity. This is a rigorous physical linear-energy instability of precisely this open rotating-wormhole parameter subset. The theorem itself is external analytic mathematics, not a new proof in Lean. We do not claim existence of an individual exponentially growing normal mode, its rate, or nonlinear wrenching of the metric.

## 3. Actual stable negative-energy null trapping at the throat

The geometry also gives a particularly clean local mechanism. At the equatorial throat y=0, θ=π/2, take constants P0=b0²+a², Δ0=d² with d>0. In the ergoregion Δ0<a², so a−d>0. The two circular null coordinate angular velocities are the roots of gtt+2gtφ Ω+gφφ Ω²=0, equivalently
\[
 \Omega_\pm=\frac{a\pm d}{P_0\pm ad}.
\]
The slow prograde branch Ω_-=(a−d)/(P0−ad)>0 exists because P0−ad>b0²>0. The Killing vector K=T+Ω_- Φ is null at the equatorial throat; all derivatives of its norm transverse to its orbit vanish there by y and equatorial reflection symmetry, and along the Killing directions by stationarity. Hence ∇_K K=−(1/2)∇(K²)=0 there: it is an actual affinely parametrized circular null geodesic, not merely an instantaneous lightlike tangent. Since dt/dλ>0, its conserved azimuthal momentum is L_z=(gtφ+gφφ Ω_-)dt/dλ=−d dt/dλ<0, and the Killing energy is E=Ω_- L_z<0 by the null relation. Both signs follow from the actual metric and future orientation.

The null Hamilton–Jacobi radial potential is the original Appendix C Eq.45, using Carter separation constant \mathcal K=0 on the equatorial circle:
\[
 \mathcal Y(y)=(PE-aL_z)^2-\Delta(L_z-aE)^2 .
\]
It and its first y derivative vanish at the throat. There is the exact relation P0 Ω_-−a=−d(1−aΩ_-) with 1−aΩ_-=b0²/(P0−ad)>0. Because L_z<0, the actual \mathcal P0=P0 E−aL_z is strictly positive although E<0. Differentiating in u=y², so dP/du=1, dΔ/du=1−1/h, gives
\[
 \frac{d\mathcal Y}{du}(0)=
 2E\mathcal P_0-(1-1/h_0)(L_z-aE)^2<0 .
\]
Thus \mathcal Y''(0)<0, i.e. the radial effective potential has a strict confining minimum at the orbit (the radial allowed function is locally negative away from zero at fixed constants). Likewise the angular function Eq.46 is
\[
 \Theta(\theta)=\cos²\theta(a²E²-L_z²\csc²\theta)
\]
with strictly negative coefficient near the equator because 0<aΩ_-<1, hence strict transverse confinement. In the reduced geodesic Hamiltonian at fixed E,L_z, this yields positive quadratic Hessians in radial and polar displacements and momenta at the equilibrium (all mixed first derivatives vanish by reflection, and Δ0,ρ0² are positive). This is the actual stable trapping of a negative Killing-energy null orbit in the reduced potential sense; it does not by itself prove a wave mode or a nonlinear dynamical stability result. The external theorem above supplies the rigorous wave-energy growth independently of a geometric-optics inference. A negative-energy future causal orbit cannot escape to either end, where the same T is strictly future timelike.

## 4. No ordinary positive-frequency reflection amplification through the open second end

The ergoregion instability does not imply one-sided real-frequency horizon amplification. In this symmetric horizonless metric both ends share the same asymptotic T-frequency normalization; there is no ingoing horizon channel to carry negative frequency. The actual source Appendix D Eqs.49–54 separate the minimal massless scalar modes; for real ω>0 and integer m the angular eigenproblem is real self-adjoint and gives a real C. The radial equation is
\[
 (\Delta Y')'+\left[\frac{(\omega P-am)^2}{\Delta}-C\right]Y=0 .
\]
There is no singular boundary condition at y=0; the metric and radial equation are smooth through the throat. Put ds/dy=P/Δ>0 on the full real radial axis and u=√P Y. Direct differentiation gives
\[
 \frac{d²u}{ds²}+\left[(\omega-am/P)^2-C\Delta/P²-
                  \frac{(\sqrt P)_{ss}}{\sqrt P}\right]u=0 .
\]
At both s→±∞ the bracket is ω²+O(y^-2) (s differs from y at most logarithmically); the real short-range remainder is integrable. Standard real-frequency Jost solutions exist at each end with definite unit-frequency flux. For incidence from +∞ write u=e^{-iωs}+R e^{+iωs}+o(1) at +∞ and u=T_r e^{-iωs}+o(1) at −∞, with corresponding derivative asymptotics. The exact conserved Wronskian flux Im(u* u_s) gives
\[
 \omega(|R|²-1)=-\omega|T_r|²,\qquad |R|²+|T_r|²=1 .
\]
Outgoing homogeneous waves at both ends would instead carry opposite signs of the same conserved flux and must both have zero amplitude; Jost uniqueness excludes a nonzero such real-frequency solution. Thus no ordinary positive-frequency incident mode has reflection amplitude squared greater than one, even in the ergo-unstable interval. This is not a mode stability proof: upper-half-plane poles or general unbounded-energy perturbations are entirely compatible with real-frequency unitary two-ended flux. In particular the usual black-hole superradiant absorption factor is inappropriate for the transparent second asymptotic end. The horizonless scalar energy instability here has a negative-energy trapped sector, not a negative-energy flux through the other Minkowski-normalized infinity.

## Verification boundary

RotatingLQGWormholeErgoregion.lean checks exact finite rational stationary-norm/horizon polynomials, tφ-block determinant and full equatorial Σ expression, actual slow-orbit null relation and restoring signs, and two-ended positive-frequency flux conservation/real outgoing obstruction. The causal completeness of Cauchy slices, analytic geometry, verification of the external ergoregion theorem, negative-energy affine orbit and radial ODE scattering proof above are analytic and not claimed already kernel-checked. No direct LQG rotating quantum constraint, nonlinear stability, numerical mode rate or entire paper refutation is claimed.