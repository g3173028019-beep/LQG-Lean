[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# What a finite angular aperture sees when the exact positive dust clock fails

Continue the constructed meridional sky of canonical-dust-szekeres-grazing-null-sky.md in the *same* exact spacetime. Calibrate affine tangents by limiting dust-frame energy E*=1 and use the physical direction-sphere area dΩ*/(4π), so the normal cosine μ* is uniform on [−1,1]. The directional observable is the trace of null geodesic deviation F=R_ab kᵃkᵇ, with its time integral taken in affine length along each true ray. Mean, variance and the accumulated focusing column are NOT obtained by inserting μ*=0 into a generic-angle formula.

**Resolve the angular boundary layer.** Let ε=√τ, τ=T−t, μ*=ε u. With a,b>0 the original linear-time and quadratic-radius coefficients of the proper D, on bounded real u the actual solutions have
  −(r−r0)/ε → x(u),       a x+b x³/3=u,
  D/τ → a+b x(u)²,        μ(t)/ε → u−a x(u)=b x(u)³/3,
  E→1,                     τ F → N*/(a+b x(u)²).
The limits are uniform on compact u intervals. N*>0 is the same numerator 2(M'−3Mh)/R*²; no angularly tuned matter profiles. The map u↔x is globally increasing with du=(a+b x²)dx. In particular the rays with the largest instantaneous Ricci response fill a shrinking *band* of angular width O(√τ), not a finite-measure cone or just two rays.

Here are uniform estimates justifying the simultaneous limit rather than exchanging singular limits. Write ρ=r−r0 and Rτ=sup_{[T−τ,T]} |ρ| (not the areal radius R). Light speed is bounded in regular Cartesian positions, hence |θ|≤Cτ from transverse position R sinθ, and Rτ=o(1) uniformly by the previous cubic inverse estimate. For near-tangent terminal |μ*|=δ≤δ0, the integrating factor for μdot=Lμ+B from the grazing packet gives |μ|≤δ+Cτ because L>0 near μ=0; a bootstrap keeps the same neighborhood. Every zero of μ is crossed with slope 1/R>0, so ρ has at most one turning point and total variation ≤4Rτ. From the exact μ equation,
  dμ=[−D_t(1−μ²)−h sinθ ν]dρ+[H μ(1−μ²)+(1−μ²)/R]dt .
Therefore μ=μ*+aρ+O(τ+(τ+Rτ+(δ+τ)²)Rτ). In axial Cartesian z the true photon velocity relative to the marked material position z0 is v_z−v0+μ cosθ−ν sinθ, with v_z−v0=−aρ+O(τ|ρ|+ρ²+θ²). The two linear-in-ρ terms cancel. Conversely the exact spatial normal map gives z−z0=aτρ+bρ³/3+O(τ²+τρ²+ρ⁴). Integration yields
  aτρ+bρ³/3=−τμ*+O(τ²+τ Rτ²+τ(δ+τ)² Rτ+Rτ⁴).
Taking the supremum on all shorter intervals, using that the two left terms have the same sign, and absorbing the quartic and τRτ² terms gives Rτ≤C(τδ+τ²)^(1/3). For bounded u this is O(ε), the last displayed residue is O(ε⁴), and the positive-slope limiting cubic proves the uniform limits above. For δ≥√τ the residue is o(τδ) uniformly; when δ/√τ→∞ the cubic term alone gives D~(9bδ²)^(1/3)τ^(2/3). On compact directions away from tangency the preceding regular radial ODE gives the same asymptotics. Altogether
  D ≍ τ[1+(δ/√τ)^(2/3)],      uniformly on the whole chosen sky.
For E, the exact equation bounds |log E| by Cτ+C sup|μ| Var(ρ), so E→1 uniformly. The numerator similarly tends uniformly to N*. For a common pre-endpoint time choose a small regular neighborhood; the smooth positive-dust flow extends the individual rays there, and bounded Cartesian speed keeps them near the event. This derivation does not postulate a diffraction equation or a post-crossing observer.

**Angular noise and the change of moment law.** For real q>0 denote A_q(τ)=average_Ω F^q. Then
  0<q<3/2:    A_q ~ [N*/(9b)^(1/3)]^q τ^(−2q/3)/(1−2q/3);
  q=3/2:      A_q ~ ½ [N*/(9b)^(1/3)]^(3/2) τ^(−1) log(1/τ);
  q>3/2:      A_q ~ [√π N*^q/(2√b)] a^(3/2−q) Γ(q−3/2)/Γ(q−1) τ^(1/2−q).
For q below threshold integrate the non-grazing expression with integrable envelope δ^(−2q/3). Above it change μ*=√τ u and integrate the exact limiting layer: the coefficient is N*^q/2 ∫(a+b x²)^(1−q) dx, not ∫(a+b x²)^(−q) dx. At equality split at a fixed large multiple of √τ; only the outer logarithmic window contributes to leading order. Thus the sky-averaged trace grows as 3N*/(9b)^(1/3) τ^(−2/3), but its second moment grows as πN*²/(2√(ab)) τ^(−3/2). The affine-time instantaneous L^q sky norm is nevertheless time-integrable up to first crossing for *every finite q≥1* (E→1 uniformly), whereas the maximal directional trace is not. Any aperture with smooth angular weight nonzero at grazing has the same high-moment exponents; one separated from grazing does not.

**The accumulated Ricci column has an exponential angular tail.** Fix any common, sufficiently small τ0>0 and I(μ*)=∫_{λ(T−τ0)}^{λ*}F dλ. As δ=|μ*|→0 with δ>0,
  I(μ*) = (2N*/a) log(1/δ)+O(1).
Indeed the integral below τ=δ² is bounded uniformly by the previous envelope. On δ²≤τ≤τ0 the relative D−aτ correction is bounded by C[(δ/√τ)^(2/3)+τ^(1/3)], using Rτ and the Taylor remainder; the E and numerator corrections are uniformly integrable against dτ/τ as well. The leading ∫dτ/τ explains the factor two. Uniform bounded remainder implies positive constants bounding both tails by multiples of exp[−a I/(2N*)]; hence the angular average of exp(s I) is finite precisely for s<a/(2N*) and diverges at equality. This is a curvature integral actually evaluated along rays over one fixed interval, not an assertion that measured beam brightness itself is exponentially distributed; finite detector redshift and full Jacobi transport are separate observables.

Exact fields: [Sussman–Bolejko](https://arxiv.org/abs/1109.1178). The Lean leaf verifies monotonicity and exact secant of the matching cubic, its Jacobian remainder, the resolved scaling and the second-moment weight. Uniform ray estimates, integrals and optical statistics here are analytical.
