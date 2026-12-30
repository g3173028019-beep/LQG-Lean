[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A genuine HLL dust-time force on a bounded Wilson loop blows up although both Hamiltonian charges converge
**The distinction.** `canonical-dust-pancake-generator.md` establishes that the original Brown and Gaussian energies are uniformly correct on ALL precritical Einstein-dust pancake samples, even if the remaining proper time is far below μ². It does NOT follow that their Hamiltonian vector fields are uniformly correct there. Here is an explicit divergence of the first true graph-time derivative of a bounded, fully gauge-invariant Wilson loop. There is no assertion about convergence or divergence over a fixed nonzero time interval, about generic shifts, or about any fixed-ℏ quantum evolution.

Use the ordinary torus x,y,z of periods 2π, Λ=0, the same nontrivial dust spacetime, β=3/4, B=(1+cos x)/2, T*=1 (proper time increases as T decreases). At spacing μ=2π/n, offset the x-grid so its distinguished layer l=0 lies at ξ=μ⁶. Prepare the regular Einstein data at T=1+ξ². All three triad eigenvalues are strictly positive and both Hamiltonian branches genuinely timelike there. We differentiate through each fixed regular data point in THIS one-parameter family, not by extending the singular chart at its limit.

**Exact residual at the pin.** Recall W=T^(4/3), r(x)=T^(1/3)(T−B), b=−(2β/3)μ T^(-1/3), θ(x)=β dot a_x=u+v cos x, Θ_+(x)=μu+2v sin(μ/2) cos(x+μ/2), Θ_−(x)=Θ_+(x−μ). P(x,T,μ)=r sin(b)K'_G is the smooth numerator determined WITHOUT imposing Gauss before differentiating. It is an odd function of x. Evaluate its analytic numerator at (T,x)=(1,0): b=−μ/2, R=1/2 is the coefficient in r=R(1−cos x), v=−1/8 and t=Θ_+(0)=Θ_−(0)=−(5μ+sin μ)/8. Set g=1−cos μ. Differentiating the radius-weighted sine difference and cosine difference in the exact formula gives
    
    D_x=2R sin μ sin t−2 Rv g² cos t,    U_x=2v g sin t.
    
Since 2W v=(b/μ) R, the naively leading O(μ³) contribution to P_x vanishes. At this β the remaining part proportional to sin t cancels IDENTICALLY since sin μ=2 sin(μ/2)cos(μ/2), g=2sin²(μ/2). The exact residue is
    
    P_x(0,1,μ)=cos²(μ/4) sin(μ/2) g² cos((5μ+sin μ)/8)/128
               = μ⁵/1024+O(μ⁷).
    
This computation uses an ordinary smooth numerator at the endpoint, never a Hamiltonian derivative at zero volume. By smoothness of the fixed trigonometric stencil, P/μ³ and any fixed number of its (T,x) derivatives extend uniformly to μ=0. Oddness gives P(x,T,μ)=[μ⁵/1024+O(μ⁷)]x+O(μ³(|T−1||x|+|x|³)). In particular on our actual strictly precritical slices P_0/(μ⁵ξ)→1/1024, r_0/ξ²→5/4, and μ P_0/r_0→1/1280.

**The total Hamiltonians, not only the single dangerous summand.** Normalize per layer as F_l=E_l−c_L L_l, c_L=2(1+β²)/β², with the same fixed convention for the vector clover as in `canonical-dust-axial-helicity.md`. Write H_G=Σ_l |F_l| and H_B=Σ_l sqrt(F_l²−α |D_l|²) with its fixed positive momentum normalization α; the sign branch is uniformly F_l<0. Since ρ_l=2r_l and all w_l=W are held fixed, ∂_{ρ_0} varies r_0 at genuine G=0 and leaves D_l independent of r for EVERY site. The part of ∂_{ρ_0}H_G at site 0 from the exceptional Lorentz term is
    
    c_L/(2√W) [2(P_0/r_0) ∂_{r_0}P_0 − (P_0/r_0)²],
    ∂_{r_0}P_0=−cos²(b/2)sin b (sinΘ_+−sinΘ_−)/16.
    
The latter derivative is O(μ³|ξ|), so only the negative square survives at the scale μ² times this force. At either neighbor r_{±1} is of order μ², P_{±1}=O(μ⁴), and ∂_{r_0}P_{±1}=O(μ²), so their exceptional contributions are O(μ⁴). Other exceptional terms are independent of r_0. All regular terms in the local F_l are affine in the radii and their individual radius slopes are O(μ²) uniformly (the analytic finite stencil starts at quadratic order in the angles). Only a bounded number touch r_0. The Brown derivative at each contributing site differs by the positive multiplier |F_l|/sqrt(F_l²−α|D_l|²)=1+O(μ⁴); no ∂D term is omitted here. We have for BOTH positive Hamiltonians with the per-layer convention
    
    lim μ² ∂_{ρ_0}H = −(1+β²)/(β² 1280²)=−1/589824.
    
This is a nonuniform and strongly shift-dependent effect: at the exactly aligned central site P_0=0 by parity; the counterexample chooses a legitimate sequence of shifted grids with ξ=μ⁶.

**Gauge-invariant dynamics.** The y-holonomy going all the way around the spatial torus is an ordered product of n transverse links. Its normalized fundamental trace W_y=cos(nb_0/2) is bounded and fully gauge invariant, even before restricting to the C4, transversely translation-invariant sector. The true graph flow stays in this symmetry sector. The restricted physical Hamiltonian contains n² transverse copies of μΣ_l F_l with the positive clock prescription; the cotangent symplectic form contains the same n² multiplicity times a constant times μ²Σ dρ_l∧db_l. Thus in ordinary dust proper-time units dot b_0 is a fixed NONZERO constant times μ^(-1)∂_{ρ_0}H. Since nb_0/2→−π/2, |dot W_y|=n |sin(nb_0/2) dot b_0|/2 grows as μ^(-4) for both clocks. The Einstein solution gives the SAME loop W_y=cos(πβ dot a), with a=T^(2/3), spatial spin connection zero and finite proper-time derivative even as T↓1. Hence genuine initial graph-time Wilson derivatives do not converge uniformly up to the material caustic across grid shifts. The individual configurations, charges and loops still converge, and this does not contradict convergence on closed nonsingular time intervals. The Wilson is around the compact cycle; we have not called an open-link trace a full gauge observable.

**Receipt scope.** The kernel checks the exact half-angle cancellation, rational residue, cleared radius variation and Brown gradient identity. Estimating the genuine full Hamiltonian vector and its Wilson response above is analytical. A short high-precision replay of the exceptional stencil independently handles the cancellations near ξ=μ⁶; not a trajectory test.
