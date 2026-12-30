[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A genuinely gauge-neutral short open fermion line measures all of K, including its trace

**Main result.** At two nearby spacelike points on a smooth three-dimensional Cauchy surface, close the actual massless Weyl two-point function by the **real** Ashtekar–Barbero holonomy along their short spatial geodesic, then take its spin trace. Even though its undressed propagation only distinguishes the shear through the ordinary Fock folium, the gauge-neutral line has a universal *real* 1/r² coefficient proportional to the full directional extrinsic curvature K(n,n). Six directions determine all components. This is a mixed matter–gravity measurement, not a claim that the bare matter state, the intrinsic transporter, or a gravitational loop alone gives the missing trace.

## Geometric calculation

Work at a chosen point in orthonormal normal coordinates, with spin frame parallel along radial intrinsic geodesics and half-densities; use intrinsic radial transport to compare the endpoint indices during the calculation. Set y=expₓ(r n) for unit n, oriented Cauchy normal and K=ḣ/2 in Gaussian proper time. Choose one massless chirality with principal Hamiltonian +σ·ξ, filled covariance C(y,x)=⟨ψ†(x)ψ(y)⟩. For the physically regular (Hadamard) state the leading Cauchy symbols are
p₀=(I−σ·n_p)/2,       σ₋₁(P^Had−P^inst)=−σ·(n_p×K n_p)/(4|p|).
They follow by solving iṗ=[|p|σ·n_p,δ], ṅ_p=−P^⊥K n_p; see [Gérard–Stoskopf](https://arxiv.org/abs/2108.11630) for the full Cauchy construction. In the chosen frame the intrinsic Dirac subprincipal contributes no homogeneous 1/r² kernel at x: first spatial derivatives of the metric and its spin frame vanish there. Higher order changes, coordinate-density factors and the smooth state-dependent part cannot contribute in the r² limit.

For r>0 the contact δ is absent. With Fourier normalization (2π)⁻³, F⁻¹(|p|⁻¹)=1/(2π²r²), and F⁻¹(|p|⁻³)=−log r/(2π²) modulo the irrelevant constant/contact choice. Thus
C(y,x)=−iσ·n/(2π²r³) + σ·(n×K n)/(4π²r²) + O(r⁻¹[1+|log r|]).
In particular the real subleading term is **traceless**, even for nonzero shear. The radial symbol calculation uses symmetric K to remove δ_{jℓ} in F⁻¹(p_jp_ℓ|p|⁻³); extrinsic terms have not simply been dropped before tracing.

Use generators τ_i=−iσ_i/2 and parallel equation ∂_e U=−A(e)U. For U_A(x,y) transporting **back** from y to x under A=Γ+γK,
U_A(x,y)=I−iγr σ·(K n)/2+O(r²)
in this intrinsic frame. Then
lim_{r↓0} r² Re tr[U_A(x,y) C(y,x)] = −γ K(n,n)/(2π²).
Changing orientation conventions/chirality changes the explicitly stated sign; use the same convention for data and calibration. For the two components of a vectorlike massless Dirac field the raw spin sum of the leading opposite chirality terms cancels, so select one chirality or take their difference, not the unconstrained unweighted sum. Replacing A by Γ makes this limit zero. Both endpoint gauge actions cancel *before* the trace, even though the means of unclosed objects may individually vanish under Gauss averaging. At a fixed nonzero separation this is the expectation of a neutral separated quadratic observable, understood by narrow disjoint smears then evaluation at the off-diagonal smooth kernel. It is not a bounded point operator and does not assert zero field measurement noise. Positions/directions must themselves be marked by physical rods if one also imposes spatial diffeomorphisms.

The directional scalar K(n,n) on axes and bisectors determines the three diagonal and three off-diagonal entries (ordinary polarization). In particular two equal-triad, opposite-mean-curvature CMC vacua are distinguished **without** going to the rarer order −2 shear/mass folium diagnostics. On the exact compact flat/curved Kasner pair K=(3,0,0) and (1,−2,−2) with h=I, even a single longitudinal open line separates the responses −3γ/(2π²) and −γ/(2π²); this uses the actual smooth gravitational transporter in addition to the matter covariance.

## Exact finite SU(2) graph check: a sharp limit cannot be assumed on AL

For one small edge, replace its classical reverse transporter by an SU(2) random transporter U_noise U_A. Use the exact central heat law with Eχ_j=(2j+1) exp[−t j(j+1)/2], U_noise=u₀I+iσ·u; this is an ordinary positive density relative to normalized Haar on that edge. Jointly gauge-transform the prescribed matter kernel and the edge if endpoint averaging is used. The trace is unchanged, rather than the product of separately averaged open factors. This is a controlled finite-edge heat experiment conditional on the smooth matter two-point kernel, **not** a normal all-graph coupled vacuum.

E u₀=e^(−3t/8), E u_i=0. From χ₁=4u₀²−1 and isotropy, E u_i²=(1−e^(−t))/4. The leading imaginary traceless r⁻³ matter kernel now converts noise into the real trace (u·n)/(π²r³); the deterministic scaled r² signal is multiplied by e^(−3t/8). Thus:
* If t=o(r²), the r²-scaled random gravitational readout converges in mean square to the stated physical K(n,n) coefficient.
* If t/r²→λ∈(0,∞), the limiting **extra** conditional variance is λ/(4π⁴); local small-time SU(2) heat convergence gives a centered Gaussian error of this variance, besides the finite physical coefficient. For this statement the remaining heat-dependent terms vanish in mean square since t→0.
* For fixed t>0, or pure unpeaked Haar (u uniform on S³), leading conditional variance is (1−e^(−t))/(4π⁴r²) or 1/(4π⁴r²), respectively, plus lower powers in r. The difference persists even if an ensemble mean is calibrated by dividing by the known e^(−3t/8). Haar itself has zero signal mean. No single-graph AL vacuum is being silently treated as a classical connection.

These statements concern the *additional transporter distribution* with the continuum matter covariance kept fixed, not the variance of the fully quantized gravity–matter product or a proof that a compatible refining family exists. They separate the actual continuum mixed observable, its exact gauge transformation, and the finite graph precision needed to read it.

**Grade.** Stock Lean checks full quadratic-form polarization with traces retained, exact heat-component identity and finite matrix trace cyclicity; continuum Hadamard kernel, transport expansion and conditional variance are analytical. The basic matter propagator is genuine; quantum Hamiltonian evolution of the combined observable is not claimed.