[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine low-curvature tensor pulse splitting and recovery on the long dust clock

This returns from the exotic static branches to the small-holonomy FLRW/flat comparison of the original cubic Gaussian and Brown dust Hamiltonians. The graph graviton at each fixed long wavelength recovers GR at fixed time, but a wave pulse need not keep its GR profile for arbitrarily long physical times even if ALL its wave numbers are far below the lattice scale. It obeys a controlled Airy-envelope equation; on a periodic material rod the actual long-clock pulse splits into four translated copies, one with reversed strain, and later recoheres. No unstable UV modes, new particle species, parity choice or missing clock term are needed.

## The actual right-moving graviton and the order of the limits

Use the earlier direct Gauss-clean two-polarization Hessian in canonical-dust-tensor-lattice-symbol.md, independently matching [Han–Li–Liu §6, Eq. (6.1)](https://arxiv.org/html/2005.00883v3#S6). On axial spacing μ the signed right-moving frequency, in the long-wave stable band, is
    w_μ(k) = sin(μk)/μ · √[(1+r)cos(μk)−r],    r=β²≥0.
For positive k this is the positive branch near zero; w_μ(−k)=−w_μ(k) allows real classical right-moving waveforms. The material period is a fixed L, k_m=2πm/L. The two physical tensor polarizations are degenerate here. Dispersion is the true regular finite-graph fluctuation coefficient, not the second derivative of |C| at exactly zero dust. At each fixed finite mesh and observation interval use the regular homogeneous dust branch with nonzero negative scalar C, take the fixed-graph semiclassical (or classical tangent) limit first, then approach the flat expanding background with appropriately small initial curvature. On any such finite interval the regular homogeneous coefficients approach the flat ones; one may then take the mesh limit. For the growing times below this is diagonal for each μ: choose sufficiently small background curvature and sufficiently small ħ or perturbation at that μ. No uniform theorem over that time at one dust density, finite nonlinear strain, or fixed ħ is asserted. The flat conformal and proper dust clocks here are normalized with unit scale factor.

At each mesh select the ACTUAL right-moving eigenbranch in the two canonical tensor variables. The metric strain amplitude solves the above propagator (the conjugate data are set by the actual linear equation, including its momentum shift). Mixing opposite left/right movers or replacing the initial canonical momentum by an unexamined GR slope is unnecessary. One can equally use the genuine finite-graph local Gaussian-packet mean response tested after this limiting preparation.

For u=μk the real analytic low-band Taylor formula with a bounded local remainder is
    w_μ(k)/k=1−c₃u²+c₅u⁴−c₇u⁶+O_r(u⁸),
    c₃=(5+3r)/12,    c₅=(19−15r²)/480,
    c₇=(315r³+525r²+357r+155)/40320 >0.
In particular c₃ never vanishes. At the isolated r=√(19/15) the fifth-order dispersion cancels, but the seventh-order term does not.

## Macroscopic comoving evolution and a sharp bandwidth

Follow the GR ray by writing X=x−t and t=τ/μ². On the m-th right-moving strain, after removing exact GR translation the multiplier is
    exp[−i τ(w_μ(k_m)−k_m)/μ²] → exp(i c₃ τ k_m³).
Thus the limiting envelope obeys ∂τ F=−c₃∂_X³F. For every fixed L² profile, first project onto stable low momenta |k|≤K_μ with K_μ→∞ and μK_μ→0. The propagators converge strongly in L² uniformly on compact τ intervals by finite-mode approximation; higher spatial Sobolev norms work for data in the corresponding Sobolev space. There is NO requirement that μ² K_μ⁵→0 for fixed input profiles. The high momenta are deliberately filtered from the genuine unstable band: this is not an unfiltered AL/graviton vacuum.

Uniformity over ALL normalized profiles in the band is stronger. For 0<τ₀<∞, operator-norm accuracy uniform on |τ|≤τ₀ holds iff
    μ² K_μ⁵ → 0     if c₅≠0;
    μ⁴ K_μ⁷ → 0     if c₅=0.
Here K_μ is the largest included periodic wave number up to a bounded lattice rounding. The sup scaled frequency defect is asymptotic to |c₅|μ²K_μ⁵ or c₇μ⁴K_μ⁷, by the Taylor expansion uniform under μK_μ→0. Sufficiency follows from the exponential Lipschitz bound. For necessity choose the outermost allowed Fourier mode and vary τ in [0,τ₀]: a frequency defect bounded away from zero produces a nonvanishing phase discrepancy, regardless of integer phase aliases at an individual time. Thus a cancellation in the actual β-dependent tensor symbol increases the admissible uniform cutoff from o(μ^(−2/5)) to o(μ^(−4/7)) on this same clock. The bounds are for all in-band strain vectors, not a code count or a dimensional-analysis estimate.

## Four separated gravitational images at one known proper time

Define τ_T=L³/(4π² c₃). At τ_T the limiting Fourier phase is exp(2πi m³)=1 and the full comoving waveform revives. At a quarter time its Fourier phase exp(iπm³/2), periodic on m modulo 4, has the exact decomposition
    F(τ_T/4,X) =
       [F₀(X)+F₀(X+L/4)+F₀(X+L/2)−F₀(X+3L/4)]/2.
This finite Fourier identity is checked on all four residue classes. It is a coherent sum with a reversed-strain image, not a probabilistic split chosen by hand. Choose any smooth real pulse supported strictly inside an arc shorter than L/4, with zero mean if removing the homogeneous mode. Its four limiting copies are disjoint, carrying one quarter each of the squared-strain integral or the quadratic gradient norm. The finite graph initial data are the low Fourier projections of this fixed pulse, not an exactly compact and exactly bandlimited function. Strong propagation in H¹ gives convergence of the energy fractions in the four disjoint moving arcs; it also gives signed amplitude in any smooth material-window strain measurement. At actual time τ_T/(4μ²) a GR-only translator would put the whole pulse in just the original comoving arc. At time τ_T/μ² that difference disappears again in the limit.

There is a quantum formulation for finite packets: on positive-frequency right movers the Airy multiplier is a one-particle phase. A real waveform specifies a coherent mean with negative Fourier components supplied by complex conjugation, not an impossible exactly compact one-particle positive-frequency vector. In the fixed reference GR Fock frame, the low-band mismatch from the original canonical kinetic factor is bounded uniformly in time by C_r(μk)² per mode (the exact Bogoliubov expression and s(k) are in the preceding Hessian note). The summed squared mismatch is ≤C μ⁴ K_μ⁵ on the one-dimensional axial sector; it vanishes for both of the sharp uniform Airy cutoffs above. The gauge-reduced finite-graph packet comparison is still taken one mesh and finite interval at a time; no autonomous continuum physical graviton creation or one fixed-ħ prediction is inferred. This long-time IR observable is independent of the strong-field graph tail and of the homogeneous reduced confining-Λ phase calculation.

**Checks.** The Std leaf certifies the cubic, fifth and seventh coefficients by squaring the true frequency series, the four residue phases in real/imaginary integer arithmetic, and the physical lobe-energy fractions. Analytic remainder, topology of convergence and coherent clock statement are explicitly separated.
