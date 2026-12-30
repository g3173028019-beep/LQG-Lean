[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full signed shallow threshold tangents and a fixed-domain positive log-resolution rigging

The [genuine fixed-domain shallow log-periodic threshold](lqc-shallow-fixed-domain-log-periodic-zero-spectrum.md) proved nonconvergence of ordinary bare sharp/Abel/Gaussian averages for selected original tightly controlled sources. We can now identify their **complete signed near-zero spectral tangent**, not merely a scalar Abel oscillation, and obtain one positive normalizable physical completion in a single fixed full-line realization by average over one natural logarithmic energy-resolution period. No randomization of the reflecting domain is necessary for this second positive construction. It includes the negative energy side and makes precise an important distinction: a tangent spectral atom is concentration under zooming on the energy threshold, not by itself a point eigenvalue of the original Hamiltonian at nonzero energy.

## The genuine fixed-domain Weyl function throughout the upper half-plane

Retain the actual 0<ρ=a/c<1 coupled original model, mode ν=jπ/atanh ρ, its real cutoff quadratures w=ζ U and v=ζ V, κ=W(U,V)>0, and fixed self-adjoint A_∞ containing w. Keep the same fixed compact-clock probes k=C*v and h=C*w. In this section the complex spectral variable is r z, r↓0, fixed Im z>0. Use the exact trial in the preceding threshold proof with the Bessel argument w_r=√(−r z), branch Re w_r>0, and μ=√r. All bounds used there remain valid: the nonreal ray is fixed in the open right half-plane; its Bessel connection coefficients have finite r-independent nonzero moduli, differentiated small-argument bounds and exponential decay at large μs. The first soft-wall displacement, T_m=μ^(−4/5) power-separated match, original K residual conversion and compact-domain comparison are unchanged. Constants may depend on fixed z, not r. In particular residual remains o(μ). Also

    ||R_∞(r z)k|| ≤ C_z r^−1/2,

by comparing its positive spectral kernel pointwise to the centered (E²+r²)^−1 kernel and using the actual previously proved linear-mass/Abel bound for this source. Thus the true defect/Weyl comparison, rather than just the radial Bessel problem, gives

    m(r z) = iκ [1+exp(iθ_r)(−z)^−iν] /
                  [1−exp(iθ_r)(−z)^−iν] +o_z(1),
    θ_r = arg[Γ(iν)/Γ(−iν)] +2ν log2 −ν log r,

with Log(−z) in the lower half-plane. This is the literal true original full-line Weyl function on the shrinking two-dimensional energy region considered at each fixed complex z; no uniform proximity to the real axis is assumed. Positive reference source m_k=<k,R_∞k> differs by the real constant <v,k>+o(1).

## Unique signed spectral tangent along any limiting log phase

Let μ_k be the spectral measure of the original real reference A_∞ on the single fixed actual source k. Its linear central mass bound μ_k([-s,s])≤C s for small s was previously proved without a threshold limit. Rescale to σ_r(B)=r^−1 μ_k(r B) on the **signed** real line. Suppose θ_r→θ mod 2π along a sequence. The mass bound gives local vague compactness; for its imaginary resolvent kernels tail control is uniform by doubled annuli, as in the prior positive Stieltjes argument. Specifically outside |E|>R in the rescaled variable up to a fixed original energy radius the kernel tail is O_z(1/R); outside that radius the original finite total contributes O_z(r). Every vague limit therefore has imaginary Stieltjes transform exactly Im H_θ(z), where

    H_θ(z)=iκ [1+exp(iθ)(−z)^−iν] /
                  [1−exp(iθ)(−z)^−iν].

Uniqueness of positive Stieltjes measure with the bounded ∫(1+E²)^−1 weight gives a unique tangent σ_θ. It can be identified explicitly on the two real half-lines.

For E>0 the lower-half-plane boundary of Log(−E) has imaginary part −π, so the Cayley variable has modulus q_ν=exp(−πν)<1. The true boundary value is smooth on every compact positive interval. Ordinary local Stieltjes inversion gives the absolutely continuous tangent

    dσ_θ(E) = (κ/π) P_{q_ν}(θ−ν log E) dE,       E>0,

where P_q(α)=(1−q²)/|1−q exp(iα)|² is the usual positive Poisson profile.

For E<0 the boundary modulus is one. H_θ extends holomorphically across any real interval excluding its actual poles, with real values there. Thus its tangent measure vanishes on those intervals. The poles occur at

    E_l = −y_l,       y_l=exp[(θ−2πl)/ν],       l∈ℤ.

They are simple: for R(z)=exp(iθ)(−z)^−iν, R'(−y_l)=iν/y_l, so H_θ(z)=−(2κ y_l/ν)/(z+y_l)+O(1) there. Positivity of the Stieltjes measure identifies exactly the atom of positive mass 2κ y_l/ν. These negative tangent masses and energies have the same ratio exp(−2π/ν) between successive positive l indices. There is no additional atom at zero since H_θ(iτ) stays uniformly bounded for τ>0 (its radius there is exp(−πν/2)<1), so τ Im H_θ(iτ)→0; no singular measure remains supported off the listed poles on the negative line or inside the positive band. The geometric tail of poles towards zero has finite mass locally because their absolute masses form a convergent geometric sum.

This proves the full signed tangent

    σ_θ = (κ/π) P_{q_ν}(θ−ν log E) 1_{E>0} dE
             + (2κ/ν) Σ_l y_l δ_{−y_l}.

In particular for a fixed test interval around one negative rescaled pole, excluding its adjacent poles and with continuity edges, the spectral mass divided by r tends to that pole's explicit positive weight along the chosen log-phase sequence. Thus in the original fixed domain the negative near-zero response can concentrate sharply at geometric scales while the positive tangent is continuous. **A point mass in this rescaled weak limiting measure does not establish a finite-r point eigenvalue**. Narrow continuous spectral components approaching those scales could have the same tangent. We do not infer the full negative spectral type or an exact finite-energy bound-state ladder from this result.

For consistency the imaginary-axis Poisson transform of the two signed pieces gives precisely the earlier Abel Poisson kernel with radius exp(−πν/2); the signed Stieltjes uniqueness is what distinguishes the two pieces and their correctly halved continuum normalization.

## All shallow dilation modes simultaneously under one fixed domain

Use the preceding construction of the true countable dilation modes U_j,V_j with cross Wronskians zero for j≠k, normalized with κ_j=W(U_j,V_j)>0. Choose one real self-adjoint A_∞ containing all w_j=ζ U_j (as in the actual shallow global-mode theorem). The probes k_j=C*(ζ V_j) are fixed in the same compact scalar slab. For each mode the trial comparison above has right trace V_j+λ_j U_j and graph difference from v_j plus λ_j w_j in Dom C_min. Pairing its residual with the actual defect of any other fixed mode i (whose resolvent-norm bound is known on every finite subset) gives off-diagonal Weyl entries tending to zero:

    m_{ij}(r z) = δ_{ij} κ_j i [1+exp(iθ_{j,r})(−z)^−iν_j]/
                                      [1−exp(iθ_{j,r})(−z)^−iν_j] + o_{ij,z}(1).

Indeed ℓ_i(w_j)=κ_j δ_ij, ℓ_i(v_j-related minimum difference)=0 and the defect leg norm is O_z(r^−1/2) while the trial residual is o(√r). The reference matrix <v_i,k_j> is Hermitian by the vanishing V–V current and does not contribute to the positive spectral measure. Hence every finite complex superposition of the fixed k_j has the sum of the corresponding signed tangent measures with weights |b_j|², independently of any uncomputed rough additional domain data outside this actual sector. This uses the genuine coupled reference extension for all the modes at once; no separate diagonal constraint is constructed.

## Fixed-domain ordinary group average with one natural logarithmic resolution period

Since ν_j=jν₁, all phase oscillations share the period in log r

    P=2π/ν₁=2 atanh(a/c)=log[(1+ρ)/(1−ρ)].

This physical scale ratio is that of the actual expanding scalar cavity, not a fitted or energy-dependent matrix correction. Fix the reference A_∞ throughout, and average the energy resolution r uniformly over one logarithmic interval [r e^(−P),r]. Equivalently for any usual normalized energy window K_r(E), use the normalized positive detector

    K̄_r(E)= (1/P) ∫₀^P K_{r exp(−s)}(E) ds.

No reflection is randomized. The signed rescaled measure averaged in this exact way tends to Lebesgue with density κ_j/π for each fixed source k_j. To verify, the individual signed tangents above vary continuously in the limiting phase in the local vague topology: the positive density is smooth with uniform bounds, while the moving atoms have uniformly small total mass near zero, with the remaining finite portion continuous after their geometric centers are relabeled once per circle. Consequently convergence of the actual rescaled measure to its tangent for the current phase holds against each compact continuous test with error →0 (if not, take a subsequence of phases converging to one point and contradict tangent uniqueness and continuity). Uniformly averaging this error on the fixed compact log interval leaves zero. The positive band averages its Poisson profile to 1. On the negative band a single 2π phase sweep translates the logarithmic comb continuously; using dθ=ν_j dy/y for a moving pole of mass 2κ_j y/ν_j gives density κ_j/π dy. Averaging one common P sweeps each mode's angle j full circles, so the same matching quotient holds for every finite superposition.

It follows that the fixed-domain ordinary log-resolution average of the two-sided sharp, Gaussian, and Poisson filters all exists with the *same* bare Gram

    η_log(Σ b_j k_j,Σ d_j k_j) = (1/π) Σ κ_j conjugate(b_j) d_j.

In fact the signed limit controls one-sided normalized smooth energy filters as well: the plus and minus pieces approach the same density after the log average. For the sharp filter use absence of atoms in the averaged Lebesgue tangent; Gaussian and Poisson tails are uniformly handled by the earlier linear central mass bound and the original finite total away from threshold. The same result holds for an alternative ordinary approximate identity with fixed continuous integrable scaled profile and sufficiently controlled tails. This is a genuine positive rigging using only the original fixed full-line spectral projections. It is not the unaveraged ordinary δ(A_∞) limit, which was proved nonexistent on each unmatched k_j.

As before smooth k_j by exp(−A_∞²), adjoin the range of A_∞ on its dense smooth graph, and use the no-zero-atom theorem. Range vectors have zero positive limiting norm for each of these detectors, uniformly over the fixed log interval in resolution; mixed terms vanish. Smoothing does not change the physical class. The resulting dense invariant rigging has a positive countably infinite-dimensional physical completion with normalized basis √(π/κ_j)k_j. This uses one fixed A_∞, a physical past cavity period and the actual compact-clock sources; it requires neither reference Gram inversion nor random boundary phases. No claim that these shallow dilation modes exhaust every physical channel of the full original constraint is made. The full fixed-domain signed spectral type, all compact sources and the critical/steep cases' different asymptotic dynamics remain open beyond the demonstrated sectors.

Lean 4.37.1 LQCExponentialShallowSignedTangentSpectrum.lean certifies the exact pole-residue numerator sign, positive side normalization, log-comb mass ratio, geometric tail and log-average Jacobian factors. The original nonreal-energy matching, full signed Stieltjes tangent uniqueness, and fixed-domain logarithmic rigging are analytic.
