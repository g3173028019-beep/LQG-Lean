[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact optimal leakage out of any fixed physical volume band on a late scalar-clock window

In the original coupled negative-exponential model, a finite interval of scalar time cannot confine a zero-constraint state to the first M volumes. The [single-site theorem](lqc-original-smallest-volume-tomography.md) only gave a positive floor at each fixed clock. Its sharp late-clock asymptotic, including its dependence on the *physical reflecting domain*, can be found without a volume cutoff. For fixed M≥1 and R>1 let τ=e^{aφ}∈[T,RT], T→∞. For all unrestricted genuine weak incoming/outgoing traces the least conditional probability of geometric volume N>M satisfies

    inf Pr(N>M | clock)  ∼  A_{1,M}² K_M T^{-4M},
    A_{1,M}=2 β^M √(M+1) (2M+1)!/[4^M M! (M+2)!],
    K_h=(1−R^{−(4h+1)})/[(4h+1)(1−R⁻¹)],       β=c²/q.

This also holds within any regular physical reflection preserving the lowest volume, e.g. any volume-diagonal U. By contrast a real U swapping each j=1,…,M with j+M gives the asymptotic minimum 1/(M+2), an order-one tail even as T→∞. Both statements optimize over *all* allowed incident profiles, including arbitrarily many high volumes; the contrast can also be seen with the same sharp incident e₁. No inference about full LQG or any other matter potential is made.

## Actual all-hop expansion and uniform control against high-volume interference

Use the genuine right equation u''+[D²+τ⁻²B_E]u=0, D=dN, for the same [orthonormal physical lattice](lqc-genuine-volume-neighbor-sideband.md). A fixed parent j and clock sign σ admits an expansion exp(iσdjτ)Σ_{p=0}^P τ^{-p} v_p with v₀=e_j. At each order p, solve

    (D²−d²j²)v_p = 2iσdj(p−1)v_{p−1} − [(p−2)(p−1)+B_E]v_{p−2}.

Negative subscripts denote zero. For each off-resonant volume k≠j the diagonal factor is nonzero. For p≥2 its j-row fixes the as-yet-free central coefficient v_{p−1,j}. The unused final central value may be set to zero. All coefficients are finitely supported with |k−j|≤floor(p/2). The actual full residual, including both neighbor rows outside the chosen trial expansion, is O(τ^{−P−1}) in the true K norm. Backward correction with the strict propagator is O(τ^{−P}) in X₁, and has exactly zero asymptotic inputs. Taking P=2h+1 thus computes the correct leading exit amplitude h steps away with O(τ^{−2h−1}) error on the *entire* outside band, not just at its first site. The coefficients before applying this error bound grow with fixed j,h; their uniformity is required only for the finitely many parents j≤M.

The first arrival at site j+h occurs at p=2h. Only the outward off-diagonal link of B_E contributes then. Consequently, independently of σ and E,

    A_{j,0}=1,
    A_{j,h}=A_{j,h−1} β (j+h−½)√[(j+h)(j+h−1)]/[h(2j+h)].

All A are positive. At j=1 the product telescopes to the factorial formula above. In particular A_{1,1}²=β²/2, A_{1,2}²=75β⁴/256. The quadratic detuning and volume weights here are those of Θ, not an arbitrary oscillator chain.

Use the window-normalized L²(dτ) norm with weight Tτ⁻²/(1−R⁻¹), so the factor between the original scalar and this measure is common to all conditional probabilities. Split the entire two-sign trace into its low (j≤M) and high (j>M) parts h_L,h_H. Define d_j=M+1−j and

    w_j(T)=A_{j,d_j}² K_{d_j} T^{−4d_j},   W_L=Σ_{σ,j≤M} w_j |h_{σ,j}|².

The outside waveform due to h_L is, up to error O_M(T⁻¹√W_L), entirely at site M+1, where its leading value is Σ_{σ,j≤M}h_{σ,j} A_{j,d_j} τ^{−2d_j} exp(iσdjτ). Integrating its squared norm gives W_L[1+O_M(T⁻¹)]. Indeed equal frequencies occur only for identical σ,j, and integration by parts controls each distinct-frequency cross term by O_M(T⁻¹) times the geometric mean of its diagonal weights. These are *relative* estimates; an additive O(T⁻¹) would lose the effect being optimized.

For the rough high input h_H the fixed finite set of observed rows k≤M+1 obeys

    u_{H,k}(τ)=h_{+,k} exp(idkτ)+h_{−,k} exp(−idkτ)
                         +O_M(τ⁻¹ ||h_H||)

uniformly over every unknown volume profile. This follows by projecting the exact equation onto each fixed row: (B_E u)_k is bounded by C_M||u|| since the row has only three finite entries, ||u||≤C||h_H|| by weak propagation, and the projected scalar oscillator has zero terminal error and integrable forcing. The established [uniform total clock norm](lqc-weak-right-observability-and-spectral-variation.md), applied at T and RT, gives total mass [1+O_R(T⁻¹)]||h_H||². Hence its outside mass is [1+O_{M,R}(T⁻¹)]||h_H||² (the free amplitudes inside are zero). Its overlap with the low-input leakage above costs at most C_{M,R} T⁻¹√W_L ||h_H||: at site M+1 the free high frequencies differ from every low carrier; elsewhere the low-input error already has the requisite relative factor. This explicitly excludes cancellation by an uncontrolled high-volume tail.

The resulting result for **every** nonzero two-sign trace, uniformly in the trace, is

    Pr(N>M | clock) =
      [||h_H||² + Σ_{σ,j≤M}w_j |h_{σ,j}|²]/||h||² × [1+O_{M,R}(T⁻¹)].

It applies to the original zero wave. The genuine two-sided spectral packets approach each such measurement by taking spectral resolution to zero at each fixed window first; no uniform coupling r(T) of these independent limits is assumed. The smallest unconstrained weight for large T is w₁; this gives the sharp optimal floor and explains the increasing power of T with each further geometric link.

## Which reflecting domains retain that small tail?

Let S be the closed physical subspace of weak sign pairs (L_U* x,x); use its actual number norm on both signs here, not the different conserved signed flux. Let Z_m denote all pairs supported on j≤m. If m₀≤M is the *first* m with S∩Z_m≠{0}, put ρ=min_{h∈S∩Z_{m₀}, ||h||=1} Σ_σ |h_{σ,m₀}|². This finite-dimensional minimum is positive since the preceding intersection is zero. Then

    inf_{matched physical states} Pr(N>M | clock) ∼ ρ w_{m₀}(T).

The upper bound uses an actual minimizer in the intersection. Conversely a sequence with escape at most C w_{m₀} must lose all trace mass above m₀ because each next weight divided by w_{m₀} diverges, and the rest carries weight one. The finite low-dimensional part then converges subsequentially to a unit vector in the closed S∩Z_{m₀}. This gives the stated liminf. If S∩Z_M={0}, the floor instead tends to 1−||P_{Z_M}|_S||²>0: the projection onto the finite-dimensional Z_M is compact and could have norm one only if it attained an intersection. Thus a state-specific fit cannot generally erase the reflecting-domain distinction.

For the concrete U_M transposing actual normalized volume pairs j↔j+M for 1≤j≤M, and the identity above 2M, a matched pair incident at j has outgoing number amplitude √[j/(j+M)] at j+M. Incidence at j+M has the reciprocal amplitude at j. For either member separately the total number fraction above M is j/(2j+M); components contribute without cross terms because U_M is a permutation. Higher unswapped inputs give fraction one. The minimum j=1 therefore gives 1/(M+2), and the same incident e₁ reaches this contrast with a diagonal domain. For M=1 this distinguishes the order β² K₁/(2T⁴) original gravitational leak from a limiting one-third physical number fraction. The two prescriptions obey the same real current law and the same original evolution on compactly supported tests.

Lean 4.37.1 LQCExponentialOptimalFiniteVolumeLeakage.lean checks the all-step squared coefficient, sample multi-hop amplitudes, actual quadratic detuning, clock factors and optimum permutation fraction. Infinite-dimensional scattering, uniform relative escape estimates, compact-subspace limits and conditional probabilities are analytic.
