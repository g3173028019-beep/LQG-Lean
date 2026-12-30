[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Stronger Planck hierarchy for actual local connection curvature resolution, using the exact physical SU(2) pulse

The previous exact mixed Gram/triple scale theorem required fundamental area much smaller than the true face area to obtain complete deterministic local triad geometry. Resolving the actual shrinking-loop curvature together with its natural curvature-contracted physical flux probes imposes a still stronger hierarchy. This follows from the EXACT original gauge-invariant Wilson/self-axis flux pulse (not semiclassical commutator expansion), and uses only Born concentration in probability even for unbounded mixed-flux probes with uncontrolled moments. It applies to any actual original HLL evolved state. It does not assert a necessary condition for a different coarse-grained estimator which never measures these particular local mixed observables.

## Specify the actual curvature and mixed physical flux at a shrinking plaquette

Take an elementary positively oriented cubic plaquette L with base vertex o and physical edge spacing d_n→0 in a fixed regular continuum geometry (or a variable curvature-scale regime explicitly described below). Its normalized Wilson half trace W=Tr(h_L)/2 is bounded multiplication. Write h_L=W I+2τ·v_L with generators τ_a=−iσ_a/2, so |v_L|²=1−W². For a true smooth regular AB connection with nonzero curvature contraction at that plaquette, the actual classical holonomy has v_L=d_n² b_n+o(d_n²) in a local orthonormal physical chart, with b_n→b_*≠0 at fixed nonzero curvature. This follows from the ordinary ordered small-loop curvature expansion including the compatible spin connection and extrinsic term in the physical AB connection; we are resolving that actual connection's curvature, not declaring it equal to a spacetime Riemann component. Thus

    (1−W_class)/d_n⁴ → |b_*|²/2 = c_*>0.

Only one oriented source edge e of the loop is needed, at its basepoint or with previous prefix transport as established in canonical-dust-resolved-wilson-flux-pulse.md. Define F as the actual gauge-invariant self-axis physical flux v_L·Ad(prefix) p_e, symmetrically ordered in its quantum representation. In regular nondegenerate geometry p_e=d_n² j_e+o(d_n²); the natural physical mixed area scale is r_n=d_n⁴ in fixed curvature units. The classical F/r_n has a finite limiting target f_* (it may vanish, e.g. when the curvature direction is perpendicular to this loop edge's flux; that case is not excluded by our argument). The mixed contribution is necessary if one claims a deterministic resolved joint connection/triad geometry in all these natural local holonomy/physical flux tests, not just separate coarse averages. In particular vanishing target for a projected curvature component requires its quantum fluctuations to vanish at that normalization, not merely its expectation.

For clarity use the true physical fundamental coefficient λ_n>0 in the source flux commutator, λ_n=ħ_n ξ with fixed ξ>0 according to the chosen gravitational normalization (β positive, orientation selected as before). The exact smooth complete half-density gauge-invariant flux flow on the actual finite graph has, at every λ_n, the functional-calculus identity

    U_s = exp(−is Fhat/ħ_n),     t=tanh(ξ s/2),
    U_s^* What U_s=(What+t)/(1+t What).

All this follows from the exact finite group derivative [Fhat,What]=−iλ_n(1−What²)/2 on its smooth core and the complete first-order flow, already proved globally in the earlier pulse result. No concentration assumption needed to derive it. In particular the law for the tiny Wilson deficit follows exactly on the full untruncated holonomy Hilbert space:

    U_s^*(1−What)U_s = (1−What)(1−t)/(1+t What).                 (1)

The denominator is bounded away from zero for fixed finite |t|<1.

## Rigorous necessary joint scale by contradiction, without a variance estimate

Let ρ_n be any sequence of normal states (including mixed, arbitrary high-spin tails or arbitrarily entangled spectators) after the actual original quantum proper-time histories. Suppose their separate Born laws have BOTH

    Y_n=(1−What)/d_n⁴ → c_*>0      in probability,
    Z_n=Fhat/r_n → f_n             in probability of vanishing error,

with r_n=d_n⁴ in the fixed curvature units, f_n the specified finite classical centers. Separate measurements suffice. We do NOT assume joint commutativity, or convergence of unbounded moments of either normalized operator. The actual Fhat is self-adjoint on its globally complete smooth-flow realization.

If λ_n/r_n does not tend to zero, take a subsequence with λ_n/r_n≥ε>0. Fix any τ>0 and choose the dimensionless phase parameter θ_n=2τ r_n/λ_n, which stays uniformly bounded. The genuine unitary V_n=exp(−iθ_n Z_n) is exactly U_s with s=θ_n ħ_n/r_n=2τ/ξ. Hence its finite Möbius parameter is the same t=tanh τ∈(0,1) on each graph. But the Born concentration of Z_n gives

    ||[V_n−exp(−iθ_n f_n) I] ρ_n^(1/2)||_HS →0.

Indeed inside any tolerance η about f_n the phase difference is ≤|θ_n|η, and outside it is ≤2; bound the integral and send the bad probability and η to zero. This works for an unbounded Z_n without moment assumptions, for variable bounded θ_n and even without assuming a fixed bounded phase value f_nθ_n. Thus the actual phase pulse cannot change the Born law of ANY bounded detector by more than o(1), including a bounded continuous function of the graph-dependent Y_n. This follows from the trace-norm contraction for purifications (or direct Hilbert-Schmidt Cauchy-Schwarz on the two terms in V_n ρ V_n^*−ρ).

On the other hand the exact identity (1) gives

    V_n^* Y_n V_n = Y_n (1−t)/(1+t What)
                  = Y_n (1−t)/(1+t−t d_n⁴Y_n).

Since Y_n concentrates on c_* and What→1 in probability, this new law concentrates on c_*(1−t)/(1+t)≠c_*. An ordinary bounded continuous detector separating these two fixed numbers contradicts the previous trace-norm invariance. Therefore NECESSARILY

    λ_n/r_n →0, i.e. λ_n/d_n⁴→0 in the chosen fixed curvature units.   (2)

This is genuinely stricter than the earlier triad-only normalized face-scale condition λ_n/d_n²→0. The proof uses a finite exact physical pulse identity rather than a Poisson-bracket approximation or Robertson estimate containing potentially divergent high-spin variances. It is an operational uncertainty of the original gauge-invariant SU(2) curvature/physical-flux observables. It applies at any measured time of the original true HLL evolution, fixed graph n and λ_n prior to limit. If the classical curvature target vanishes, c_*=0 and the contradiction does not follow; flat sectors legitimately have a different resolution requirement. No assertion that (2) is sufficient for the full quantum-to-GR dynamics or all derivative readouts is made.

## Physical curvature radius scaling and distinction from fixed-Planck coarse probes

Restore a positive physical connection curvature radius R_n so the actual plaquette curvature is comparable to R_n^-2 times a fixed nonzero dimensionless tensor and d_n/R_n→0. Its deficit scale is now w_n=d_n⁴/R_n⁴, and the curvature-contracted physical flux scale is r_n=d_n⁴/R_n² (physical area). Normalizing Y=(1−W)/w_n gives the same finite nonzero curvature target. The entire exact proof above goes through with those two scales (the denominator involves w_nY_n rather than d_n⁴Y_n); bounded phase parameters are chosen from λ_n/r_n. Consequently the required physical hierarchy is

    λ_n R_n²/d_n⁴ →0,      d_n/R_n→0.

With λ_n of order Planck length squared, the stronger local joint curvature condition is the window sqrt(ℓ_P R_n) ≪ d_n ≪ R_n. Ordinary local triad concentration alone only requires ℓ_P≪d_n. At fixed finite R and fixed Planck length, simultaneous zero-error local curvature/triad/mixed-flux concentration with finer physical d is impossible under these tests. On a sufficiently large weak-curvature geometry there can nevertheless be a substantial physical approximation window; a genuine scale-dependent semiclassical limit can make R_n grow relative to ℓ_P, or let the effective ħ_n decrease. The bound is for the specified elementary plaquette and its local actual transported flux probe. It does not rule out coarse curvature estimators which aggregate many loops in a different operator and no longer satisfy the same single-loop pulse identity, or finite-accuracy quantum gravity at fixed physical scales.

This establishes a concrete necessary physical scale for the previously proved original nonuniform Einstein–Gaussian readouts: their genuine local noncentral AB curvature and normalized mixed flux cannot be jointly determined to zero width at a fixed Planck area by refinement alone. The existing diagonal ħ_n choice can satisfy this hierarchy, but a sufficient uniform dynamic error rate still requires additional original root propagation estimates. It is not evidence against the original underlying theory.

**Proof scope:** stock Lean verifies exact scaled deficit transformation, nonzero contrast, bounded phase selection and physical scale arithmetic. The actual self-adjoint pulse, mixed-state bounded Born probability argument and curvature expansion/scale application are analytic proofs above.
