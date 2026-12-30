[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A universal late scalar matter-energy balance across all regular reflecting domains

In this negative-exponential model the scalar potential magnitude at a *fixed* physical volume grows like exp(2aφ). This alone does not tell us the genuine quantum kinetic contribution, the tested total density, or whether any such relation survives the physical endpoint choice. On real on-shell waves of the original full constraint one universal ratio does survive, despite the separately established strong domain dependence of volume counts. All constants below use the original **densitized constraint units** (the rescaling to a particular lapse, Planck units or volume convention is not implicit).

Write t=φ and Ψ''+[Θ+q exp(2at)N²]Ψ=0 on the true K=ℓ²(1/n). Take a real nonnegative smooth compact scalar gate w(t−t₀), not identically zero, T=exp(at₀), and a real nonnegative diagonal volume weight F=F(N). Initially take F=I and any strict physical solution. Define the actual positive tested kinetic magnitude, potential magnitude, and density denominator

    K_w=∫ w ||F^{1/2} ∂t Ψ||² dt,
    V_w=q ∫ w exp(2at) ||N F^{1/2} Ψ||² dt,   D_w=∫ w ||N F^{1/2} Ψ||² dt.

These are number-squared-weighted ensemble expressions when F=I, not pointwise pressure or an instantaneous experiment. With F=N⁻² they are instead ordinary inverse-volume-dressed scalar kinetic density versus potential, with D_w=∫w||Ψ||². The latter observables are defined for **every weak normalizable asymptotic trace**, including number distributions with infinite mean. More generally the rough result holds for bounded diagonal F with sup_n n²F_n<∞.

## The original constraint and clock gate fix the cancellation exactly

Integration by parts in scalar time and the true weak equation give

    K_w−V_w−½∫ w'' ||F^{1/2}Ψ||² dt
        = ∫ w Re <FΨ, ΘΨ> dt.                             (1)

For strict waves and F=I the right side is the positive Θ form. It lies between 0 and 4c² D_w, since the volume staggering (JΨ)_n=(−1)^n Ψ_n sends Θ to 4c²N²−Θ, by its actual neighbor and constant diagonal rows. For the rough inverse-weighted case one must *not* simply declare the right side positive. It is the real Jordan part of FΘ: Θ F and F Θ are bounded on K because the true Θ has three diagonals of order n² and F_n=O(n⁻²). In this case N⁻¹Ψ' belongs to K for every weak physical wave on finite collars. Approximate by smooth data using the actual weak Cauchy bounds to give (1) with genuine nonnegative kinetic and potential quadratic forms and the stated symmetric remaining geometric operator. The ordinary gate w'' term is indispensable: for a plane standing solution it need not vanish even after normalizing and translating the gate to a late scalar time.

Let h_± be the two free-sign geometric number traces of the actual propagated wave and define

    m_F=Σ_{n,σ} F_n |h_{σ,n}|²,          d_F=Σ_{n,σ} n²F_n |h_{σ,n}|²,
    A_−=∫ w(s)e^{−as}ds,                 A_+=∫ w(s)e^{as}ds.

Assume d_F>0. For F=I require h_±∈K₁; for F=N⁻² arbitrary nonzero h give d_F>0 finite. Then, in the same measurement,

    (K_w−V_w−½∫w''||F^{1/2}Ψ||²)/D_w → 2c²,
    (K_w−V_w)/D_w → 2c² + (a²/2) m_F/d_F,
    V_w/(T² D_w),  K_w/(T² D_w) → q A_+ / A_−.

Thus the two divergent positive pieces agree at leading order, and their *difference* has the stated genuine finite limit, not an uncontrolled subtraction of two independent asymptotic series. The constant 2c² is the midpoint of the positive F=I geometric form bound [0,4c²]. For the unsmeared, uncorrected kinetic readout the additional finite gate term carries actual trace information; it must not be called exactly the same constant. The pressure-like *sum* (K_w+V_w)/D_w grows as 2q(A_+/A_−)T². This establishes a quantum relation for tested scalar observables, not a spacetime curvature singularity, a new bounce, or an empirical pressure divergence.

## Proof of the limit and normalizable physical preparations

Put τ=exp(at). The complete original right propagation gives Ψ=τ^{-1/2}[Σ_{σ}exp(iσdNτ)h_σ+o(K)] for weak waves, and similarly in K₁ for strict waves. At t=t₀+s, distinct signed numbers have separated phases d(σn−σ'm)T e^{as}: nonstationary integration against any of the fixed smooth envelopes kills each distinct-frequency cross term. On finite volume support the only surviving terms of the true Θ are precisely its diagonals Θ_nn=2c²n²; off-diagonals at n±1, including across opposite signs, all have nonzero temporal frequency. The finite-volume approximation can then be removed **before interpreting the limit**: with F=I use the positive true form bound and uniform K₁ control, and in the weak case use boundedness of the symmetric FΘ and of N²F together with the uniform K control. Thus

    T D_w → A_− d_F,             T ∫ w Re<FΨ,ΘΨ> → 2c² A_− d_F,
    T ∫ w'' ||F^{1/2}Ψ||² → m_F ∫ w''(s)e^{−as}ds = a² A_− m_F.

Similarly T⁻¹ V_w→q A_+ d_F. Inserting these in the exact (1) proves all three limits. They apply to the flux-matched h_± for **every** admitted U; the cancellation uses no microscopic boundary phase fit. If d_F=0 for a detector supported only in an initially empty set of volumes, smaller gravitational sidebands can instead dominate and this ratio is not asserted.

For arbitrary rough physical input, the [signed normalizable packets Y_r](lqc-physical-wave-from-true-signed-spectrum.md) converge in L² on every fixed clock collar and have ||A Y_r||→0 in global auxiliary norm. The original local graph estimate therefore gives convergence of (Ψ_r,Ψ'_r) in K⊕K₋₁ on compact subintervals: subtract the limiting homogeneous wave and the strict Duhamel solution for its small forcing, then use the finite-window observation bound. Hence the F=N⁻² kinetic and potential measurements in each fixed translated gate genuinely are limits of normalizable constraint-band measurements, not just formal derivatives of a distribution. For strict F=I targets one may use the earlier [strict positive-band synthesis](lqc-actual-on-shell-clock-packet-synthesis.md) which also controls K₁⊕K jets. Shrink the constraint resolution at fixed gate before taking the gate late. Individual global packet normalizations cancel in the tested ratios. We do not infer that the exact local cancellation holds pointwise at every t, where standing-wave interference remains physical.

Lean 4.37.1 LQCExponentialActualMatterEnergyBalance.lean checks the exact derivative numerator for the Ward identity, physical staggered rows, the two weighted orderings, all-volume neighbor phase separation and the finite clock correction. Hilbert quadratic forms, signed/positive spectral packet convergence and the scalar-window limits are analytic.
