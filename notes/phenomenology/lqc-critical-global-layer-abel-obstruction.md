[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Why the critical finite-ratio wall layer cannot by itself close the global fixed-source problem

At precisely a=c the genuine limiting critical wall layer has the [explicit Abel compatibility and nonzero finite-ratio physical flux](lqc-critical-wall-abel-return-and-physical-flux.md). It is tempting to iterate that transfer to all earlier scalar clocks and simply declare a critical counterpart of the global shallow dilation or steep null modes. The leading layer has an exact obstruction to that inference: **a nonzero globally localized leading solution with vanishing two radial endpoints and absolutely integrable derivative cannot exist on every past scale**. This is a theorem about a precise proposed limiting sector, not a no-go for the original full critical LQC constraint or for its physical Hilbert space.

## Exact leading scale equation

Use Z for the critical wall variable and the genuine limiting model on finite ratios. In logarithmic scalar scale η=log T and natural radial variable z=Z/√T put U(T,Z)=Q(η,z). The leading equation U_ZZ=2c Z U_TZ becomes

    (1+c z²) Q_zz = 2c z Q_ηz − c z Q_z.

For g=Q_z this is first order, with characteristics carrying the invariant (T(1+c z²)): along increasing η, dz/dη=−(1+c z²)/(2cz), and dg/dη=g/2. Thus a leading solution on all T≥T_* with an ordinary interior derivative can be written

    Q_z(T,z)=√T H(T(1+c z²)).

The characteristic relation is exact for this leading critical layer, not an extrapolation of a free traveling wave from the bulk. Since Q(T,0)=0, if Q(T,∞)=0 as well and its radial derivative is absolutely integrable, then

    0 = ∫₀∞ Q_z(T,z) dz
      = (1/(2√c)) ∫_T∞ H(u)/√(u−T) du       for every T≥T_*.

The same substitution shows ∫_T∞ |H(u)|/√(u−T)du<∞ from precisely the assumed absolute radial derivative integrability. In particular ∫^∞ |H(u)|/√u du is finite. Importantly **ordinary H∈L¹ is not needed**, so the following obstruction is stronger than the naive double-Abel argument.

## Injectivity of the right Abel condition under the weaker tail weight

Let H be locally continuous in the indicated leading class, with the weighted tail bound, and suppose its right Abel transform A(s)=∫_s∞H(u)/√(u−s)du is zero for every s≥T_*. For fixed s<t, integrate A(v)/√(v−s) from v=s to t. The interchange is absolutely valid: on the compact triangle the local H is bounded and beta kernel integrable, and on u>t the truncated inner integral is O_{s,t}(u^−1/2), exactly the available tail weight. Evaluation of the inner beta integral gives

    0=π∫_s^t H(u)du + ∫_t∞ J(s,t,u)H(u)du,
    J(s,t,u)=2 arcsin sqrt[(t−s)/(u−s)].

One cannot simply send t→∞ in this equation without an ordinary L¹ bound. Instead take two fixed starting points s₁<s₂ and subtract their equations for a common t>s₂:

    0=π∫_{s₁}^{s₂}H(u)du
         +∫_t∞ [J(s₁,t,u)−J(s₂,t,u)]H(u)du.

The explicit derivative is |∂_s J|=√(u−t)/[(u−s)√(t−s)] for u>t, bounded by 1/[√(t−s)√(u−s)]. The entire tail difference is therefore bounded by C(s₁,s₂)t^−1/2∫_t∞ |H(u)|/√u du, which tends to zero. Hence ∫_{s₁}^{s₂} H(u)du=0 for every such interval, forcing H=0. The leading layer Q then has zero radial derivative everywhere and its fixed zero wall value makes it identically zero.

This explains why the earlier finite-ratio Abel construction does not have this problem: its nonzero tail outside the chosen finite parameter interval supplies the missing boundary information. Requiring compatibility for *every* arbitrarily early logarithmic scalar scale, while keeping the same isolated radial layer and both endpoint limits zero, would force that tail itself to vanish.

## Consequence for further original critical fixed-source analysis

A nontrivial global asymptotic critical solution cannot be obtained just by taking the proved finite-ratio positive layer and assuming a uniformly isolated complete radial limit for all earlier scales. More precisely, if an actual family of global critical solutions with fixed nonzero original symplectic flux possessed jointly a strong limiting leading layer on all compact natural past-ratio intervals, with both radial endpoint values retained, absolutely integrable radial derivative, and sufficient tightness of actual position/derivative to pass its conserved flux into that one layer, then the theorem would force the layer and its flux to vanish. At least one such localization/tightness or endpoint assumption must fail for a flux-carrying family satisfying the remaining conditions. Contributions from the outer optical region, radial tails, or a more delicate boundary scaling therefore cannot be omitted in a global critical analysis. The theorem does not determine which of these mechanisms is present, nor the bare fixed-compact-source zero spectral measure at the critical slope.

The exact finite-ratio physical wall waves, positive probabilities and nondegenerate limiting current previously constructed remain valid. The obstruction is a controlled mathematical warning against extending them beyond their proved scope, not a refutation of the underlying original LQC theory.

Lean 4.37.1 LQCCriticalGlobalLayerAbelObstruction.lean checks the characteristic invariant and the finite double-Abel subtraction numerator; the weighted Abel injectivity and conditional original-flux implication are analytic.
