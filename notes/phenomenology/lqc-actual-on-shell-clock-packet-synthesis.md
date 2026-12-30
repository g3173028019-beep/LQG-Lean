[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine narrow spectral packets synthesize prescribed physical clock waves

The [positive spectral representation](lqc-actual-positive-band-density-and-threshold.md) can be used both ways. This constructs actual normalizable states of the selected global A_U with small *absolute* constraint residual and measurable geometric amplitudes in the original volume-and-scalar variables. It is not a reinterpretation of the labels of an arbitrary multiplicity-space isomorphism as geometric volume. The construction is explicit in terms of the measured anchor density and original clock propagation.

Use one reference clock window, L, J(E), the actual positive density S(E), and the spectral map F↦S(E)^{1/2} B_F(E) from the earlier notes. Put

    L_U=D^{1/2}U D^{−1/2},     C(g₊,g₋)=L_U g₊+g₋,
    T₀=D^{−1/2}U*D^{−1/2},    T(E)=T₀ J(E).

For every small E>0 (up to null sets) the proved lower bound is S(E)≥c√E T(E)*T(E). Its precise implication for *unbounded* inverse square roots is

    T(E)*v ∈ Dom S(E)^{−1/2},    ∥S(E)^{−1/2}T(E)*v∥≤c⁻¹ᐟ² E⁻¹ᐟ⁴∥v∥.

Indeed S(E)^{1/2}ξ↦T(E)ξ is bounded by the quadratic inequality on the dense range, hence extends; take its adjoint. Measurability follows by taking bounded inverse regularizations (S+δI)^{−1/2} and their fiberwise limits. This argument does not pretend that S(E) has a bounded inverse at a fixed energy in all volume channels.

For any strict matched right trace g=(g₊,g₋) one has g₋=t∈K₁, g₊=L_U* t, equivalently the fluxes satisfy D^{1/2}g₋=U D^{1/2}g₊. Conversely C* t produces all such pairs. Write t=T₀* v: this is possible for **every** t∈K₁, since D⁻¹ᐟ²:K→K_{1/2} and D⁻¹ᐟ²:K_{1/2}→K₁ are isomorphisms in the corresponding norms, and U maps K_{1/2} boundedly onto itself. One may take ∥v∥≤C_U∥t∥_{K₁}.

For 0<ε<ρ fixed sufficiently small prepare the following measurable vector in the whole positive-energy representation, zero on the other spectrum:

    X̂_ε(v;E)=ε⁻¹ 1_(0,ε)(E) S(E)^{−1/2} T(E)*v.

Its inverse spectral transform X_ε is an actual global auxiliary vector in Dom A, and

    ∥X_ε∥≤C ε⁻³ᐟ⁴∥v∥,     ∥A X_ε∥≤C ε¹ᐟ⁴∥v∥.

The second bound is absolute, not relative to a diverging norm. These vectors can be approximated by bounded energy filters on the anchor inputs using the spectral representation and its cyclicity; no assumption of existence of S(0) is required. They generally depend on U, the desired trace and the measured anchor S(E); they are not a single unmodified source for comparing two domains.

## Exact identity in the original scalar and volume variables

For sources supported on a finite scalar interval I write P_{E,I} for the original homogeneous clock wave map at E with fixed right traces. At real E the same mixed Green identity as at zero gives p_E=P_{E,I}*F: for any test trace compare it to the E-retarded solution and the past-zero current. It agrees with P*((I−E R_T)⁻¹F) by the forced zero-energy identity. Thus B_{I,E}=J(E)⁻¹ C P_{E,I}*. Pairing any original compact source with X_ε cancels the two square-root factors. Moreover B_{I,E}* T(E)*v=P_{E,I} C* t, because the two J(E)* factors cancel exactly. Hence the equality of actual K-valued clock fields is

    X_ε|_I = ε⁻¹ ∫₀^ε Ψ_E^g|_I dE,              g=(L_U* t,t),

where Ψ_E^g is the genuine homogeneous solution, with all coupled volumes, having **the same** two right traces g at every energy in the superposition. The equality holds on every finite interval and on any entire scalar future half-line: the latter follows by the bounded tail Poisson map, approximation of arbitrary H_T test sources by compact intervals, and the uniform true fixed-trace right propagation. It is an equality of Hilbert-space functions, not an analogy between scattering coordinates.

The fixed-trace wave depends analytically on E throughout each finite clock collar and on every such future tail in original H_T. Equivalently use the true backward Volterra evolution, gaining a strong degree on varying E. Thus X_ε→Ψ₀^g locally in the original physical K-valued clock waveform, with O_I(ε∥t∥_{K₁}) error; strong Cauchy pairs converge in X₁ uniformly at finite clocks as well. In particular these particular spectral cutoffs converge to the desired true on-shell solution, even though the latter is **not** an auxiliary zero eigenvector. More generally the same wavepacket formula, with an integrable scalar energy envelope instead of the normalized box, preserves its prescribed trace up to the integral of that envelope.

For a bounded geometric volume effect 0≤D_M≤I (e.g. the true PVM for n in M), the conditional readout using the same finite scalar window I obeys

    ∫_I <X_ε,D_M X_ε> dφ / ∫_I∥X_ε∥² dφ
       → ∫_I <Ψ₀^g,D_M Ψ₀^g> dφ / ∫_I∥Ψ₀^g∥² dφ.

The denominator is positive for nonzero g by finite clock observability; the convergence follows in trace norm for the integrated rank-one density, with O_I(ε) error for fixed g. This is an ordinary geometric measurement on the original volume coordinates rather than multiplication on an abstract fiber. Near the future endpoint the established trace formula then reads the physical incident/reflected channels of Ψ₀^g. In particular the allowed regular volume-mixing reflections found previously now have actual normalizable positive-band approximants realizing their on-shell conditional responses, not just formal homogeneous waves.

The conditional nature matters. For a nonzero target the scalar-window norm of X_ε stays bounded below while the [signed-window bound](lqc-two-sided-threshold-and-fractional-rigging.md) gives ∥1_I 1_(0,ε)(A)∥≤C_I ε¹ᐟ⁴. Hence ∥X_ε∥≥c_{I,g} ε⁻¹ᐟ⁴. Normalizing these global packets preserves the conditional result, but their *absolute* probability of lying in a fixed finite scalar window tends to zero, bounded above by C_I ε¹ᐟ² (and below for this constructed family by c_{I,g} ε³ᐟ²). No high-success-probability detector or globally normalizable physical point state is implied.

The targeted Lean 4.37.1 leaf `LQCExponentialOnShellClockPacketSynthesis.lean` verifies the exact calibration cancellations, strict-trace surjectivity algebra, residual power and invariance of the conditional measurement under normalization. Spectral density factorization, actual propagated equalities and convergence are analytic.
