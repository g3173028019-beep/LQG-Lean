[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine matter-only pulse tomography of relational Kasner gravity, including a bounded-energy tail

Couple a *homogeneous, minimally coupled massless polymer scalar* to the [actual transverse area-clock Kasner branch](ks-relational-kasner-circle-and-halfline-endpoint.md). Instead of assuming a self-adjoint scalar field, use bounded scalar point holonomies at two different physical area times. A symmetric three-pulse echo measures k/P; a complementary four-pulse commutator measures 1/P, independent of scalar charge. Together they determine the joint probability distribution of the conserved scalar charge k and the gravitational momentum P, including its expansion/contraction sign. They also determine the exact excess logarithmic-volume increment. This is a real scalar-gravity Hamiltonian reduction, not an external parameter-estimation model.

## Constrained clock and observable

Use α=log b, ζ=log c and P=π_ζ. The actual homogeneous scalar adds N k²/(2V) to the Lorentzian gravitational constraint; no field potential is present. On P≠0, introduce T=α, Q=ζ+T/2, π_T=π_α−P/2. Then the equivalent constraint is
  C=π_T−G=0,     G=k²/(κP).
In the chart T,Q this fixes the same geometric clock as in vacuum, with sign of P unaltered; it has added a genuine gravitational/matter interaction. In the physical momentum representation G is self-adjoint multiplication. For the actual full polymer scalar the independent kets |k⟩ have counting inner product and every point holonomy Y(μ) shifts k→k+ℏμ. The physical Hilbert space obtained by translating/averaging the de-densitized C is L²(ℝ,dP)⊗ℓ²(ℝ_discrete,dk), with the measure-zero P=0 excluded. Explicitly, remove multiplication G by the clock-dependent unitary and average −iℏ∂_T on compact tests. There is an analogous regular-scalar version replacing the counting space with L²(dk), but it is not needed. The true evolution between clock surfaces is U(T)=exp(iTG/ℏ); the sign follows −iℏ∂_Tψ=Gψ. We do not invoke an inadmissible unbounded φ operator on the polymer charge space.

On a core away from P=0, Q_T=U(T)† Q U(T)=Q+T k²/(κP²), with Q=iℏ∂_P. Hence after subtracting the deterministic vacuum contribution, the physical logarithmic volume increment has the positive multiplication closure
  D=(log V_{T₂}−log V_{T₁})−3(T₂−T₁)/2=ΔT k²/(κP²),    ΔT>0.
This defines a spectral observable measuring an increment of the relational operators on a common core; it does not prescribe subtracting two successive invasive volume outcomes or two infinite expectation values.

## All measurements can be made with true bounded scalar pulses

Writing Y_T(μ)=U(T)† Y(μ) U(T), its exact ket action at fixed P is
  |k⟩ ↦ exp[iT(k²−(k+ℏμ)²)/(κℏP)] |k+ℏμ⟩.
Consequently the two differently ordered pulses include a genuine μ² recoil:
  Y_{T₂}(μ)Y_{T₁}(−μ)=exp[iΔT(−2μk+ℏμ²)/(κP)].
The symmetric product removes it:
  Y_{T₁}(−μ/2)Y_{T₂}(μ)Y_{T₁}(−μ/2)=exp[−2iμ ΔT k/(κP)].
This is a strongly continuous family of *closed echoes* in μ even though single scalar holonomies are discontinuous in the polymer representation. Its recovered real spectral variable X=−2ΔT k/(κP) gives precisely D=κ X²/(4ΔT). At the same time the four-pulse commutator
  Y_{T₂}(μ)Y_{T₁}(ν)Y_{T₂}(−μ)Y_{T₁}(−ν)=exp[−2iℏ μν ΔT/(κP)]
separates the gravitational momentum, even when the classical scalar charge is zero or its quantum distribution is symmetric. These statements are direct bounded pulse products, with no Baker–Campbell–Hausdorff assumptions on unbounded fields. The two closed echoes are commuting multiplication operators. Vary μ,ν independently across experiments and take the product of the symmetric echo and the group echo; their joint expectations give the characteristic function of (k/P,1/P). The map (P,k)↔(k/P,1/P) is bijective for P≠0, so this determines the full joint *spectral probability measure*, not the wavefunction's relative phases. For a chosen scalar superselection sublattice that forbids arbitrary pulse labels one only has the corresponding restricted probes; the full extended scalar kinematics here does allow all labels. This is a protocol using relational observable products on prepared states, not a claim that ordinary uncontrolled time evolution implements an echo without coherent access to those two-time operators.

## Finite deparametrized energy does not bound log-volume gain in the full polymer representation

There are normalizable states supported **entirely in a compact nonzero spectral band of G**, with all generator moments finite, but with infinite mean D. The explicit example uses just countably many allowed charges: choose k_n=2⁻ⁿ in fixed units, n≥1; conditional on that charge choose a normalized smooth gravitational momentum packet supported on k_n²<P<2k_n², and assign probability 3·4⁻ⁿ to it. The disjoint component probabilities sum to one. On the entire support 1/(2κ)≤G≤1/κ, while on charge n one has D≥ΔT·4ⁿ/(4κ). Summing the nonnegative contributions proves divergence. The spectral tail lies between positive constants times 1/d for large D-threshold d, from the geometric weights and bounds on P. All pulses above nonetheless remain perfectly bounded. This does not assert that such a state has sharply localized initial conjugate volume. Conversely on any fixed charge lattice with a positive minimum |k| among its occupied nonzero charges, a bounded G band *does* bound D=(κΔT)G²/k² there; k=0 contributes zero. Thus suppressing tiny allowed charges can hide an actual physical-state-domain distinction.

**Verification.** KSKasnerEcho proves both ordered pulse actions, full recoil cancellation, the inverse-P group commutator and the geometric increment identity for arbitrary data after denominator clearing. Constraint reduction, physical Hilbert space, spectral tomography and the infinite tail are analytical. No inhomogeneous matter, generic Einstein evolution or full LQG physical-state assertion is made.