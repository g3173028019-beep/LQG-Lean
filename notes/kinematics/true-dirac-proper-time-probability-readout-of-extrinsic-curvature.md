[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A true test Dirac field distinguishes Wilson-blind vacuum extrinsic geometries by its probability acceleration

Do not conflate a Dirac/Pauli operator built directly from the spatial real Barbero connection with the physical four-dimensional covariant Dirac equation. At one slice the latter's normal Hamiltonian, put in its natural fixed half-density Hilbert space, depends on the intrinsic metric and not explicitly on K. In particular the Euclidean-q, flat-A curved vacuum and Minkowski give *exactly the same instantaneous Dirac Hamiltonian*. Their actual short proper-time evolutions nevertheless differ. A position-probability observable at second order in normal proper time reconstructs the missing signed K, without requiring a boundary wave inverse problem or a measurement of a spinor's absolute phase.

## The actual Hamiltonian and its first proper-time derivative

Use a common intrinsic initial spin frame in two smooth geometries with the same q. Take future geodesic-normal observers (lapse one and no shift), retain their common initial material labels, and Fermi parallel transport their spatial triads in time. K=(1/2)∂_T q so ∂_T e_a^i=−K_a{}^b e_b^i. Work on compactly supported smooth test spinors and times before a caustic or boundary is met. The actual Dirac current norm is ∫sqrt(det q) ψ†ψ dx. Define χ=(det q)^(1/4)ψ. The temporal spin connection expansion term tr K/2 cancels its density derivative; on fixed d³x the Hermitian Dirac Hamiltonian is

    H(T)=−i α^a e_a^i [∂_i+Ω_i^q−(1/4)∂_i log det q]+m_D β.

This follows directly from the spin Gauss formula in the Fermi tetrad; cf. [Bär, Gauduchon and Moroianu, generalized cylinders and metric variations of spinors](https://arxiv.org/abs/math/0303095). Here Ω^q is the intrinsic Levi-Civita spin connection, not the SU(2) Barbero connection Γ+γK. The detector below is independent of the test fermion mass m_D.

For an exactly Cartesian Euclidean initial q (so Ω=0 on the entire measured patch), the complete derivative is

    H_dot(0)=i α^a [K_a{}^i ∂_i +(1/2)∂_i K_a{}^i].

For verification, the variation of the spatial spin connection coefficients is ωdot_iab=∂_b K_ia−∂_a K_ib. In α^i Ωdot_i=(1/4)α^i α^a α^b ωdot_iab the completely antisymmetric triple cancels by symmetric K, and the surviving spin term is (1/2)α^a[∂_a tr K−∂_i K_ia]. The half-density term subtracts (1/2) α·d tr K, leaving the displayed Hermitian first-order generator derivative. Consequently the propagators, identical through their order-T term, obey ∂_T²(U_K−U_flat)|₀=−i Hdot_K for smooth compact input. This is a local normal-time statement on actual spacetime backgrounds; no frozen-time operator is misidentified with dynamics.

## Position probability alone gives the signed tensor

Let f be a real bounded smooth material detector function and prepare the same initial spinor packet χ₀ in the two backgrounds. For any q, the exact instantaneous velocity multiplier is i[H,f]=α^a e_a(f). Since H(0) agrees in the two geometries, its double-commutator contribution to the acceleration also agrees, leaving

    d²/dT² (⟨f⟩₁−⟨f⟩₂)|₀
      = −∫ χ₀† α^a χ₀ (K₁−K₂)_a{}^b e_b(f) d³x.

Specifically f_H''=i[Hdot,f]−[H,[H,f]], and every zero-order part of Hdot commutes with scalar f. Thus one need not estimate a lower-order spin connection coefficient to use this formula, and it holds for the non-Euclidean Schwarzschild collars as well. Differences in the ordinary Dirac free-particle acceleration, including any spinor interference term, cancel between the two matched initial preparations. Expectations here are distributions of position relative to the geodesic observer labels, not a statement about the coordinate acceleration of an unmarked spacetime object.

Choose a normalized spin polarization with α^a eigenvalue +1. Anticommutation forces zero expectation of the two other α components. A detector with e_b(f) fixed to the desired row direction near the packet support, and a sequence of smooth packets concentrating at p, then yields −(K₁−K₂)_ab(p). On a curved q it suffices to achieve the desired gradient at p and use smoothness. Three independent prepared currents and three detector gradients calibrate the full K relative to a known comparator; alternatively subtract the explicitly known double commutator of H(0), obtained from q. The absolute phase of χ or of a transition amplitude is not measured. Smooth compact detectors can be chosen to agree with a coordinate near a given interior packet. The shrinking-packet inference is a spatial resolution limit, not a claim of uniform Planck-scale sensitivity or a measured interacting quantum-gravity propagator.

In the explicit intrinsic-Euclidean, pure-gauge Barbero Petrov-I example, γK=diag(1,1/2,−1/3) at the marked center. Against Minkowski a unit e₁ initial current and e₁ detector gradient give acceleration difference −1/γ there despite identical local metric and every initial closed spatial Wilson loop. In the future versus past Schwarzschild constant-C pair, K₁−K₂=2K and tangential currents recover ±u/r even for F_A=0. A classical fixed-lapse geometry and a test Dirac wave are all that are assumed; no Dirac backreaction, full physical Fock space or nonlinear quantum Hamiltonian is asserted.

**Native boundary.** ALDiracNormalMatterReadout uses the actual two-component Pauli actions underlying the four-component α triple, evaluates all nine independent spatial spin-connection derivative rows for arbitrary symmetric K jets, cancels the trace term against the half-density, and checks the detector commutator. Hyperbolic propagator differentiability on smooth interior packets, the covariant spinor identification and the local probability measurements are analytic.
