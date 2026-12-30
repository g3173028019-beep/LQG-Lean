[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The actual same-slice Barbero/triad data of an exterior Schwarzschild axial graviton, including its ADM symplectic weight

This fills the physical step *before* the parity/Fock map: on the Schwarzschild exterior there is an explicit onto map from gauge-reduced vacuum axial geometry to both master Cauchy quadratures. The master **configuration** is a transported-flux measurement of signed mixed extrinsic curvature; its vacuum **time derivative** comes instead from the purely spatial metric and its radial derivative. The ADM momentum constraint fixes the remaining axial extrinsic component. The reduced symplectic normalization follows by calculation, without assuming that the Regge–Wheeler variable is already the physically normalized waveform.

## Fixed conventions and actual geometric readouts

Take the static exterior slice q=f^−1 dr²+r²dΩ², f=1−2M/r, lapse √f, shift zero, K=0, κ=8πG, sign K=+½ Lie_n q. Work in a real spherical harmonic ℓ,m with ℓ≥2, L=ℓ(ℓ+1), n=(L−2)/2. Choose unit-normalized scalar Y and odd vector/tensor X_A, X_AB=(D_A X_B+D_B X_A)/2. Their norms are L and nL respectively, with D_B X^B{}_A=−n X_A. We use ε_tr=+1 in the static two-metric, hence ε^tr=−1 and t^a=−ε^ab∂_b r is the future Killing vector.

Write δg_tA=h_t X_A, δq_rA=h_r X_A, δq_AB=h₂ X_AB, δK_rA=k_r X_A, δK_AB=k₂ X_AB. A radial odd spatial gauge transformation with covariant angular component ξ X_A gives h_r→h_r−ξ′+2ξ/r, h₂→h₂−2ξ; time-dependent gauge also gives h_t→h_t−dot ξ. Thus H_r=h_r−h₂′/2+h₂/r is invariant. Spatial TT gauge need **not** be imposed. In turn the ADM extrinsic formula yields

    2√f k_r=dot h_r−h_t′+2 h_t/r.

The final term is the sum of the two distinct spherical mixed Christoffel terms in D_r β_A+D_A β_r; dropping either gives a wrong result even in the vacuum sector. This signed combination is also unchanged by arbitrary time-dependent odd gauge. The covariant Cunningham–Price–Moncrief definition and its vacuum Einstein relation to the Regge–Wheeler variable then give exactly

    Ψ=−2r√f k_r/n,                    dot Ψ=2f H_r/r.              (1)

These conventions match [Martel and Poisson, §§ V.1–V.3](https://arxiv.org/abs/gr-qc/0502028), specifically Eqs. (5.13), (5.17) and (5.18) in the PDF. The second equality uses the vacuum perturbation equations; with sources the r_a P^a term from their Eq. (5.18) must be retained. Simply calling Ψ_RW=dot Ψ/2 the waveform would lose the distinction between the two quadratures.

Both right sides in (1) can be measured on one specified time slice. For the metric part take Gram products of sufficiently small spatial triad fluxes; E^a_i E^b_i=det(q) q^ab, and the odd perturbation is trace-free, so its inverse-metric variation is algebraic in these intrinsic Grams. Obtain the r-derivative of h₂ via neighboring shells or integrate by parts against a compact radial test. For the extrinsic part compute the difference between relative endpoint flux Gram transports using the actual A and using the intrinsic Γ(E). In a spatial parallel frame along the infinitesimal arm, the signed first difference is (v×u)·(A−Γ)(e)=γ(v×u)·K(e); coframe and endpoint variations multiplying the common background transport cancel. This remains true on the nonflat Schwarzschild spatial connection: first take the infinitesimal comparison in a common Γ-parallel frame, not by setting the finite-loop spin connection to zero. Suitable radial/tangential normals extract K_rA; the background K=0 makes the linear frame/rod corrections to this component vanish. In the local orthonormal radial and spherical screen frame the axial coefficient of δK_hat(r)hat(A) is √f k_r/r, so Ψ is precisely −2r²/n times the angular projection of this *physical* mixed tensor. No uncalibrated lapse divergence or charged spin frame is inserted into this readout. The angular tensors and slicing are marked; this is a gauge-invariant linearized reduced observable, not an unsmeared nonlinear AL operator on generalized triads.

## The real ADM constraint and normalization

The axial scalar (Hamiltonian) constraint vanishes identically by odd parity at first order on this static background. The angular momentum constraint D_b δK^b{}_A=0 is not empty. Using the radial volume factor r²/√f and the above unit-sphere divergence identity gives

    n k₂=√f (r²√f k_r)′.                                         (2)

For compact radial supports or justified vanishing boundary terms, the linearized ADM canonical one-form π^ab δq_ab, π^ab=√q(K^ab−q^ab K)/(2κ), integrated over the sphere is

    Θ=L/(2κ) ∫dr [2u δh_r + n k₂/(r²√f) δh₂],       u=√f k_r.

Equation (2) makes the second coefficient u′+2u/r. Integration by parts gives Θ=(L/κ)∫dr u δH_r, plus the explicit boundary term L[u δh₂]/(2κ); a finite wall without compatible boundary conditions must not silently discard the latter. Substituting (1), dr/f=dx for tortoise x,

    Θ=−(Ln/(4κ))∫dx Ψ δ(dot Ψ)
      ≡ (Ln/(4κ))∫dx dot Ψ δΨ

up to an exact field-space derivative. Hence the actual physical master normalization for this unit-normalized real harmonic is

    C_ℓ=Ln/(4κ)=(ℓ−1)ℓ(ℓ+1)(ℓ+2)/(64πG).

The energy-normalized field and momentum in the exterior parity note are Φ=√C_ℓ Ψ and P=√C_ℓ dot Ψ for the axial waveform, not an arbitrary scalar-field guess. Harmonic normalization and counting of complex conjugate m partners must be adjusted together if a complex basis is used.

This map is onto for compact smooth reduced Cauchy data away from the horizon, not merely a one-sided invariant. Given Ψ,v=dot Ψ choose h₂=0, h_r=r v/(2f), k_r=−n Ψ/(2r√f), k₂=−√f (r Ψ)′/2. Then (2) holds identically, (1) recovers the starting pair, and angular gauge shifts generate all the equivalent representatives. The lapse/shift perturbation h_t is not extra free master data. This explicitly realizes every tested compact master quadrature by same-slice geometric information.

## True Fock-domain bridge and its limits

The physical evolution is Ψ̈+H_RW Ψ=0 as in the preceding note. The gapless spectrum does not obstruct compactly smeared geometric Weyls here: on any compact exterior support V_RW>0. Thus for compactly supported test g, |〈g,v〉|≤||g/sqrt(V_RW)|| ||H_RW^(1/2)v||. By spectral duality g lies in the domain of H_RW^(−1/2) and hence also H_RW^(−1/4); smooth compact g lies in the positive fractional domains too. No fictitious mass gap or horizon boundary cutoff is needed to define these energy-normalized Weyl displacements in the positive-frequency Fock representation. Compact tests form the usual dense local radiative class. This supplies actual physical content for application of the nonlocal normalized parity unitary, not a statement that arbitrary unsmeared metric or volume operators have finite Fock variance. ℓ=0,1 charges, matter sources, horizon-crossing coordinate reconstructions and full nonlinear LQG constraint quantization are outside the result.

**Verification.** ALSchwarzschildAxialGeometry.lean checks cancellation under arbitrary odd radial/time gauges, the local one-form boundary remainder, canonical signed exchange, full ℓ polynomial, and explicit reconstruction obeying (2). The ADM reduction, angular identities, physical master equation and Weyl-domain argument are analytical; no full nonlinear Einstein equation has been kernel formalized by this leaf.
