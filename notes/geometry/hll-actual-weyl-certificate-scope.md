[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact certificates for the complete chirp response and vacuum constraint-to-tide matrix

`HLLActualWeylChirpJacobian.lean` now verifies the **entire 10×10 derivative** of the ten-dimensional pure-state phase controls, not only lists of Fourier factors. Write ζ=e^(2πi/11). Hold f₀ fixed and remove the last probability row. Clearing a common nonzero i/121, the derivative B_jl at the quadratic chirp is

    Σ_k [ζ^(l²−jl−k²+jk)−ζ^(k²−jk−l²+jl)],   j=0,…,9, l=1,…,10.

For a harmonic n, the affine Weyl branch-difference rows D are `(ζ^{nj}±ζ^{-nj})−(ζ^{10n}±ζ^{-10n})` with the same choice of ± in both terms; the real and imaginary normalizations are nonzero row factors. The derivative to the curvature Fourier coordinates is thus D·B up to those row/global scalings. Because the eleventh cyclotomic polynomial vanishes at 2 modulo 23, evaluation ζ↦2 defines a ring homomorphism from the actual complex cyclotomic integers ℤ[ζ] to F₂₃. In particular a zero complex determinant would map to zero. Lean recomputes every entry of B and D from the actual exponent formulas, and checks an explicit left-inverse identity `inv·D·B=I` in F₂₃ by ordinary kernel reduction. Consequently the full continuous derivative really is nonsingular; there is no numerical rank tolerance, case assumption regarding different eigenvalues, or trust in an external computer algebra calculation. Physical electric and magnetic polarization maps are the invertible left factors already specified.

`HLLActualVacuumWeylConstraintResponse.lean` now computes the actual three-component Ricci + extrinsic electric variation from the common-denominator expression, not simply the determinant of two stipulated numerical columns. If l_i are Kasner numerators, d=l_b−l_c, P the transverse plus pattern, define

    k_i=98(s+1)P_i−d(3l_i−7),   t_i=(7−2l_i)k_i.

Then the computed numerator of δE_i over 3·686(s+1) is `3t_i−Σ_j t_j+49s d(3 axis_i−1)`; these are the full trace subtraction, normalized conformal Lichnerowicz correction and intrinsic Ricci Hessian. The module derives all x,y,z responses, proves the covariant magnetic numerator including the connection term (rather than just the partial derivative curl), and derives the true electric minor for frequencies s and 9s directly from the physical response functions. Only the elliptic constraint/existence, continuum PDE and Hilbert-space transfer remain analytical at this boundary; these two exact finite certificates do not pretend to formalize those analytic theorems.
