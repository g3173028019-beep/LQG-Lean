[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# One genuine color-singlet, same-time fermion measurement reads the nonabelian electric orientation

The Cauchy inverse result reconstructed matrix-valued data in a marked color bundle up to gauge. Here is an actual *gauge-invariant* matter observable in the previously constructed pair of compact homogeneous Einstein–Yang–Mills FLRW solutions. It needs no external color axis, no three additional species, and no local gauge-violating measurement. At the marked slice both have A=0, B=0, identical metric and stress, but electric triples E_i=±u T_i, T_i=σ_i/2.

Take a common translation-invariant pure Hadamard state on each smooth background in the sense of the same preparation class, e.g. homogeneous infinite-order initial adiabatic cuts; different smooth choices do not alter any stated asymptotic coefficient. Use one chirality of the vectorlike massive probe, periodic spatial spin structure. At equal time parallel-transport its color along prescribed spatial paths to a common marked basepoint before projecting onto normalized torus Fourier modes. Here the spatial connection is flat with trivial holonomy, so this identification is path independent; in any other gauge a transported mode transforms only by the same adjoint action at the basepoint. Use the marked orthonormal gravitational frame or its corresponding transformed spin lift. For three distinct momenta p_r=k n_r choose
    (n₁,s₁)=(e_y,−e_z), (n₂,s₂)=(e_z,−e_x), (n₃,s₃)=(e_x,−e_y).
The s's are orthogonal to their n's and s_r·(n_r×E)=E_r. In these finite CAR modes form the bounded Hermitian even bilinears
    O_r^a = c†(p_r)[(s_r·σ)⊗T_a]c(p_r).
They are not individually color singlets. The actual measurement is the Hermitian operator
    D_k = Σ_{a,b,c} ε_{abc} O₁^a O₂^b O₃^c .
Disjoint momentum modes have commuting even algebras. All color rotations at the basepoint act by the same SO(3) matrix on each index; its determinant is +1. Hence D_k as a whole is invariant under every smooth spatial color gauge transformation of the matter and connection together. Averaging over the residual global orientation, if desired, leaves D_k and its moments unchanged. This neutral observable does not require interpreting three frame-dependent one-point functions as physical.

The translation-invariant quasifree state factors on even tests supported in these independent momentum blocks. The mass and background metric terms are color-scalar. Homogeneity and b(t)² flat FLRW give at A=0 the color-traceless projector symbol (in one chiral block)
    σ·(n×E)/(4k²)+O(k⁻³),
with the sign convention of the previous Cauchy calculation. Thus Pauli spin trace 2 and tr(T_aT_b)=δ_ab/2 give k² ⟨O_r^a⟩→E_r^a/4. Multiplying *within the specified state* and contracting its indices, one obtains
    lim k⁶ ⟨D_k⟩ = det(E_i^a)/64 = ±u³/64.
Likewise, suitable differently directed independent blocks and their δ_ab contractions yield color Gram components. Unlike the triple, the Gram data do not fix orientation. It is the filled fermionic Cauchy *state*, not the bare single-slice Dirac Hamiltonian, which carries the electric time derivative. There is no simultaneous measurement of noncommuting components on the same block: D_k itself is one bounded Hermitian operator.

**Noise is finite and large compared to the signal.** At principal order each chirality mode has negative helicity occupied in both colors; s·σ maps it to positive helicity with unit norm. Wick gives ⟨O^a O^b⟩=tr[P B_a(1−P)B_b]→δ_ab/2 at a single block and the mean→0. Distinct-block factorization then gives
    lim Var(D_k)=Σ ε_{abc}²/8=3/4 ,
not a noiseless color sign at arbitrarily high frequency. For the full family of tail modes |p|>K, the opposite Hadamard projections differ at order −2, with squared HS tail O(1/K). The product quasi-free fidelity (or principal-angle product) thus bounds the maximal single-copy discrimination advantage of *any* tail measurement by O(K⁻¹/²); restricting to gauge-invariant measurements cannot increase it. Independent repetitions/state tomography can resolve the nonzero mean. Neither this measurement nor the singularity inverse asserts a single high-energy sample can determine the branch.

Core Lean target proves full simultaneous 3×3 determinant covariance and the exact Pauli/Wick normalization factors. Actual Gauss dressing, quasifree state/default tail comparison and physical EYM background identification are analytic. This works in the marked test-field model; it is not a full interacting gravity–matter quantum state.
