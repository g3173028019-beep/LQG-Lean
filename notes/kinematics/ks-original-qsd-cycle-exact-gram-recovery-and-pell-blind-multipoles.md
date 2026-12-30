[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact physical coarse Gram algebra recovery from true inner fluxes, and a genuine infinite blind-multipole boundary

The preceding original-QSD/Master vector-cycle refinement is an exact positive physical isometry V_z from all high old source intertwiners and comes with exact raw inner flux Gram corrections. Those corrections can now be inverted **using only the actual refined inner Gram observables and the unchanged old middle-color label**, yielding an exact coarse physical geometric algebra on the code. Separately the exact old-only magnetic compression has an infinite family of exact high-spin blind tensor ranks; hence no assertion that the simpler unchanged observable channel preserves all physical information is possible, even arbitrarily far into the high-spin regime.

## True exact reconstruction of the old local Gram

Keep the established normalized physical vector-cycle isometry V_z, old insertion face i, s=j_i(j_i+1), actual wedge endpoint marginal probabilities p_r and pair probabilities p_rs. Let G_rs be the actual old germ magnetic Gram and G'_rs the actual refined inner total-germ Gram, which includes the genuine fundamental endpoint angular generators. Define C(B')=V_z† B' V_z. The exact earlier identities were
    C(G'_ir)=A G_ir −p_r/2+p_ir/4,  A=1−(1−p_i/2)/s, r≠i;
    C(G'_rs)=G_rs+p_s G_ir/(2s)+p_r G_is/(2s)+p_rs/4, r,s≠i, r≠s;
    C(G'_rr)=G_rr+p_r(G_ir/s+3/4), r≠i;
    C(G'_ii)=s−p_i/4.
All factors are c-numbers on the unchanged old middle-color block; the old middle face spin j_i is directly available by its actual protected middle-cut area. For the actual high-only regime j_i≥1 so s≥2; since 0≤p_i≤1, A≥1/2. There is no singular calibration or spectral fitting. Define actual refined operators
    Gtilde_ir = [G'_ir+p_r/2−p_ir/4]/A,
    Gtilde_rs = G'_rs−p_s Gtilde_ir/(2s)−p_r Gtilde_is/(2s)−p_rs/4,
    Gtilde_rr = G'_rr−p_r(Gtilde_ir/s+3/4),
    Gtilde_ii = G'_ii+p_i/4.
Symmetry sets transposed entries. These are concrete linear combinations of the actual refined Hermitian inner Gram operators and the known physical preparation probabilities, not operators defined by arbitrary inverse isometry. Exactly
    C(Gtilde_rs)=G_rs
for every pair on the whole source block, independently of old geometry, entanglement or j, without a semiclassical remainder. Lean checks the exact algebraic inverse and absence of extra terms. This only claims compression, not an exact strong equality of unprojected inner operators or equality of their raw spectra.

Let P=V_zV_z† be the orthogonal projection onto this actual positive physical cycle code. Its range is known to be inside the original positive Master point-zero space. The operator G^code_rs=P Gtilde_rs P is therefore a bounded operator on the actual code (and on the specified finite color block), with
    G^code_rs=V_z G_rs V_z†.
Since V_z†V_z=I, ordered products and commutators of these code operators are exactly the corresponding original old-geometry products and commutators. The stock Lean leaf checks the noncommutative product and commutator identity for arbitrary operator ring elements and an exact retraction. The projection is a specified physical code selection obtained from the original graph/arc isometry; it is not automatically the full Master projection or a proof that raw G'_rs commute with all constraints outside this code.

This gives an exact, implementable algebraic recovery of the old local geometric algebra in the refined physical space from the actual inner pair flux observables. In particular for three distinct old germs,
    Q=J_a·(J_b×J_c)=i[G_ab,G_bc]
with the displayed convention (the epsilon swap gives [G_ab,G_bc]=−iQ). Therefore i[G^code_ab,G^code_bc]=V_z Q V_z† exactly. Applying the true old signed-volume spectral function on the code recovers the entire old volume spectrum and spectral tests, not just moments, even though the raw new AL volume differs as described in the previous packet. Similarly all old area operators and polynomials in pair Casimirs can be recovered. In a fixed four-valent Gauss intertwiner block the actual pair-Casimir algebra can generate the local intertwiner observable algebra as in the established area-algebra completeness result. Thus the mapped finite physical algebra is retained exactly. This is a positive original physical refinement bridge; it uses the old protected color and explicit inner measurements with code compression, not a guessed semiclassical reconstruction. It does not show that the same raw volume observable before and after refinement is identical, that the uncompressed operators preserve the code, or that spatial refinement dynamics have been constructed.

## Exact loss of certain unchanged old-only observable components

The different, simpler old-only compression on this same physical map is the genuine SU2 Casimir channel
    C_i(B)=B−[Σ_a ad_(J_i^a)^2 B]/(2s).
The irreducible rank-ℓ magnetic components at face i, ℓ=0,...,2j_i, have exact multiplier λ_ℓ=1−ℓ(ℓ+1)/(2j_i(j_i+1)). Thus λ_ℓ=0 exactly when
    ℓ(ℓ+1)=2j(j+1)
or equivalently (2ℓ+1)^2−2(2j+1)^2=−1. There are infinitely many physically admissible exact zeros at increasing spins. In integer spin variables the explicit recurrence
    j'=3j+2ℓ+2,
    ℓ'=4j+3ℓ+3
preserves this quadratic relation, starting from (j,ℓ)=(0,0). The first positive pairs are (2,3), (14,20), (84,119), followed by ever larger integers. For every step nonnegative spins remain nonnegative; 2j'−ℓ'=ℓ+2j+1≥0, so ℓ' lies in the true adjoint rank range, and j increases strictly. The recurrence corresponds to multiplying the negative Pell solution by 3+2√2. The Lean leaf proves the exact invariant for arbitrary tower depth, admissibility and strict spin growth, not a finite numerical search. This demonstrates exact magnetic tensor blindness at arbitrarily high spin, while bounded-rank geometric observables are recovered as above.

This is not only a gauge-covariant component example. On an actual old four-valent equal-spin j invariant star, pair one spin i with another old face k in the SU2 singlet (identify the dual via the standard invariant epsilon) and similarly couple the remaining two. All old occupied spins are >1/2 in the positive examples, so this is a genuine original source weak/Master point state. Let {T_m} be a Hilbert–Schmidt orthonormal basis of the rank-ℓ irreducible operator subspace of End(V_j). Its conjugate operators act on the paired dual. The actual old local angular observable
    B_ℓ=Σ_m T_m(J_i)⊗overline{T_m}(J_k)
tensored with identity on the other two legs is gauge invariant by unitarity of the tensor representation; its adjoint equals itself because the operator subspace is closed under adjoints and the basis transformation preserves this sum. On the canonical normalized pair-singlet Ω=d^-1/2 Σ_a e_a⊗bar(e_a), d=2j+1, its expectation is
    Σ_m Tr(T_m T_m†)/d=(2ℓ+1)/(2j+1)>0.
Thus B_ℓ is a genuinely nonzero old gauge-invariant operator on a positive source state, not a color-vector test outside Gauss. A singular-volume guard is unnecessary for this exact algebraic result; it concerns the exact positive high-color source sector, including its general intertwiners. On the blindly compressed refined measurement of that SAME unchanged old magnetic operator, C_i(B_ℓ)=0 exactly for the Pell pairs. In particular every such refined code state gives identically zero signed expectation for this unchanged operator, including the mapped singlet pair which had the above nonzero value.

There is no state-information loss from the isometry itself. The real angular slot retains the missing correlations: the exact physical code operator P Gtilde P realizes all coarse pair Gram observables and their generated products, or more directly any old bounded gauge-invariant B has the physical representative V_z B V_z†. It can be represented blockwise in the actual arc Haar chart by the normalized J sandwich and angular matrix factors |a〉〈b|, with the same operator on each circulation wedge, so no fictitious hidden classical label is required. What fails is the restricted choice of old-only unretuned observable channel. The combination of exact positive physical Gram reconstruction and exact all-high-spin blindness is a concrete boundary for refinement dictionaries: allowing only unchanged old magnetic observables is not sufficient, while an actual inner-geometric calibrated code algebra is provably sufficient on the specified physical sector.

**Grade:** Lean verifies exact inversion of actual inner Gram linear calibrations, arbitrary noncommutative code composition/brackets, and the infinite integer spin/rank zero sequence with admissibility. The true QSD/Master physical isometry, actual inner Gram formulas, adjoint SU2 tensor decomposition and gauge-invariant singlet matrix element supply the physics proof. No claim of a universal exact quantum-gravity coarse-graining map or a solved graph-changing physical dynamics is made.
