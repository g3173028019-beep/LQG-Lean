[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

> **Resolution (independent audit PASS, 2026-12-31):** General conditional argument was unaffected; original concrete vacuum example restored. See [the verified vacuum-only repair](hll-actual-vacuum-outer-bridge.md). The following warning is retained as historical audit, not the final status.

> **Scope correction (CP18, 2026-12-31):** General conditional projection/resolvent argument remains. Any example referring to exhaustive original vacuum classification is PENDING. See [outer endpoint audit](cp18-outer-endpoint-correction.md).

# Original HLL scalar momentum displacement: the complete conditional strong-resolvent and proper-time Zeno reduction

Earlier packets gave explicit original-source singular vacuum states, real finite-time nonzero local geometry, and fixed-area nonzero-volume macroscopic initial data in the true inverse-volume kernel. The remaining analytical obstacle is the actual projected dynamics along coarse wires. Here sharpen the mechanism: at each finite graph, **essential self-adjointness of the actual projected core** suffices for exact strong-resolvent and compact proper-time unitary convergence of the original full high scalar-momentum source to that projected evolution, without a uniform global inverse-volume gap or bounded total Hamiltonian. This supplies a rigorous renormalization implementation condition, not an assumption that the projected dynamics already recovers GR.

## 1. Actual full fast-momentum source and its finite core

Fix the original massless signed source H from Han–Liu (2101.07659v1), zero cosmological constant and scalar potentials, on an arbitrary finite graph under study. Choose the original self-adjoint physical generator extending the Gauss-invariant finite Peter–Weyl/Schwartz core D. Use the actual large scalar momentum Weyl displacement of [the preceding construction](hll-actual-momentum-dressing.md), with real nonresonant material profile χ_v. All D_v preserve edge colors and act on commuting vertex-local magnetic factors. At fixed colors every Gauss intertwiner block of their Hermitian signed inverse-volume word is finite. Select χ_v² for the high-site set S outside the countable union of spectral cancellation hyperplanes; low sites have χ=0. Then
    H_λ = W_λ† H W_λ = H + λ L + λ² A,
    A= (1/2) Σ_v χ_v² D_v,    L=Σ_v χ_v D_v π_v,
exactly on D and with the genuine transported self-adjoint extension. A is the direct-sum self-adjoint finite spectral operator (identity on the scalar factor). Write P=1_{ker A}, Q=1−P. Nonresonance makes P equal to the simultaneous high-site D_v kernels. It preserves D, as does Q; L P=0 on D. A^{-1} on QD is well-defined and returns QD: each vector uses only finitely many physical spin blocks, where every nonzero eigenvalue is separated from zero. This is a **local finite-vector fact**, not a graph-uniform positive bound on the entire nonzero spectrum. For any φ∈D both Hφ,Lφ are in D; Schwartz is preserved by the actual finite scalar polynomial/differential words.

Put K₀=P H P on domain P D in P H. This is densely defined symmetric, with no asserted semiboundedness. In a reflection-symmetric high-site set it also has equal deficiency indices: the original material coordinate reflection R is an actual unitary preserving D, flipping the entire signed source H (Λ=U₁=U₂=0), and preserving the simultaneous high D_v zero conditions up to site permutation. The scalar gradient factors s_i X_i are carried covariantly while the common signed D reverses orientation, just as its kinetic term; both Lorentzian inner K signs cancel and its exterior orientation reverses as before. Hence R P=P R and R K₀ R†=−K₀. The closure of K₀ and its adjoint inherit this domain-preserving relation. R maps the two deficiency spaces unitarily into each other, so K₀ has self-adjoint extensions on the very same projected Hilbert. This uses only the high *site set* symmetry, not reflection-symmetric values of the generic nonresonant χ, since P is their common local kernel. Existence of some extension is NOT essential self-adjointness, nor proof that a chosen arbitrary extension is selected by large λ.

Assume now, as an explicit further mathematical condition, that K=closure(K₀) is self-adjoint on P H (equivalently P D is a core of a self-adjoint realization). We prove the actual Zeno limit under precisely this condition; no regularity of arbitrary H_λ-evolved vectors in the finite core is imposed.

## 2. Genuine graph approximants give both resolvent blocks

For φ∈P D define
    φ_λ=φ−λ^-2 A_Q^{-1} Q H φ ,
with the inverse only on the finite core vector as above. Then φ_λ→φ in norm, and by the actual Weyl identity and L P=0,
    H_λ φ_λ = K₀φ − λ^-1 L A_Q^-1 QHφ − λ^-2 H A_Q^-1 QHφ
             → K₀φ.
Every term is on the original physical finite core; the constants may depend on the chosen φ and finite graph. On the other block for arbitrary w∈Q D choose
    w_λ=λ^-2 A_Q^-1 w .
Then w_λ→0 and (H_λ−z)w_λ→w for every fixed nonreal z, since the leading λ² A term gives exactly w while all other terms are smaller by powers of λ. This second test is what controls the fast complementary block without claiming a globally isolated kernel.

Let R_λ(z)=(H_λ−z)^-1, with the genuine uniform resolvent norm bound 1/|Im z| for every original self-adjoint extension W_λ† H W_λ. For v=(K₀−z)φ on the above projected core, (H_λ−z)φ_λ→v, hence R_λ(z) v→φ. For w∈Q D, the other graph approximant gives R_λ(z) w→0. By essential self-adjointness, (K₀−z)P D is dense in P H; QD is dense in Q H. The uniform resolvent bound and these dense test spaces prove
    R_λ(z)  →  P (K−z)^-1 P       strongly.              (1)
This is a **generalized** strong resolvent convergence onto the projected Hilbert: the limiting operator annihilates Q and is not claimed to be a full Hilbert space SA resolvent there. The proof uses neither uniform boundedness of A^{-1} nor strong commutation of H and A. It also does not depend on the choice of actual original H extension beyond agreement on the specified finite tests.

If K₀ is not known essentially self-adjoint, the graph approximants and convergence on the two indicated ranges remain true, but their projected range need not be dense. One may not conclude (1) on the whole P space, nor choose any SA extension of K₀ and identify it with the λ limit. This explicitly identifies the remaining projected boundary-domain question.

## 3. The actual proper-time unitary limit on P

For continuous functions vanishing at infinity, the resolvent functions generate a norm-dense algebra under sums, products and conjugation. Strong resolvent convergence (1) and uniform boundedness give
    f(H_λ) → P f(K) P strongly,  f∈C₀(R).
To handle the true unitary phases (not vanishing at infinity), fix any φ∈P H. Choose a continuous compact energy cutoff g_M equal to one on a sufficiently large real interval so ||(1−g_M(K))φ|| is as small as desired. Then g_M(H_λ)φ→g_M(K)φ and the missing spectral mass of φ under H_λ is also small. With g_M in place the functions exp(−itE/hbar)g_M(E) depend uniformly continuously on proper t in every compact interval. A finite t-net and the C₀ functional convergence give uniform strong convergence of these cut phases; finally remove the cutoff using only the already established tightness on φ. Thus
    sup_{|t|≤T} || exp(−itH_λ/hbar) φ
                   − exp(−itK/hbar) φ || →0              (2)
for every finite proper interval T. No uniform spectral support or differentiability of the actual propagated state is needed. For any fixed finite-dimensional initial code contained in P, (2) is uniform in its unit sphere by finite-dimensional compactness (take a basis net).

Equations (1)–(2) are a **real original fine Hamiltonian** strong-detuning/Zeno mechanism with actual matter preparation. They use the same physical hbar and proper time, not a relative spectral scaling of t. If at each resolving graph N a projected K_N satisfying the explicit condition is constructed with physical code input and proven fixed-time geometry/dynamics properties, one can choose λ_N sufficiently large to make its actual full-theory proper-time error as small as desired, before any geometric refinement limit. For a fixed finite number of bounded physical probes (including their true relationally dressed versions), the norm convergence transfers their bounded joint-time matrix elements in the usual way. In particular if the projected flow provides fixed absolute macroscopic area, volume and curvature detector laws at T, this theorem would implement that flow in the original fine Hamiltonian rather than merely define a blocked generator. Unbounded observable expectation/variance transfer requires additional uniform integrability, as the previous packets carefully separated. Equation (2) alone gives convergence of probabilities of bounded event projectors and normalized states.

The result is independent of the earlier weak-core finite Taylor approximation; that approximation already gives actual controlled short-time dynamics on known finite-support paths without *any* assumption of K₀ essential self-adjointness. This theorem upgrades it to genuine complete proper-time dynamics whenever the projected core boundary issue is resolved. Existing original-HLL extension existence or chosen zero-adapted constructions for distinct Brown signed primitives do not by themselves prove the needed projected K₀ condition; the operators and domains must be matched. The long-wire macro kernel and its actual D-zero detour channels motivate the specific remaining task: establish the physical projected operator's domain and uniform macroscopic area/volume/curvature and propagation properties. Those are not inferred merely from the conditional Zeno conclusion.

**Verification.** The Lean leaf is the exact algebraic cancellation of the graph approximants; the SU₂ block/kernel facts, nonresonance, reflection extension symmetry, genuine core inverse, self-adjoint resolvent bounds, density and functional-calculus convergence are the analytical proof above.
