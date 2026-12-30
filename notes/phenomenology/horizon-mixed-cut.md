[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Which cut correlations of the actual mixed neutral horizon can be extracted?

Consider the real-γ, **ordinary SU(2)** invariant horizon counting space in [the bulk-cut derivation](horizon-bulk-cut.md): all ordered finite colour words in [A−δ,A], fixed area cut or puncture-index fraction t∈(0,1), uniform identity on all their neutral intertwiners. Make the Hilbert space choice explicit: the left and right ordinary extended tensor factors contain their respective ordered colour words as orthogonal labels. The following separates ordinary bipartite entanglement from what can be measured with unspecified magnetic reference frames. It does not concern the complex self-dual contour or assign a von Neumann entropy to a deformed categorical trace.

Let h be the doubled cut flux, d=h+1 and V=κA. With usual local tensor operations and compatible reference frames, the actual all-word **mixed** state has logarithmic negativity and distillable entanglement (natural logarithms)
```
 E_N = (1/2)log[Vt(1−t)] + log(2√(2/π)) + o(1),
 E_D = (1/2)log[Vt(1−t)] + 1 − (EulerGamma+log2)/2 + o(1).
```
These are both much smaller than the bulk area entropy and are not the entropy of mixing colour records. If the two halves have independently unknown rotations at a *single* magnetic cut, the locally twirled state is instead separable: the measured h distribution survives, the magnetic Bell entanglement does not. Multiple copies with a *shared* unknown rotation constitute a different experiment, with an exact nontrivial recovery law below.

## Exact factorization, including all classical flags

For left/right colour words L,R define m_L(h),m_R(h) to be the actual irrep multiplicities. The product restricted to total spin zero decomposes as an orthogonal direct sum
```
      C^{m_L(h)} ⊗ C^{m_R(h)} ⊗ span{ |S_h⟩ },
```
where S_h is the unique magnetic singlet in V_(h/2)⊗V_(h/2). Sum over all allowed L,R and h; the classically recorded L,R determine the full ordered word and hence the area-cut convention. On every allowed block, the normalized uniform mixed horizon is a product of the two locally maximally mixed multiplicities with |S_h⟩⟨S_h|, weighted by p(L,R,h)=m_L(h)m_R(h)/Z. Standard conjugation of the right spin basis takes S_h to the maximally entangled vector d^(−1/2)Σ_i |i i⟩. Its partial transpose is swap/d: d(d+1)/2 eigenvalues +1/d and d(d−1)/2 eigenvalues −1/d. Local multiplicity mixtures contribute trace norm one. Different blocks remain orthogonal after partial transpose (choose real standard bases for the flags), so **exactly** ‖ρ^{T_R}‖₁=E_p d.

The flags can also be read locally without modifying any magnetic block. Repeated independent samples can sort equal d and concentrate their perfect d-dimensional entangled pairs, attaining E_p log d in the ordinary asymptotic LOCC sense. Conversely this is the average pure-state entropy in an explicit decomposition (refine each local multiplicity into a product basis); or prepare the locally drawn flags and each exact maximally entangled block by dilution at that same rate. Thus there is no hidden additional distillable entanglement in the classical correlations. By the original Maxwell law d/√(Vt(1−t))⇒χ₃, with uniform integrability of d/√V and its log from the wordwise tail estimates and superpolynomial bad-word bound of the bulk-cut note. Its two stated means give the formulas.

For a *fixed* typical colour word the full ordinary mutual information is exactly H(p_h)+2E log d. The entropy H(p_h) is that of the original shared cut label and should not be omitted or confused with the entropy of the magnetic singlet. Its local limit is (1/2)log[Vt(1−t)]+h(χ₃)−log2+o(1): the wordwise label mesh has spacing two. The matched-parity local probabilities and envelope in the bulk-cut note give entropy convergence: in units of the mesh the density numbers are bounded by C min(x²,(1+x)^(−2m)) up to a constant, and |y log y| is bounded by a constant times y^(1/2)+y on that bounded range, giving an integrable tail. Hence the typical *fixed-word* result is
```
 I(L:R | word fixed) = (3/2)log[Vt(1−t)] +3/2 +(1/2)log(π/8)+o(1).
```
Here h(χ₃)=EulerGamma−1/2+(1/2)log(2π). In the full all-word mixture the exact formula instead reads I_classical((L,h):(R,h))+2E log d; possible classical area/colour correlations cannot be suppressed by inserting the fixed-word constant.

## Independent versus collective Gauss averaging

Under independent local SU(2) rotations at the two halves, even twirling just one irreducible magnetic factor sends the rank-one singlet to (I_d/d)⊗(I_d/d); the full block mixture is separable. This is the ordinary tensor state after removal of the relative reference. If a fresh independent rotation is lost on *each copy*, their tensor product remains separable. No assertion that this choice of gauge-accessible local operations is uniquely prescribed by the full LQG theory is intended.

At the other extreme, take m identical nonzero h magnetic singlets and lose only **one collective local rotation** per side across the m copies. Write V_(h/2)^{⊗m}=⊕_l V_(l/2)⊗C^{n_l} and π_l=(l+1)n_l/d^m. Up to local unitaries the starting vector is the maximally entangled vector of dimension d^m. Decomposing that vector and twirling gives locally readable l, depolarized magnetic V_l factors and an undamaged maximally entangled multiplicity pair of dimension n_l. Thus its accessible average entanglement is exactly
```
    Σ_l π_l log n_l = m log d − H(π_l) − Σ_l π_l log(l+1).
```
This expression pertains to vanishing additional reference across a collective block and to unrestricted local operations on the invariant multiplicities. For **fixed** h≥1 and m→∞, v_h=h(h+2)/3,
```
    Σ π_l log n_l =
        m log d − log(mv_h) − (1+EulerGamma+log π)/2 + log2 + o(1).
```
Indeed n_l/d^m is the ordinary vacuum-to-l fusion coefficient of m identical true colours, with magnetic characteristic λ_h(θ)^m. Near 0 it is Gaussian of variance mv_h and at π it has the matching parity. On compact interiors away from 0,π its modulus is exponentially small because consecutive magnetic weights differ by two and h>0. The same Fourier differentiation/integration by parts bounds from the bulk-cut proof hold immediately for this one fixed colour, without any random-word assumption. After inclusion of the factor l+1, the rescaled l+1 has Maxwell density, mesh 2/√(mv_h), with polynomial tail controls to arbitrary fixed order. Therefore H(π)=½log(mv_h)+h(χ₃)−log2+o(1) and E log(l+1)=½log(mv_h)+E logχ₃+o(1), as used. The deficit is logarithmic, not extensive; it should not be confused with the complete single-copy loss. No simultaneous growing-h and growing-m uniformity or evaporation dynamics is claimed.

Native 4.37.1 RotatingHorizonGaugeMixture a55ae201aea9 checks the complete finite partial-transpose matrix action on arbitrary d×d tables, its square and symmetric/antisymmetric dimensions. The original physical counting, group averaging and asymptotic operational statements are analytic.
