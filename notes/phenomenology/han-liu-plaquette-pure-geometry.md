[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# An exact elementary pure-geometry response of the full signed quantum Hamiltonian

At **fixed nonzero Planck parameter**, two bounded, gauge-invariant area readouts on opposite, vertex-disjoint edges of one actual plaquette have a nonzero retarded response under the **original full** Han–Liu signed Hamiltonian. A positive-volume readout at one corner and the area on the opposite edge work as well. The states use only spins zero and one half, with no geometry dilation, continuum approximation, auxiliary matter pulse, or intermediate projection. The same off-diagonal matrix element gives a genuine finite-time transition from a zero-volume straight ring to a four-valent node of positive volume (and the reverse). This is a Planck-scale witness on a finite graph, not a continuum graviton transfer theorem.

## Physical source and an exact channel separation

Use [Han and Liu, arXiv:2101.07659v1](https://arxiv.org/pdf/2101.07659v1), Eqs. (2.55)–(2.68), on an ordinary cubic periodic graph with at least five sites per axis. All the oriented fundamental plaquettes are elementary genuine squares with distinct vertices. Use the original symmetrized, non-graph-changing **signed** physical Hamiltonian, with its independent scalar and any of its stipulated self-adjoint extensions. No absolute square root of this signed Hamiltonian is taken. Fix real Immirzi parameter β≠0 and ℏ>0. Take, for definiteness, the same normalized real Schwartz scalar product state in every preparation. The scalar is not a probe in this experiment.

For every unoriented edge e, the unitary h_e↦−h_e is an exact symmetry of its integer/half-integer spin splitting: it has eigenvalue (−1)^{2j_e}. These commuting edge signs need not commute with H; use them only to grade its matrix words. Right and left fluxes, their spectral volume powers and scalar terms have zero central charge. The factor h_e[h_e^{-1},V] also has zero charge. Thus each oriented Euclidean term has the four-bit charge ∂P of exactly its elementary plaquette P. The same holds for each term of K∝[Σ C_0,Σ V]. In h_e[h_e^{-1},K], the two open holonomies cancel their parities. The Lorentzian term has charge ∂P₁ ⊕ ∂P₂ for some pair of elementary squares, **including when K acts at distinct centers**. Equal square boundaries cancel; distinct squares on this graph share at most one edge, so this XOR has at least six edges. It is never the four-edge charge ∂P. The adjoints obey the same rule. This is why neither the Lorentzian term, its symmetrization, the volume potential nor the scalar Hamiltonian can cancel the following transition, at *any* fixed real β≠0. It is not a β-dependent perturbative separation.

Choose v=(0,0,0), a square P in its positive xy quadrant, and the straight periodic z-line through v. The initial normalized physical Gauss spin network s is a single j=1/2 Wilson ring on this line; all other spins vanish. The other normalized network t adds j=1/2 on the four edges of P. Its three non-v corners have their unique bivalent invariant; unchanged z-line nodes do too. At v couple the two transverse half-spins x,y to spin one, the two vertical half-spins u=z+,d=z− to spin one, and these two triplets to total zero. This is a fixed, normalized true Gauss intertwiner. The physical four-leg v-volume on t is strictly positive below; the one on s is zero. The two states differ in exactly the four central parities of ∂P.

## Both Euclidean orderings, and why only one corner contributes

At a corner where the chosen square starts, write its oriented multiplication U, L=U−U^{-1}. Swapping the two tangent directions in (2.57) reverses the plaquette and the oriented ε sign. Summing the two possible normal directions gives the same overall nonzero signed coefficient times
    i Tr L D ,     D=h_{z−} V h_{z−}^{-1}−h_{z+} V h_{z+}^{-1}.
The +V in the two h[h^{-1},V] terms cancels exactly. The half-sum with the adjoint is proportional to
    (i/2) Tr (L D + D L).
Here L†=−L, D†=D as operators on the open two-spinor index. The order of D and L is not freely exchanged. On the input s, D s=0: before inserting the target plaquette, the x- and y-difference fluxes both vanish, including after shifting a normal flux. Thus the **first** order gives zero, rather than duplicating or canceling the second.

All four choices of the start corner of P must be included for the original C_0 sum. At the other three corners both vertical arms have spin zero, before and after inserting P. Conjugating V by either normal holonomy shifts that local outward angular momentum by one auxiliary fundamental generator. In the signed difference z+ minus z− the two shifts are opposite. With both original z fluxes zero the oriented volume word therefore changes sign, and its absolute square root is unchanged. The two terms of D cancel exactly, even after the transverse holonomies are present. This argument uses that the untouched vertical edges have spin zero there, not a cancellation of independent vertex estimates. The active corner is v alone.

More precisely, on the actual Peter–Weyl half-edge factors use Hermitian su(2) generators J and the standard pseudoreal identification of a dual half-spin with a fundamental one. At the source of an outgoing edge, conjugation by its 2×2 holonomy replaces its outward generator on the enlarged space by J+S, S the spin-1/2 action on the open index: this follows directly by differentiating h_e^{-1}. For a negatively oriented lattice segment use h of that outgoing inverse segment and its outward derivative. Conjugating a genuine spectral volume gives the same functional calculus of the shifted oriented volume. Remote indices cancel; the two normal shifts act on the SAME open spinor with opposite orientation in (2.61). At v, after P has acted, the two shifted volume matrices and the physical one are, up to their single common positive conversion v_{β,ℏ},
    (Q_tag²)^{1/4},     Q_tag= Σ ε_{abc} σ_x^a σ_y^b (σ_u^c−σ_d^c+tag σ_S^c),
where tag=+1,−1,0 respectively. Pauli rather than J absorbs a common factor of eight into the positive volume scale. Other arms are genuinely empty. No continuum calibration is being used to infer a small-spin matrix element.

## Explicit five-half-spin certificate

U is Haar on the four untouched plaquette edges of s. Since U^{-1}=(Tr U)I−U on SU(2), L=2U−(Tr U)I is precisely the spin-one (traceless) local xy coupling and is not zero. Each column of L acting on s transforms under the combined gauge action of the physical legs and its row index as a total spinor. The ud pair is the initial singlet, so equivariance identifies each normalized column uniquely with the coupling ((xy)_1(ud)_0)_1⊗S→1/2. Its norm is nonzero: in fact ∫(L†L)_{nn}=3, since ∫Tr U²=−1. At the other three corners the unique bivalent invariant contractions have already been made; the unchanged z-line tensors have unit norm. The output contraction with t selects ((xy)_1(ud)_1)_0⊗S→1/2. Both columns have the **same** reduced element by SU(2) equivariance. The final open-index trace doubles it, rather than subtracting the two diagonal components of a triplet.

Explicitly fix magnetic index ↑, put a=((xy)_1(ud)_0)_1⊗S coupled to total (1/2,+1/2), b=((xy)_1(ud)_1)_0⊗↑. In the standard Condon–Shortley convention,
    a=√(2/3)|1,+1>_{xy}|0,0>_{ud}|↓>−√(1/3)|1,0>_{xy}|0,0>_{ud}|↑>,
    b=(|1,+1>|1,−1>−|1,0>|1,0>+|1,−1>|1,+1>)/√3 ⊗|↑>.
The triplets and singlet here are literal two-half-spin normalized states. Set A=2√3 a, B=2√3 b, X=Q_+². Exact integer Pauli contraction gives
    ⟨A,A⟩=⟨B,B⟩=12, ⟨B,A⟩=0,
    X(X−12)(X−76)A=0,
    ⟨B,X A⟩=384,   ⟨B,X² A⟩=31,488,   Q_0² B=48 B.
Only the cyclic subspace of A is asserted to have these three candidate X eigenvalues. Resolving the three cross weights ⟨B,P_λ A⟩ by their Vandermonde equations gives −48/19, −3, 105/19 for λ=0,12,76. Consequently the exact reduced shifted-volume matrix element is
    ⟨b,X^{1/4}a⟩=(105·76^{1/4}/19−3·12^{1/4})/12 > 0.
Swap the two vertical legs u,d by J. Then JQ_+J=−Q_−, Ja=−a and Jb=b. The **difference** of the two normal shifted volumes therefore has **twice** this nonzero reduced magnitude, not zero. The unstirred four-leg physical volume at the final corner is v_{β,ℏ} 48^{1/4}>0. It is identically zero for s. Combining the nonzero partial trace with the preceding exact parity and corner results proves
    h=⟨t⊗η,H(s⊗η)⟩≠0
on the actual algebraic domain, for any normalized scalar Schwartz η. No other term of the symmetrized original H can enter this element. Smoothening, high-spin extrapolation and modification of an orientation weight would all be unnecessary and potentially erroneous here.

## Two local material geometry probes at real finite clock time

Let M and N be the positive-area spectral effects 1_{j>0} on opposite parallel edges of P. They are bounded effects of the actual edge Casimir, and the probed edges have no shared endpoint. They commute and preserve the invariant finite Peter–Weyl domain. Both read zero on s and one on t. One may instead take M=1_{V_v>0} and N the positive-area effect on a square edge *not* incident at v. This pair also commutes and has those same two eigenvalues, by the actual physical volume computation. In particular the second experiment uses a genuine nonzero-volume geometry as one member of the preparation, not just a combinatorial plaquette bit.

For either pair, in these two physical states,
    ⟨t⊗η, [[H,M],N] s⊗η⟩
      = (m_s−m_t)(n_s−n_t)h = h ≠ 0.
Choose ψ=(s⊗η+e^{iθ}t⊗η)/√2 with θ so the expectation of this Hermitian double word is |h|. Both diagonal elements vanish. With U(τ)=exp(−iτH/ℏ), the bounded retarded correlation is precisely
    (1/i)⟨ψ,[U(τ)† M U(τ),N]ψ⟩ = |h| τ/ℏ + O(τ²).
It measures the actual linear response to a local bounded geometric phase pulse exp(iεN) before free full-H evolution (pulse sign fixes overall sign). All launch vectors including Nψ are in the genuine common invariant algebraic domain, hence in Dom H². Taylor follows by differentiating bounded-M matrix elements of the true full-unitary state vectors. The remainder can be bounded using only their common algebraic H,H² norms, so the strict nonzero first-time interval at the fixed parameters may even be taken in common across all self-adjoint extensions agreeing there. No intermediate measurements are made.

There is also a phase-free basis-state consequence. Starting in s⊗η, the amplitude to end in the orthogonal state t⊗η satisfies, for τ≥0,
    |⟨t⊗η,U(τ)(s⊗η)⟩| ≥ τ |h|/ℏ − τ² ||H²(s⊗η)||/(2ℏ²).
Thus the actual simultaneous final area/volume readout has strictly positive probability at sufficiently small finite time; symmetry gives the reverse transition from the already nonzero-volume corner. This uses the elementary spectral remainder |e^(−iy)−1+iy|≤y²/2 and does not truncate the Hamiltonian to the two-state block.

The witness lives on one fixed elementary square and uses the physical j=1/2 area scale; it does not control a refined smooth geometry, a prescribed macroscopic arrival time, a uniform propagation speed, or the probability of an unconditioned large-distance transmission. In particular the canonical coherent-state hbar-first and the original signed finite quantum problem remain distinct.

**Verification.** The Lean file kernel-checks the two-down magnetic-sector spin permutations, all cyclic iterates and cross moments, the unstirred physical volume eigenvalue and the arithmetic sign certificate. It uses the exact identity Q_+=2i([P_xy,P_yu]−[P_xy,P_yd]+[P_xy,P_yS]) with P the two-half-spin exchange, from the Pauli algebra. The independent short Python replay instead constructs all 32-component Pauli tensor actions directly, checks normal-leg conjugation on every basis vector, and recovers the same exact cyclic weights. The global parity selection, Haar/SU(2) contraction and finite-time operator argument above are analytic, not attributed to Lean.
