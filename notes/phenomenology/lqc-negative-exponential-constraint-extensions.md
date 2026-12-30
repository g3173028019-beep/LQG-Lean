[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full coupled negative-exponential LQC: inequivalent reality-preserving domains and universal essential spectrum

Source: Ashtekar–Singh arXiv:1108.0893v2, https://arxiv.org/pdf/1108.0893, Eq.(2.45), auxiliary geometric product and Eq.(4.22); Cailleteau et al. arXiv:0808.0190, https://arxiv.org/pdf/0808.0190, canonical negative exponential scalar. The preceding packet proved exact full-lattice minimal-constraint deficiency indices (∞,∞). This follow-through establishes that nonuniqueness persists even if one enforces the original triad-orientation gauge and a real constraint domain, and proves an extension-independent spectral statement at precisely the physical zero energy. It does not decide which extension the physical theory should choose or construct their rigging spaces.

## 1. Real boundary witness families and finite assigned phases on the full coupled lattice

Keep exactly the preceding actual orientation-even infinite geometric sector and full auxiliary space. Denote by C_min the closure of C_0=−∂²_φ−Θ−Q exp(2aφ) on D0, and by C*=C_0* its adjoint. The previous true coupled domain proof produced F_n,G_n∈Dom C* (each with exact neighboring-volume images under C*) satisfying the boundary form

    B(F_n,G_m)=W δ_(nm),   B(F_n,F_m)=B(G_n,G_m)=0,
    W=2a/π≠0

up to fixed sign. The two vectors are real. All pairings with off-diagonal geometric couplings were retained and cancel by the source symmetric Θ.

For any finite collection of volume labels n and any prescribed angles χ_n modulo π, choose real vectors

    H_n = cosχ_n F_n + sinχ_n G_n,
    K_n = −sinχ_n F_n + cosχ_n G_n.

Their classes in Dom C*/Dom C_min are nonzero and independent; the H_n span an isotropic subspace, B(H_n,H_m)=0, while B(H_n,K_m)=W δ_(nm). In terms of the actual Bessel boundary witnesses, this is precisely a choice of real standing-wave phase on each selected volume channel. At this stage it is a finite isotropic subspace, not an assertion that arbitrary componentwise independent boundary traces exhaust all maximal-domain data of the full operator.

There is always a genuine exact self-adjoint extension of C_min whose domain contains every selected H_n. Here is the direct infinite-dimensional proof including constraint reality. Let

    N_+=ker(C*−i),   N_-=ker(C*+i),

and use the von Neumann domain decomposition Dom C*=Dom C_min⊕N_+⊕N_- in the graph norm. Complex conjugation J of the actual real orientation-even Hilbert space preserves C_min and exchanges N_+,N_-. Decompose each H_n into x_n in the closed minimal domain plus h_n^+ and h_n^−; since H_n is real, h_n^−=J h_n^+. The nonzero-class and isotropy conditions imply

    <h_n^+,h_m^+>=<h_n^−,h_m^−>,

and those Gram entries are real, because J is antiunitary. Moreover h_n^+ are independent: a zero positive projection of a linear combination of isotropic classes forces zero negative projection by equality of norms, then independence modulo the minimal domain gives all coefficients zero.

Orthonormalize this finite family within N_+ by real coefficients (the Gram matrix is real) to obtain f_1,…,f_r. Extend to a countable orthonormal basis of the infinite dimensional defect space N_+. Define a **linear** unitary U:N_+→N_- by sending each ON basis vector f_j to J f_j and extending complex linearly. This is distinct from taking the anti-linear J itself as the von Neumann parameter. Then U maps h_n^+ to h_n^- for the selected real orthonormal spans. Its self-adjoint extension domain

    Dom C_U=Dom C_min ⊕ {z+Uz : z∈N_+}

therefore contains all selected H_n. In addition J maps this domain into itself, since U J U=J as maps N_+→N_-, verified on sums of basis vectors including conjugation of coefficients. Thus the actual extension is real: it commutes with complex conjugation on its domain. The triad-orientation gauge is already enforced by the underlying even sector. This construction is a proof of existence, not an explicit diagonal-in-volume full extension formula; U on the remaining defect space may couple volumes.

Every such extension must exclude K_n for its selected n, because B(H_n,K_n)=W≠0 and extension domains are isotropic. In particular choose χ_n=0 versus π/2 for even a single specific volume and repeat the construction. The resulting self-adjoint extensions both respect the original orientation-even sector and constraint reality, but have different domains since one contains F_n and excludes G_n while the other does the reverse. The ordinary symmetry requirements do not uniquely fix the boundary. For any finite set of actual volume labels one can make these phase alternatives simultaneously while retaining the full coupled C action. No claim that a completely independent countably infinite assignment necessarily extends without additional topological compatibility is needed.

The distinct operators cannot have identical full resolvents at i: equality of their resolvents as bounded operators would imply identical domains and action. Even if one tests only the original compact-support D0 vectors, equal matrix elements of the resolvents for all pairs in this dense domain would force equality of the bounded operators by density. Hence there are finite-volume-support compact-φ probes with different off-real resolvent response under these two reality-preserving extensions. This demonstrates an actual operator distinction, without assuming their zero-energy physical predictions already differ.

## 2. Extension-independent essential spectrum of the actual coupled constraint

There is nevertheless no spectral gap at the physical zero for any self-adjoint extension of this minimal C. In fact every extension has essential spectrum R.

The actual real geometric Θ of Eq.(2.45) on the original orientation-even nonzero-volume superselection sector has its standard positive self-adjoint realization with spectral range [0,∞); the finite-support domain is its core, as in the massless flat model. We use that source property only for the free geometry. For any target real E choose λ_g≥0 with E+λ_g≥0, and choose normalized finite-volume vectors u_j such that

    ||(Θ−λ_g)u_j|| ≤ 1/j.

These exist by the ordinary Weyl criterion for the geometric operator and approximation in its finite-support graph core. The potential Q is not bounded on full geometry, but Q u_j has finite norm for each j.

Choose a fixed smooth compact-support f of scalar norm 1 and define a long, distant φ packet

    f_j(φ)=L_j^-1/2 f((φ+R_j)/L_j) exp(i k φ),
    k=√(E+λ_g),   L_j→∞,

with R_j chosen sufficiently large compared to L_j and log(1+||Q u_j||). Explicitly move its entire support to φ≤−j and so far left that

    sup_support exp(2aφ) · ||Q u_j|| ≤ 1/j.

The scalar free norm estimate is ||(−∂²_φ−k²) f_j||=O(1/L_j), by differentiating the smooth envelope; at k=0 it is even O(L_j^-2). Set Ψ_j=u_j⊗f_j∈D0. For any self-adjoint extension C_U the agreement on D0 and the actual coupled expression give

    ||(C_U−E)Ψ_j||
       ≤||(Θ−λ_g)u_j|| + ||(−∂²_φ−k²) f_j||
                              + ||Q u_j|| ||exp(2aφ)f_j||
       →0,

where k²−λ_g=E. These are exact domain vectors of the complete difference constraint, not volume-cutoff approximate eigenvectors of a different Hamiltonian. Their norms are 1 and they converge weakly to zero in the full auxiliary space because their scalar supports escape to φ→−∞ (test first on compact scalar support and then use density). The Weyl essential-spectrum criterion proves E∈σ_ess(C_U). Since E is arbitrary and C_U self-adjoint, σ_ess=R. In particular none of the extensions is semibounded, and an isolated physical zero or a positive constraint spectral gap is not possible.

The mechanism is the actual asymptotically vanishing negative potential at φ→−∞ together with the original free gravitational continuum. It does not use any proposed boundary selection at the opposite φ→+∞ matter-singular endpoint. It is valid for every extension because all contain the same original core. It does not prove that zero is absolutely continuous or give its spectral multiplicity, and the existence of a spectral group averaging density at zero cannot be inferred from this essential-spectrum statement alone.

## 3. Consequence and remaining true physical gap

For this original ordered densitized constraint, (∞,∞) deficiency and inequivalent extensions survive parity and reality, with phase-selection freedom at every finite chosen set of true volume channels. The extension independence of the full essential spectral range does not contradict differing resolvent coefficients or physical spectral densities. The remaining decisive step is to construct a physically motivated domain at the divergent scalar endpoint and to prove its zero spectral density/rigging map and corresponding relational observables, comparing genuine candidate domains. Neither the arbitrary fixed-v phase family nor only the universal essential spectrum is a replacement for that calculation. These are concrete auxiliary-domain results for the actual negative exponential matter model, not a theorem about all LQC or the full 3+1 LQG theory.

Lean boundary: companion LQCNegativeExponentialConstraintExtensions.lean records the finite boundary rotation and free energy match identities; actual symplectic domain completion, real structure, full-coupled Weyl sequences and essential spectrum are analytic.
