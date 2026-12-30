[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Canonical positive master of the actual full uncompressed renormalized hybrid inflaton minimal graph, with genuine profile/Galerkin spectral convergence

The preceding original longitudinal massive hybrid source construction produced the densely defined symmetric full renormalized operator C_ren on its actual unnormalized dressed domain, including all noncommuting homogeneous coefficients, original M^(1/2) densitization, and regulator-profile independence of its moving graph with the specified finite counterterm convention. A unique self-adjoint extension of the signed interacting constraint is not known. Here define the unique canonical positive residual-squared master associated with its **minimal closed original graph**, prove convergence of actual finite-cutoff graph Galerkin preparations to it and identify its precisely extension-independent Hilbert zero sector. This provides a positive full-source spectral object, not a claim that replacing the signed constraint by its square preserves raw continuum group averaging.

## 1. True minimal residual master without choosing a signed extension

Let H be the true original uncompressed geometry×scalar×all-Fock Hilbert space, or its original translation-invariant sector. In the notation of the graph proof (hybrid-inflaton-full-dressed-domain.md and hybrid-inflaton-full-uv-profile-universality.md) its dense actual domain is

    D = {f=M^-1/2 U ψ : ψ∈E},

with E the actual homogeneous analytic product/finite Fock tensor test class, and C_ren f the actual Hilbert-norm limit of the same full source acting on f_R=M^-1/2 U_R ψ. Use its symmetric source ordering so C_ren is densely defined closable symmetric. Put S=C_min=closure(C_ren), a closed densely defined symmetric operator. Its real symmetry gives existence of real signed self-adjoint extensions by the previous actual deficiency argument; no assertion that S is self-adjoint is used here.

The true residual norm defines the nonnegative densely defined **closed** quadratic form

    q_min(f,g)=〈S f,S g〉,  D(q_min)=D(S).

Closedness is exactly closedness of S in the graph norm, not a lower bound on the indefinite C itself. The representation theorem gives its unique positive self-adjoint master

    M_min=S* S,    D(M_min)={f∈D(S): S f∈D(S*)}.

The original dense source test class D is a form core by definition of S, though it need not be an operator core of M_min. This construction requires no additional extension choice and uses the genuine original renormalized action before taking the square. It is different from A² for an arbitrarily selected signed self-adjoint extension A of S: A² is the residual form of the bigger domain D(A), while M_min imposes the minimal closed graph. If S is eventually proved ESA, the two coincide then, not by fiat. The original unbounded normalization M^(±1/2) was already explicitly incorporated in f_R,C_R f_R; this positive master is the original unnormalized residual, not an assumed bounded congruence of a normalized square.

## 2. Real finite-cutoff graph Galerkin preparations and positive resolvent

Since the graph of S is a closed subspace of separable H⊕H and D is graph dense, choose nested finite-dimensional actual source test subspaces F_L⊂D whose union is graph dense in D(S). Choose an H-orthonormal basis f_i (i≤dim F_L) for each fixed L using finite linear combinations within D. For these actual f_i use their genuine profile-dependent graph lifts f_(R,i)=M^-1/2 U_R ψ_i where f_i=M^-1/2 Uψ_i. The full actual source graph theorem proves, for every fixed basis vector and every allowed correct squared profile regulator,

    f_(R,i)→f_i,   C_R^ren f_(R,i)→S f_i.

No arbitrary signed cutoff extension enters these source actions. Let V_R:L-coordinates→H send basis coefficients to the moving f_(R,i), with finite Gram G_R=V_R*V_R. It tends to identity for fixed L and is invertible for large R. Let Q_R be the finite positive **actual residual Gram**, entries 〈C_R^ren f_(R,i), C_R^ren f_(R,j)〉. They converge to Q with entries 〈S f_i,S f_j〉. These use the full original noncommuting geometry×all-Fock cutoff action, including infinite tails of any retained source terms, not a matrix of a separately truncated Fock Hamiltonian. In particular Q_R positive by construction and determined by the actual source on the lifted vectors.

On F_(R,L)=range V_R the uniquely defined positive Galerkin master of this true residual form is represented in an orthonormal frame J_R=V_R G_R^-1/2 by

    A_R=G_R^-1/2 Q_R G_R^-1/2 ≥0.

Likewise A_L=Q in the fixed orthonormal F_L frame. For fixed L, J_R→J_L and A_R→A_L in norm by the finite matrix convergence. To regard the finite tests as a positive operator on all H, extend by a scalar b_L>0 on the orthogonal complement of the corresponding F_(R,L) (e.g. b_L=L+1). This complement is explicitly not a tested approximation to C; the positive penalty avoids a spurious zero eigenspace in the as-yet unexamined complement. Denote the resulting positive self-adjoint test operators by M_(R,L) and M_L. For fixed L, their bounded nonreal resolvents and their (.+1)^-1 converge in norm by the finite matrix formulas and the norm convergence of range projections.

Now M_L→M_min in strong resolvent as L→∞. To prove this directly, for h∈H let u=(M_min+1)^-1 h. The form equation

    〈v,u〉+〈S v,S u〉=〈v,h〉 for all v∈D(S)

defines u in the graph Hilbert space. Its Galerkin solution in F_L is simply the orthogonal projection of u onto F_L with the graph inner product. Hence it converges in graph norm by the chosen graph density. This is exactly the F_L component of (M_L+1)^-1 h. The additional complement component (b_L+1)^-1 (1−P_FL)h tends to zero as well. Convergence of the positive resolvent at −1 is equivalent to strong resolvent convergence for these nonnegative self-adjoint operators. It yields convergence of bounded continuous spectral readouts at the usual continuity class (using resolvent functional calculus and tightness to extend from C_0 to bounded continuous tests). This proof never needed a self-adjoint signed S.

Thus for increasing L choose R(L) large enough that the finite matrices/range-projection errors in the resolvent are ≤1/L. Then the genuine profile-dependent original residual test operators M_(R(L),L) converge in strong resolvent to the **same unique M_min** for any correct profile family. This is a true graph-Galerkin preparation limit. One can certify such diagonal choices by the actual finite G_R,Q_R: if ||G_R−1||<1/2, the inverse square root is bounded and its norm difference from one is O(||G_R−1||), so the finite normalized matrix error is at most C[||Q_R−Q||+||Q||·||G_R−1||], plus the moving frame error. The positive resolvent identity bounds the finite resolvent error by this matrix error. No uncontrolled uniform R,L exchange or unrestricted full cutoff master of an arbitrary signed extension is asserted.

## 3. Canonical Hilbert zero sector and its actual finite-source witnesses

The master zero eigenspace is exactly

    ker M_min = ker S,

since its quadratic form is the actual residual norm. It has a particularly strong source interpretation: it equals the intersection of the zero eigenspaces of all self-adjoint extensions of the genuine closed symmetric S. Inclusion into every extension is immediate. Conversely if S is not already self-adjoint, its two deficiency spaces are equal in dimension (the earlier true reality result). In the von Neumann extension description choose a linear unitary between these spaces and also its negative. The domains of the two resulting genuine signed self-adjoint extensions intersect exactly in D(S): a vector written in the unique deficiency decomposition would otherwise have the same positive-deficiency component with opposite nonzero negative component, impossible. A vector that is a zero eigenstate of all extensions therefore belongs to D(S) and S f=0. If S is ESA the claim is immediate. Thus the master zero eigenprojection is the greatest common strong Hilbert zero sector of all extensions. It does not include arbitrary weak solutions in ker S* outside the minimal source graph, nor assert that every extension has no other zero eigenvectors.

The positive spectral multipliers δ/(M_min+δ) converge strongly to this canonical zero projection as δ↓0, with no divergent normalization. At fixed δ>0 genuine Galerkin source resolvent convergence gives the same positive multiplier limit, so the iterated diagonal-profile then zero-window limit constructs that projection independently of signed extension choices. Equivalently positive hard windows 1_[0,δ](M_min) converge downward to it; for finite-preparation convergence choose δ continuity points (since all operators are nonnegative, the lower endpoint can be put at any negative number without affecting the projection).

There is an explicit witness test with no abstract spectral-selection ambiguity. If f∈ker S, approximate it by h_L∈F_L in graph norm; then h_L→f and ||S h_L||→0. Transfer these to actual h_(R,L) in the finite source graph with sufficiently small total graph errors. The exact residual form satisfies

    ||1_(δ,∞)(M_(R,L)) h_(R,L)||²
       ≤ ||C_R^ren h_(R,L)||² / δ .

This is the actual finite-cutoff residual squared, not computed by some arbitrary self-adjoint extension outside the tested graph. Thus for a true Hilbert zero state choose δ→0 with residual²=o(δ) and the genuine near-zero positive spectral preparations converge back to f. Conversely, if actual lifted test vectors h_(R,L) have norm error and actual-action error tending to zero relative to companion original test vectors h_L∈F_L, and h_(R,L)→f strongly while ||C_R^ren h_(R,L)||→0, then h_L→f and S h_L→0, so closedness puts f in this common Hilbert zero sector. A weakly escaping approximate-shell packet need not have a Hilbert zero limit, and mere residual smallness with no convergent original graph companion is not a proof of minimal-domain membership.

## Scope

The actual full original noncommuting uncompressed renormalized graph now defines a canonical unique positive self-adjoint residual master with actual regulator-profile Galerkin spectral convergence, and precisely an extension-independent strong Hilbert zero eigensector. This proves neither existence nor nonexistence of such a nonzero eigenvector. In particular the signed constraint's full self-adjointness remains open, and continuous raw physical zero density is not determined by the unnormalized master zero projection. Even when a signed operator is self-adjoint and M=A², a regular signed energy density near zero is mapped to a square-root threshold density of the positive energy variable; the normalization of raw group averaging changes. Therefore this positive master analysis is not silently used as a substitute for the original signed-source physical spectral rigging. Lean checks finite residual/Gram and resolvent coefficient identities; form closure, actual graph Galerkin, deficiency-intersection and spectral statements are analytical.
