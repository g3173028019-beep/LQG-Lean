[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Extended AOS: all three original constraints and a rigorous joint spectral rigging alternative

Source arXiv:2306.06090, https://arxiv.org/pdf/2306.06090, Eqs.(3.4)–(3.7),(4.1),(5.1)–(5.6). The original extended kinematic product is counting b,c triads times Lebesgue δ_b,δ_c. The paper chooses continuous off-shell mass profiles through an algebraic-dual growth renormalization. The preceding packets instead solved the actual MMO b standard spectral shell problem and the exact c spectral transform. This packet establishes that the corresponding conventional **joint** spectral group average of the three source operators is well-defined on regular large-mass sectors and really yields discrete mass shells, including multiplicities and the appropriate derivative weights. This does not assume sequential elimination of δ constraints changes the canonical theory; it proves a joint spectral statement for the specified ordering and self-adjoint form realization. It is a distinct rigging from the source's alternative physical norm.

## 1. Strongly commuting realization in the original extended product

Fix positive b orientation a∈(0,1] and c offset ε̃_c=2. On the actual c spectral Lebesgue-density representation established previously, and the paper's Schrödinger δ variables, write

    Hkin = ∫^⊕_R³ ℓ²(N₀) [L0 w(L0m) dm dδ_b dδ_c],

where w is the exact cyclic density λ/[2sinh(πλ/2)]. Equivalently use Lebesgue mass measure and absorb √w_m into vector components. The source geometry constraint is −h/2 where

    h(m,δ_b)=(Ω_b+mL0)²+γ²δ_b² X_a²−m² L0²,

and the two extra constraints are the real scalar multiplication operators

    Ψ_b=K̃_b(m)−δ_b,    Ψ_c=K̃_c(m)−δ_c.

This is the paper's actual prescribed on-shell functions via Ω_c/L0 ordering after Sec.III, not the off-shell K_j(Ob,Oc) substituted into a different quantum operator. On δ_b≠0 the natural positive closed form of h+m²L0² has common D(X_a), compact resolvent and analytic dependence locally on the real parameters. It is measurable and gives a direct-integral self-adjoint h agreeing with the displayed original stencil on the finite b support smooth compact parameter test domain. The measure-zero set δ_b=0 can be assigned an arbitrary measurable self-adjoint fibre without changing the direct-integral operator. We consider test support around δ_b=K̃_b(m)>0 in the physical large-mass windows. The scalar Ψ operators act as multipliers in this same integral, so their spectral projections commute with those of h. All three have a joint spectral calculus. No merely formal commutator on a noninvariant domain is used.

The constant −1/2 in the paper's Hamiltonian constraint only multiplies its delta density by 2. We give formulas for h and omit that overall common normalization, as also customary for the averaging group Haar normalization.

## 2. Exact reduction of the joint spectral density at simple roots

Let m_*>0 be a regular zero shell for δ_b=K̃_b(m), with simple b fibre eigenvalue E(m,δ_b) near it. For a smooth compactly supported parameter test section f with finite b support, the local spectral weight of this eigenbranch is smooth, using its analytic isolated rank-one projection. In a neighborhood of the joint zero the map

    (m,δ_b,δ_c) → (E(m,δ_b), K̃_b(m)−δ_b, K̃_c(m)−δ_c)

has derivative determinant exactly

    J = E_m + E_δ K̃'_b(m).

In particular the δ_c function does not introduce any extra absolute derivative factors, nor does the δ_b constraint multiply the answer by a separate derivative of K̃_b with respect to mass. The determinant is the **total** derivative E(m,K̃_b(m)) along the physical δ_b choice. From the preceding actual shell identity, in the large positive mass region with nonincreasing positive K̃_b, J<0 at every such root.

Then the change-of-variables theorem proves the weak joint zero spectral density for any normalized nonnegative compactly supported smooth approximate identities in its three coordinates. The limit of their product acting via the joint calculus, paired with f and g, is

    L0 w(L0 m_*) <f_*, P_* g_*> / |J_*|,

where f_*=f(m_*,K̃_b(m_*),K̃_c(m_*)), and P_* is the b-shell eigenprojection. The same result follows from group averaging the three commuting one-parameter groups with a positive regularization whose Fourier transform is such an approximate identity; this is the distributional spectral definition and need not assert absolute convergence of the bare three time integrals. Roots outside the test support contribute zero. At an off-shell mass interval with no zero eigenvalue the density vanishes locally. These claims are independent of whether the shrinking approximate identities have the same width.

## 3. Finite multiplicity: regulator-independent matrix weight at a joint root

One must not assume the b zero spectrum simple, since original fourth-order recurrence allows a two-dimensional lower endpoint space. Let m_* be any actual shell of finite multiplicity r. The isolated spectral cluster of h(m,δ_b) has analytic finite-rank projector locally and a smooth unitary trivialization of its range. Change scalar coordinates first to

    η_b = δ_b−K̃_b(m),    η_c=δ_c−K̃_c(m);

the Jacobian of (m,η_b,η_c)→(m,δ_b,δ_c) is 1. For this degeneracy argument assume the physical positive K̃_b is real analytic on the considered window (as in the exact large-mass power formula). Write the compressed h as an analytic Hermitian r×r matrix A(m,η_b) with A(m_*,0)=0; the C¹ estimates below use analyticity only to secure local branch indexing. At the root its m derivative is the original reduced derivative matrix on the zero eigenspace; derivatives of the trivializing range vanish in this restriction because h=0 there. Set G=−∂_m A(m_*,0)>0. Strict positivity is the direct source form result

    <u,G u>=[||Ω_b u||²+(d²−2m_* d d')||X_a u||²]/m_*,

since a>0 and d>0, d'≤0. All derivatives are along the physical mass curve. By continuity, in a small compact neighborhood ∂_m A is uniformly strictly negative definite. Thus each ordered eigenvalue of A decreases strictly with m, and for every sufficiently small (z,η_b), the equation A(m,η_b)u=z u has precisely r roots counted by dimensions. They lie in the neighborhood, and tend to m_* as (z,η_b)→(0,0); for example operator Lipschitz continuity and the uniform positive slope bound give |m−m_*|≤C(|z|+|η_b|).

At fixed (z,η_b), let the roots be m_i and u_i normalized Euclidean kernel vectors. At any coincident root choose the orthonormal basis diagonalizing ∂_m A on its kernel; if local analytic eigenbranches are used, this is exactly their derivative splitting. The partial pushforward density in the E coordinate, paired with smooth test vectors and then integrated over η_b,η_c, is the sum of

    u_i u_i† / <u_i,−∂_m A(m_i,η_b)u_i>,

times the smooth external test and measure factors at the corresponding root. These sums are uniformly bounded because the denominators are bounded below. Crucially, they converge to G^-1 at (z,η_b)→(0,0), irrespective of how the degeneracy splits. Here is a direct finite-dimensional argument. Along any convergent subsequence of the normalized eigenvectors, if m_i≠m_j use

    <u_i,[A(m_i,η_b)−A(m_j,η_b)]u_j>=0,

which follows from the two eigenvector equations at the SAME target z. Divide by m_i−m_j; the divided difference tends to −G by continuity. The limiting vectors are orthogonal with respect to G. If m_i=m_j, diagonalization of the derivative form in the common kernel gives the same orthogonality. Thus the r limiting vectors form a G-orthogonal basis (nonzero normalized vectors and G>0). The sum of their rank-one projectors divided by their G-norm squares is exactly G^-1, as follows by multiplying through by G^(1/2) and using ordinary resolution of the identity in the resulting orthonormal basis. This subsequence argument proves the full limit; it does not require any smooth individual eigenvector through a crossing.

The same argument permits test vectors varying with all three coordinates: they converge uniformly locally to the root restriction, and η_c affects only their smooth value and the density, not A. Therefore the local joint pushforward density is continuous at zero with the unique limit

    L0 w(L0 m_*) <P_* f_*, G^-1 P_* g_*>.

Multiplying by three approximate identities and integrating gives that value, uniformly for independent shrinkage rates, including at a degeneracy. This is the controlled joint group-averaging normalization, rather than an unproved interchange of sequential distributions or a squared Dirac delta.

## 4. Physical Hilbert space and spectral distinction

Take the regular large positive mass region where K̃_b is positive, eventually nonincreasing and real analytic (in particular the exact asymptotic AOS power model). Compact subwindows contain finitely many transverse shells, by compact resolvent uniform lower wall and strictly downward crossings established in the preceding packet. The joint spectral test norm on finitely many selected shells is the sum of the displayed positive definite shell norms. Every finite family of prescribed kernel values can be attained densely by smooth supported test sections: pick disjoint parameter neighborhoods for distinct roots, and project finite-support b vectors densely onto each finite-dimensional kernel. Consequently completing the quotient by null vectors yields the orthogonal Hilbert direct sum of these finite shell spaces with the positive weights w_m G^-1, and the physical mass acts by m_* multiplication. For this conventional joint spectral realization the high-mass part is a genuine pure-point physical mass spectrum. Its multiplicity count is the actual MMO asymptotic proved previously.

No joint spectral weight of this class exists for a compactly supported off-shell mass test interval. The continuous weighted-dual construction of source Sec.V is therefore not what this ordinary joint spectral average of the *same original counting kinematic operators* computes, even though it solves the formal algebraic-dual constraints. It is permissible to choose a different physical norm as long as the desired physical reality and representation properties are independently established. The analysis above makes the distinction explicit, including the three extended constraints and possible finite degeneracies. It does not settle the theory at mass zero, where δ_b could vanish or the continuation of K̃ functions is not controlled, nor does it classify all inequivalent possible quantizations.

Lean boundary: companion AOSJointRegularSpectralRigging.lean records exact determinant and derivative identity. The direct-integral strong commutation, local pushforward, matrix degeneracy argument and physical Hilbert completion are analytic proofs, not claimed as existing kernel formalization.
