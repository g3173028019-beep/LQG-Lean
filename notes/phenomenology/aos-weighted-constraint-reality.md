[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Extended AOS: exact reality condition for mass-dependent b norm

Primary source: arXiv:2306.06090, Sec.V, Eqs.(5.4)–(5.6), https://arxiv.org/pdf/2306.06090. The source discusses both absorbing the divergent geometric norm into the mass profile and altering the b-sector kinematic product via a decaying diagonal weight, then states the latter as a physical inner product. These two interpretations must be separated. The preceding two packets established exact recurrence modes and the comparison spectral shell count; the present finite-entry check identifies exactly which operator-reality condition would change under the *kinematic* interpretation.

On a fixed positive orientation semilattice n≥0, a∈(0,1], let A_n=(1/2)sqrt((n+a)(n+a+1))>0. The actual original source Ω row is

    Ω_(n,n+1)= i A_n,    Ω_(n+1,n)=−i A_n.

For fixed μ=L0 m and d=γ|δ_b|, the source geometric zero constraint is h=Ω²+2μΩ+d²(n+a)². Its complete nearest and next-nearest off-diagonal links are

    h_(n,n+1)=2i μ A_n,     h_(n+1,n)=−2i μ A_n,
    h_(n,n+2)=−A_n A_(n+1)=h_(n+2,n).

The two-hop link is always nonzero and the first-hop link nonzero whenever μ≠0. The diagonal is real. In the raw counting product the matrix is Hermitian on finite support. Now let w_n>0 and take the altered diagonal inner product <ψ,φ>_w=Σ_n w_n overline{ψ_n}φ_n without changing the numerical action of Ω or h. Symmetry on finite-support vectors e_n,e_j is equivalent to

    w_n h_(n,j) = w_j overline{h_(j,n)}.

Because the original matrix is Hermitian this reduces to (w_n−w_j)h_(n,j)=0. Consequently:

* At every nonzero mass, h is symmetric in this new weight iff all w_n are equal. The first-hop link propagates the equality along the entire halfline.
* At zero mass its square is symmetric iff w_n is constant separately on each parity class, since the two-hop link remains nonzero.
* Ω itself requires constant weights for every mass.

In particular any strictly decaying exponential, whether the exact critical R^-2n from the prior recurrence theorem or the fixed stronger factor of Eq.(5.6), fails this unchanged-operator kinematic symmetry condition. The obstruction already occurs between two compact-support vectors, so no boundary domain choice at infinity can cure it while retaining the original finite-support operator. The diagonal flux remains symmetric, but that alone is insufficient for constraint reality.

There is a formally natural alternative: given the weighted space H_w, the unitary U_w:H_w→ℓ² with (U_w ψ)_n=√w_n ψ_n conjugates the original self-adjoint form realization h into the weighted space, defining h_w=U_w^-1 h U_w. In coefficients,

    (h_w)_(n,j) = √(w_j/w_n) h_(n,j).

This restores symmetry and the exact operator spectrum, but it also changes the recurrence coefficients. It cannot simultaneously preserve the original growing off-shell solution and turn it into a zero eigenvector: a normalizable weighted kernel vector of h_w would map to a counting-Hilbert zero eigenvector of h. At an off-shell mass no such vector exists, as established previously. Thus the weighted kinematic **and unchanged constraint** reading does not obtain a new self-adjoint realization with continuous zero modes by simply altering the diagonal product.

A different physical rigging norm on algebraic-dual solution coefficients is not subject to this kinematic finite-support symmetry test: finite-support basis vectors are not physical solutions, and the constraint itself vanishes on the solution space. The source's Eq.(5.6) may instead be understood purely in this latter sense. On that interpretation the relevant remaining question is the representation and reality conditions for physical Dirac observables, not Hermiticity of the same bare b stencil in the reweighted kinematics. Our result neither disproves this alternative physical norm nor assumes that its conjugated representation represents the same observables without proof.

Lean boundary: the source's nonzero matrix links and finite-entry algebra are explicit; AOSWeightedConstraintReality.lean contains the exact zero-product weight equality and nonconstant exponential obstruction. Halfline extension, self-adjoint conjugation and algebraic-dual interpretation are analytic statements separate from those core Lean identities.
