[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original closed self-dual LQC: reality norm versus scalar-clock generator

Primary source: Edward Wilson-Ewing, *Loop quantum cosmology with self-dual variables*, arXiv:1503.07855, PDF pp.7–10, https://arxiv.org/pdf/1503.07855 . Eq.(54) is the actual diagonal Hilbert-space norm of the non-normalized volume basis, Eq.(55) displays the nonunitary normalized shift, Eq.(56) defines the constraint ordering, Eqs.(58)–(60) assume an essentially self-adjoint positive Θ to obtain the scalar clock, Eqs.(62)–(64) give parity and the exact positive-volume difference expression, and Eqs.(65)–(73) compare with standard LQC. The source explicitly retains the non-normalized basis after (55). This result concerns that ordering, not self-dual LQC universally.

## 1. The actual reality-condition Hilbert space and finite-support core

Write the source volume lattice as ν_n=ε+2n, n≥0, 0<ε≤2. On the positive sector (54) gives

    <ν_j|ν_k>=δ_jk W_j,
    W_j=exp(c ν_j^(2/3)),
    c=3 ℓ_o λ_m^(2/3)/(4(2πGℏ)^(1/3))>0.

The span of these kets is a dense invariant domain E of the finite stencil; positivity of ν, decoupling of singular volume and negative sectors are exact as in the source. This weighted representation follows the specified quantum reality conditions. In the orthonormal basis e_j=|ν_j>/√W_j the normalized operator entries are obtained by conjugation with diag(√W_j). In particular, one must not silently treat the original coordinate coefficients as normalized ones.

For clarity, let a(ν)=3πGℏ²(ν+2)√(ν(ν+4))/16 and

    b(ν)=3 ℓ_o (2πGℏ λ_m)^(2/3) (ν(ν+2))^(5/6)/8.

All parameters are positive in the spatially closed model. Here b(ν)>0 for every ν>0.

The two real entries of Θ at separation 2 in (64) are exactly

    Θ_(ν,ν+2)=+b(ν),
    Θ_(ν+2,ν)=−b(ν).

There is also a sign discrepancy between (56) and (64): the second line of (56), multiplied by −2, is +b Q(N_+−N_−)Q. Since (57) shifts the ket forward and the explicit footnote to (64) says that N_+ acts on wavefunction coordinates backwards, (56) instead gives the reversed signs relative to the displayed (64). Neither expression has an imaginary prefactor. Both have reciprocal anti-signed real entries; the argument below uses the printed (64), and reversing the overall nearest-neighbor sign in all pair/current formulas gives the identical obstruction for (56). The fourth-neighbor and diagonal terms are not involved in this test. Step functions are one at each of these admissible edges. Eq.(64) has a row coefficient for Ψ(ν+2), whereas Eq.(57) specifies the opposite direction on a basis ket; keeping this distinction is what identifies the (56)/(64) sign discrepancy; it cannot restore symmetry.

## 2. Exact local obstruction, independently of positive diagonal norm

For u=|ν>, v=|ν+2>, the asymmetric pairing is

    <u,Θv>−<Θu,v> = (Wν+Wν+2)b(ν)>0.

This is not a boundary condition at infinity. It is a two-coordinate defect in the dense finite-support core E of every positive superselection lattice. Consequently the restriction of Θ to E is not symmetric and has no symmetric, hence no self-adjoint, extension agreeing with the original expression there. The operator cannot be essentially self-adjoint on E. The closed-model curvature term is essential to the sign contradiction; it is nonzero for all ℓ_o>0.

Moreover, an arbitrary alternative positive diagonal weight gives exactly the same contradiction. A positive Hilbert-space metric making the original volume operator symmetric on the coordinate kets must be diagonal, because for distinct real volume eigenvalues v_j≠v_k,

    (v_j−v_k)<ν_j,ν_k>=0.

Thus simply reweighting the Hilbert space to retain the same volume reality requirement cannot resolve the obstruction. This statement does not rule out an explicitly changed quantization, a different observable, a non-diagonal indefinite metric not implementing this reality condition, or a different constraint rigging.

A second independent defect is present at stencil separation 4: (64) gives reciprocal real entries −a(ν), but Wν+4>Wν, and their weighted transpose difference is a(ν)(Wν+4−Wν)>0. Even replacing the real antisymmetric nearest-neighbor term by an imaginary one would not on its own fix the original fourth-neighbor norm inconsistency.

Parity does not help. The source proves ΠΘΠ=Θ and the positive and negative sectors decouple. For parity-even physical candidates use u_+=(u+Πu)/√2 and v_+=(v+Πv)/√2. Since W is even and Π preserves the scalar product, <u_+,Θv_+>−<Θu_+,v_+> is the very same positive defect. No projection to the indicated parity sector removes it.

## 3. The normalized phase witness and scalar-clock current

In the original normalized basis e=u/√Wν, f=v/√Wν+2 define r=√(Wν/Wν+2)>0, s=1/r. Then

    <e,Θf>=b r,   <f,Θe>=−b s.

The normalized state z=(e+i f)/√2 belongs to E. The diagonal contributions are real. Its expectation has an exactly nonzero imaginary part:

    Im <z,Θz>= b(r+s)/2 ≥ b>0.

The inequality uses r+s≥2; the strictly positive statement itself does not require that bound. This is a norm-one witness on actual finite-support gravitational states for every ν. Since b(ν) grows as const ν^(5/3) and r,s→1, the imaginary expectation is unbounded as ν grows: the defect cannot be removed by a bounded correction operator. Estimates follow directly from (ν(ν+2))^(5/6) and the mean-value bound on (ν+2)^(2/3)−ν^(2/3) ~ (4/3)ν^(-1/3).

If a twice strongly differentiable solution of the original massless-scalar Eq.(58) begins at z (with derivative in its natural domain), the usual candidate real Klein–Gordon flux

    J(φ)=i(<Ψ,∂φΨ>−<∂φΨ,Ψ>)

satisfies, by differentiating in the specified reality norm (conjugate-linear first argument),

    J'=i(<Ψ,∂φ²Ψ>−<∂φ²Ψ,Ψ>)
      =2 Im<Ψ,ΘΨ>/ℏ².

Hence at such a slice J'=b(r+s)/ℏ²>0 for (64), or its negative for (56). This is a conditional derivative identity, not existence of an infinite-dimensional strong solution for arbitrary initial data. It already excludes conservation of the usual current for unrestricted finite-support initial data if one tries to implement the source's second-order dynamics. In particular there is no nonnegative self-adjoint H in the stated Hilbert space with H²|_E=Θ|_E: H² would be symmetric. The specific unitary clock formula (59)–(60) therefore does not follow under the operator and reality norm actually specified.

This does not overturn the exact decoupling of |ν=0> in (61), the underlying classical effective bounce, or standard real-variable LQC. It establishes a direct failure of the assumed spectral step for the chosen closed self-dual operator. A different ordering or rigorous alternative rigging would need to be developed and verified before the advertised positive-frequency Hilbert evolution can be deduced.

## Lean boundary

SelfDualClosedRealityClock.lean contains the finite, ordered-field reciprocal-entry obstruction, equal distant-entry weighted defect, parity normalization and strict phase-expectation sign. The concrete exponential/rational-power asymptotics, Hilbert domain, and KG differentiation are analytic statements proved above, not claims of full Lean verification or a reconstructed full physical Hilbert space.
