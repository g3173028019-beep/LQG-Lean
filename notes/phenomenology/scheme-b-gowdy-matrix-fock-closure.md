[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original scheme-B hybrid Gowdy: finite-background full-mode quantum closure without commuting geometry

Primary source: arXiv:1006.2369v2 (https://arxiv.org/pdf/1006.2369), Eqs.(2.8),(4.1)–(4.3). Use the exact original homogeneous and Fock operator with its own inverse triad. The prior positive-fibre result in scheme A treats commuting scalar background coefficients, and the preceding GowdyInteractionExactSpectrum packet identifies the exact interaction-only all-mode operator. Here obtain a full Fock-domain result for genuinely noncommuting finite background compressions, along with a singular original geometry limit of their actual constraint spectra. No assertion of full infinite anisotropy/volume constraint self-adjointness or quantum Dirac rigging.

## 1. Actual finite background compression preserves the positive geometry Gram

Fix any finite nonempty set of positive, nonzero-volume background basis kets in one actual scheme-B superselection sector, for instance the rational orbit with ε=2. Let P_J be the orthogonal projector on their finite-dimensional span K_J with the true counting norm. Compress only geometry, leaving the entire infinite Fock space (or its original net θ-momentum-zero subspace). In the notation of the source Eq.(4.1) the genuine finite-background constraint is

    C_J = G⊗I + A⊗H0 + B⊗H_int.

Here G is the finite Hermitian matrix of the homogeneous constraint (2.8), A=P_J (2π |pθ|) P_J is strictly positive diagonal from the coefficient 32π²/(16π), and

    B=(16πγ²)^(-1) P_J R (Θσ+Θδ)^2 R P_J,
    R=[1/|pθ|^(1/4)]².

This B is a positive semidefinite matrix: its quadratic form is the norm square of (Θσ+Θδ)R P_J times the positive coefficient, since these finite-support source directional actions are symmetric. Intermediate background words in the square are evaluated in the *original* geometry before compression; one must not incorrectly replace B by a square of a compressed directional operator. A and B need not commute, because the inverse triad and pθ vary with actual volume and the actual angular shifts are nontrivial. All coefficients are exactly finite, no angular approximation of their entries is used.

For example a compression containing two connected background labels generally has distinct pθ values; if the interaction block between them is nonzero, A and B do not commute. The proof below does not need to assume such a coupling is generic: it applies to every actual finite set, including any with noncommuting matrices.

## 2. Self-adjointness on the original full Fock energy domain

The source Fock operators are H0=Σ_(m>0)m(N_m+N_-m) and H_int=Σ_(m>0)(N_m+N_-m+a_ma_-m+a_m†a_-m†)/m. On each scalar fibre F_b=H0+b H_int with b≥0, original two-mode squeezing gives positive frequencies sqrt(m²+2b), finite normal-order shift and a Fock-unitary transformation preserving D(H0). The preservation follows as in the original scheme-A analysis: squeeze parameters r_m=(1/4)log(1+2b/m²)=O(m^-2); the resulting weighted unweighted-pair coefficients m sinh(2r_m)=O(m^-1) are square-summable, twice-occupation energy weights comparable and Σm sinh²r_m finite. Finite-mode truncation on finite occupations and the inverse squeeze imply equality of the free-energy domains. Thus F_b is self-adjoint on D(H0), bounded below, with finite occupations a graph core. The b=0 case is just H0.

Now conjugate by bounded invertible A^(-1/2) on *geometry only* as a symmetric congruence:

    D=(A^(-1/2)⊗I) C_J (A^(-1/2)⊗I)
      = G̃⊗I + I⊗H0 + B̃⊗H_int,
    B̃=A^(-1/2) B A^(-1/2)≥0,
    G̃=A^(-1/2) G A^(-1/2).

Diagonalize the single finite Hermitian matrix B̃ by a finite-dimensional unitary. Without G̃, D is then a finite direct sum of stable F_b with b≥0, so is self-adjoint on K_J⊗D(H0). G̃ is a bounded Hermitian perturbation; D remains self-adjoint and bounded below. The operator on the original untransformed background is C_J=(A^(1/2)⊗I)D(A^(1/2)⊗I). A bounded invertible self-adjoint congruence of a self-adjoint operator is self-adjoint on the corresponding inverse-image domain: this follows directly by applying the definition of the adjoint to the identity <A^(1/2)x,D A^(1/2)y> and using surjectivity of the bounded invertible factor. Here all finite background matrices preserve K_J⊗D(H0), so the domain is exactly that space. The boundedness below of D gives a finite lower bound for C_J by comparison of finite A eigenvalues. Finite occupation vectors remain a graph core under the congruence and bounded perturbation.

This proves the exact all-mode finite-background compression is self-adjoint **without treating A,B as commuting scalar parameters**. The balanced Fock subspace reduces each constituent operator, hence the proof also applies there. Oscillator cutoff approximations converge in strong resolvent on the actual finite occupation core because the difference of omitted interaction pair amplitudes has squared norm bounded by a constant times Σ_(m>M)m^-2 for each fixed finite test. That is only a convergence argument, not a reason to define the original full-mode operator by a cutoff. No full finite-background construction uses the vacuum as an invariant sector.

## 3. Actual rational anisotropy covariance produces the singular interaction-dominated limit

On the chosen rational anisotropy orbit define U_q, q∈Q_{>0}, by (U_q f)(v,g,h)=f(v,g/q,h). The new background finite set is J_q=U_q J: it consists of actual different original geometry labels at the same respective volumes. Identify K_(J_q) with K_J using U_q.

All homogeneous translations commute with U_q, and their coefficients depend on v only, so G_q=G exactly. From λθ=v/(2gh) and pθ ∝ λθ², the free coefficient transforms exactly as A_q=q^-2 A. The two R factors each scale by q (Eq.4.3, R∝gh times function of v). All Θσ,Θδ words commute with this multiplicative translation on the chosen positive sector. Consequently B_q=q² B exactly, preserving its full noncommuting matrix structure. These are identities for the original shifted finite sets, not a heuristic background continuum rescaling.

In the identified Hilbert space set q→∞ along rational values. Then

    C_(J_q)/q² = q^-2 G⊗I + q^-4 A⊗H0 + B⊗H_int.

For each finite q this is self-adjoint by §2; its small positive free coefficient is not simply deleted at finite q. The limiting operator C_∞=B⊗H_int is self-adjoint: diagonalize B, and each finite block is either zero or a positive multiple of the exact self-adjoint interaction operator derived in gowdy-interaction-exact-spectrum.md. Its finite-background finite-occupation test space is a graph core, including the zero-eigenvalue blocks. On that core C_(J_q)/q² f→C_∞ f exactly term by term in norm. For nonreal z use the uniform self-adjoint resolvent estimate and dense core range of (C_∞−z) to prove strong resolvent convergence. Hence the spectral calculus converges for continuous compactly supported functions and bounded continuous functions via tightness of fixed vector spectral measures.

For any normalized background eigenvector u of B with eigenvalue b>0, the source balanced Fock vacuum Ω yields a genuine state u⊗Ω. Its rescaled constraint spectral probability converges weakly to the law b (Gumbel−Eulerγ), by the preceding true interaction spectral measure. In particular for every fixed spectral tolerance δ>0 the probability that |C_(J_q)/q²|<δ converges to the Gumbel mass of that interval (the endpoint measure is zero). An iterated normalized low-energy-window limit is

    lim_(δ↓0) lim_(q→∞) (2δ)^−1
       <u⊗Ω, 1_{|C_(J_q)|<q² δ} u⊗Ω>
         = b^-1 exp[−γ_E−exp(−γ_E)].

This is a concrete near-constraint spectral readout of the **actual full-mode finite-background operator** in the specified geometric scaling. It is not a group-averaged physical norm at fixed q, does not exchange the q and δ limits, and does not assert a point spectral eigenstate at zero.

## 4. Exact leading spectral-bottom divergence despite noncommuting geometry

Suppose B is not zero and let b_max>0 be its largest eigenvalue. Let a_min>0, a_max be the smallest and largest eigenvalues of the actual geometry matrix A. Set ε=q^-4. Because H0≥0, even for noncommuting A and B the following quadratic form comparison holds on their common domain:

    I⊗ε a_min H0 + B⊗H_int − O(q^-2) I
      ≤ C_(J_q)/q²
      ≤ I⊗ε a_max H0 + B⊗H_int + O(q^-2) I.

Here the O(q^-2) bound is simply q^-2 ||G||. Each comparison operator diagonalizes in B, so its exact Fock bottom in the b-eigenspace is the known squeezed ground-energy value for scalar coefficients A_free=ε a and B_int=b. For b>0, the previous exact singular-fibre asymptotic gives

    E_b(ε a)=−(b/2)log(1/ε)+O_{a,b}(1)

for fixed positive a, and for b=0 the bottom is 0. As there are finitely many b values, for small ε the smallest among these is attained in the maximal positive b block to leading logarithmic coefficient. The upper bound can alternatively be tested directly on an actual maximal-b eigenvector tensored with its appropriate scalar squeezed ground state: noncommuting A then enters only through its expectation between a_min,a_max, so no simultaneous diagonalization of the original matrices is hidden. The two comparison bounds therefore yield exactly

    inf σ(C_(J_q)/q²) = −(b_max/2)log(1/ε)+O(1)
                     = −2 b_max log q +O(1),

or in the original physical prefactor,

    inf σ(C_(J_q)) = −2 b_max q² log q +O(q²).

This is a genuine singular bottom for the finite-background all-mode source constraint; the increasingly anisotropic shape drives the free energy coefficient to zero and the inverse-triad interaction two-factor amplitude up, so positivity/stability of each finite-q fibre does not give a uniform lower bound in the original background labels. The asymptotic is not a property of the source homogeneous gravitational sector alone and cannot be derived from a Fock-vacuum truncation (H_int vacuum expectation vanishes). Full noncompact geometry domains, physical zero-constraint rigging and continuum inhomogeneity backreaction remain separate open issues.

## Lean boundary

SchemeBGowdyMatrixFockClosure.lean checks exact source rescaling and scalar sandwich algebra. Matrix Gram positivity, noncommuting congruence, full Fock domain SA, strong resolvent and spectral-bottom asymptotic are analytic proofs, not asserted full Lean verification.
