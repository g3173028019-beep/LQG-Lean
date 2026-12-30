[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The strict natural OUTPUT inverse-AL-volume master is genuinely not densely defined for the original HLL scalar: explicit zero-volume target and nonzero original adjoint exterior channel

The preceding natural inverse-volume output-weighted master construction proved a monotone closed form limit as ε↓0 but left open whether the actual strict limit is densely defined in the original Gauss Hilbert space. Its exact obstruction is a finite zero-volume target with nonzero original scalar/vector formal adjoint image. We now construct such a target for the ORIGINAL FULL HLL scalar, at fixed physical ħ, every β>0 and every finite Λ, with the true signed rightmost volume-coframe ordering. The calculation uses a genuine old trivalent zero-volume Gauss network and the adjoint ordering on its empty exterior plaquette. A seven-half-spin algebraic spectral calculation (not a fitted eigenvalue or an unverified numerical root) gives a strictly nonzero original adjoint channel. Consequently the strict output inverse-volume positive master limit of the preceding note has a proper closed domain-support subspace, in fact infinite codimension on sufficiently large finite original graphs with planar spectators. This is an actual nonperturbative domain result about that precisely specified proper master weighting; it does not alter either original positive dust clock, and does not justify excluding arbitrary zero-volume configurations from their physical Hilbert spaces.

## Exact zero-volume target and the ACTUAL reversed scalar word

Use the genuine trivalent finite Gauss theta network θ from canonical-dust-trivalent-clock-volume.md, with at the active vertex c one spin-1 positive x leg (symmetric half-spin labels 0,1), one positive y half-spin (2) and one positive z half-spin (3). Other paths join at a distant endpoint; the negative y/z exterior square meeting c is initially Haar-empty. As established exactly earlier, every AL vertex volume of θ is zero. In the original scalar C_c the selected exterior (−y,−z) plaquette parity component of the Euclidean term is a fixed nonzero multiple of

    tr[(U_□−U_□^(-1)) (E_+−E_−)],
    E_±=h_(x±)[h_(x±)^(-1),V_c].

It is important now to use the FORMAL ADJOINT of that original word, not its forward action. Each E_± is self-adjoint as a matrix on the original link Hilbert space times its fundamental auxiliary index: it equals V_c−h_(x±)V_c h_(x±)^(-1), conjugation by a genuine unitary matrix holonomy multiplier. The plaquette factor U−U^-1 is anti-Hermitian. Thus, up to a fixed nonzero overall sign and conjugate physical coefficient, the actual selected component of C_c,0^†θ is the REVERSED trace

    tr[(E_+−E_−)(U_□−U_□^(-1))] θ.

The plaquette multiplication now acts FIRST, so it is essential to evaluate the genuine AL-volume coframe operators on the enlarged state with the two new physical half-spins at c. The previous forward matrix Cθ≠0 does not prove this reversed statement, and is not substituted for this calculation. The auxiliary h_(x±) conjugations preserve all actual edge-spin parities, and the new exterior plaquette component still toggles exactly its four links. Hence this adjoint exterior Euclidean channel cannot be canceled by the adjoint Lorentzian scalar term: its true two-plaquette boundary XOR has zero, six or eight edges, not this single four-edge boundary on the sufficiently large cubic graph. The cosmological V term also preserves parity. This is exactly the same genuine finite-word parity argument as for the forward scalar, now applied with the adjoint ordering. It suffices to establish nonzero output of the indicated reversed local trace.

## Auxiliary trace as a seven-spin genuine SU(2) intertwiner

After multiplying the initially empty exterior plaquette, its two outgoing physical half-spin indices at c are labels 4,5 on the negative y,z legs. The remaining plaquette corners are bivalent with their unique transmissions. The matrix U−U^-1 is traceless in the fundamental index (for SU(2), U+U^-1 is a multiple of identity), so its tensor at c is purely the spin-1 triplet of the new pair, using the usual invariant epsilon identification of a dual fundamental index. The actual matrix multiplication of this plaquette factor on the old physical singlet, regarded with its incoming fundamental auxiliary index, is a nonzero SU(2) intertwiner from auxiliary spin 1/2 to the enlarged physical space tensored with the outgoing auxiliary spin 1/2. The factor old trivalent singlet is unchanged at this stage. In the spin-1 of the new pair tensored with spin 1/2 there is exactly one spin-1/2 representation, so the intertwiner is, up to a fixed nonzero normalization/phase, its genuine Clebsch–Gordan embedding. This is the same epsilon convention used in the earlier original exterior-plaque calculations. The nonzero normalization follows from the nonzero Haar traceless plaquette multiplier. Neither a free new independent color polarization nor a spin-3/2 auxiliary component may be inserted in this trace; the actual equivariance forces the indicated spin-1/2 coupling.

Write the new two physical halves as 4,5 and the auxiliary as 6. On these seven halves the actual old spin-one leg is still the symmetric pair (0,1). In the total M=1/2 magnetic sector (3 down spins, 35 basis states ordered lexicographically) use f = (old physical singlet) ⊗ (new physical triplet coupled with aux to J_total=1/2,M=1/2). Up to nonzero factors, the old four-half vector on the two-down configurations (01),(02),(03),(12),(13),(23) has coefficients (2,−1,−1,−1,−1,2), and the genuine new triplet/aux doublet component with one down in the triple (4,5,6) has coefficients (−1,−1,2). These are the explicit standard scalar and doublet Clebsch combinations, checked by symmetry of pairs and total-spin raising. Thus f is exactly the unnormalized seven-half-spin vector implemented in the Lean file. The choice of epsilon orientation or common dual-aux convention may change the common sign and interchange the ± labels below, but not the nonvanishing.

The actual centered AL Q now uses the OLD spin-one +x leg and BOTH new negative transverse legs at c:

    Q=(J₀+J₁)·[(J₂−J₄)×(J₃−J₅)].

The actual coframe difference E_+−E_− conjugates that volume by the corresponding fundamental x holonomy on the two opposite axes. As in the prior exact coframe proof it shifts the x source angular momentum by ± the true auxiliary spin J₆, with common overall convention sign. Its two actual shifted volume arguments are therefore \((J₀+J₁±J₆)·[(J₂−J₄)×(J₃−J₅)]\). Write D_{abc}=[P_ab,P_bc] on half-spin factors; the true cubic grasp is iD/4 (up to the common orientation). Set

    L_± = Σ_(a=0,1,6) s_a [D_(a23)−D_(a43)−D_(a25)+D_(a45)],
    s₀=s₁=1, s₆=±1;    X_±=−L_±².

Their genuine two shifted volumes are a common positive constant times X_±^(1/4). The actual difference E_+−E_− is, up to sign, the difference of these two actual shifts since the unswitched V terms cancel. No replacement of the old or new volume by an expectation value has been made. Each X acts before any artificial elimination of the auxiliary index, commutes with the total SU(2), and preserves the old symmetrized 0,1 pair. All calculations take place in the actual finite representation of the enlarged physical+auxiliary magnetic coordinates.

Take for a physical final test g the product singlets (02)(14)(35) and the auxiliary up. Its actual physical projection to the symmetric (0,1) pair can be inserted without changing the matrix elements with X_±^(1/4)f, by the exact exchange symmetry of the operators and f. The physical test after symmetrization is a legitimate invariant old/new six-half-spin intertwiner. To see why this tests the actual reversed scalar trace rather than just an arbitrary auxiliary amplitude, regard the plaquette multiplication on θ as the equivariant embedding described above. The shifted-volume difference is equivariant on its combined physical+auxiliary output. Projecting the physical output on any Gauss singlet g leaves an equivariant operator from the incoming auxiliary spin-1/2 to the outgoing spin-1/2. By Schur that operator is a scalar multiple of the identity, whose up/up component is exactly the pairing ⟨g⊗up, (X_+^(1/4)−X_-^(1/4)) f⟩ times the common nonzero factors. Its actual fundamental trace equals twice that component. Hence a nonzero pairing proves the desired genuine scalar exterior reversed trace. This is why the new physical triplet must be coupled with the auxiliary BEFORE applying the volume: naively using a new pair singlet as the input or projecting the auxiliary out first would compute the wrong adjoint word.

## Exact algebraic volume-root sign for the reversed channel

The accompanying finite Lean magnetic permutation matrix calculation with 35 states proves the following Krylov identities on the explicit f (all numbers integers):

    X_+^4 f =140 X_+³ f−4384 X_+² f+38400 X_+ f,
    X_-^4 f =236 X_-³ f−12832 X_-² f+9728 X_- f.

Thus their cyclic spectral supports are subsets of the roots of

    x(x−16)(x−24)(x−100),
    x(x−152)(x²−84x+64),

respectively. They are genuinely nonnegative self-adjoint finite matrices. Since these polynomial roots are distinct, the cross-spectral weights between g and f are uniquely determined by the four moments k=0,1,2,3. The exact Lean calculation gives

    ⟨g,X_+^k f⟩ = (0,−336,−38976,−3983616)_k,
    ⟨g,X_-^k f⟩ = (0,240,20160,1678080)_k.

For the plus channel the exact weights at (0,16,24,100) are (0,4,0,−4), as follows by these moments or direct Vandermonde inversion. Thus

    ⟨g,X_+^(1/4) f⟩ = 4(16^(1/4)−100^(1/4))<0.

For the minus channel set x_−=42−10√17>0, x_+=42+10√17, distinct and both below 152. The exact weights at (0,x_−,x_+,152) are (0,−A,+A,0) with A=12/√17>0. Their first moment is A(x_+−x_−)=240, second is 240(x_++x_−)=20160, and third 240[(x_++x_−)²−x_+x_−]=1678080. The exact moments therefore give

    ⟨g,X_-^(1/4) f⟩ = A(x_+^(1/4)−x_−^(1/4))>0.

These two actual spectral differences have strictly opposite signs, so their difference is rigorously nonzero without numerical eigenvalues or approximating a fourth root near zero. Combined with the preceding actual trace, parity and finite-spin contraction argument this proves

    θ∈Dom C_c^† (finite test),   V_c θ=0,   C_c^† θ ≠0

for the FULL original formal adjoint scalar word, even including the true nested Lorentzian and finite cosmological contributions. No result about a sign of the Brown radicand or a scalar kernel is inferred from this nonzero channel. It is a true zero-volume TARGET witness for the original scalar; the earlier nonzero forward-on-zero input witness alone was insufficient for the inverse output problem.

## Consequence for the genuine strict inverse-volume master form limit

For the previously specified actual weighted output word Z_ε=closure((V_c+ε)^(-1/2) C_c,0) the exact finite-test adjoint relation with this normalized zero-volume target gives on its actual minimal domain

    |〈C_c^†θ,ψ〉|² / ε = |〈θ,Z_ε ψ〉|² ≤ ||Z_ε ψ||² ≤ q_ε(ψ).

If ψ lies in the domain of the true monotone strict inverse limit q₀=sup_(ε>0) q_ε with finite value, then every ε>0 satisfies this inequality, forcing 〈C_c^†θ,ψ〉=0. Since the genuine finite-spin vector C_c^†θ is nonzero, Dom q₀ lies in a proper closed hyperplane of the original Gauss Hilbert space. Hence the natural strict OUTPUT inverse-volume master is actually NONDENSELY DEFINED at this original finite graph, not merely an unproven density property. Positivity and the former monotone limit theorem therefore give its represented operator only on its closed domain-support subspace, with the resolvent limit projected to that subspace, not a genuine densely defined self-adjoint master on the whole original Hilbert space. The previously established ε>0 regularized true master remains exactly well-defined, as does its controlled ε→0 semiclassical diagonal on physical regular states; there is no contradiction. If one used the pseudoinverse zero on the true V=0 output or a different ordering, this particular obstruction could change, but that is not the strict spectral inverse considered and is not proposed as an undisclosed replacement.

On a sufficiently large fixed graph choose a distant buffered planar spectator loop disjoint from the entire original full scalar word neighborhood of c and its old theta seed. Tensor θ with each of an infinite orthonormal sequence of finite-spin gauge-invariant spectator loop states η_j (different representations suffice). The exact V_c=0 property and the finite adjoint output relation are unchanged, with C_c^†(θ⊗η_j)=(C_c^†θ)⊗η_j by true disjoint support. These nonzero output images are mutually orthogonal (the spectator states are untouched). Apply the same strict inverse bound to all these zero-volume complete targets. The closed domain-support complement therefore contains an infinite-dimensional subspace; the strict inverse-volume output master has INFINITE CODIMENSION domain closure in that fixed sufficiently large original physical finite graph. This conclusion concerns that proper master weighting and its actual minimal weighted-word closure. It does not imply that the original physical H_G,H_B are ill-defined; their true positive-root form sums are well-defined and the earlier trivalent physical volume-transition demonstrates real dynamics in exactly such microscopic geometry. It identifies a concrete and severe obstacle to simply inserting a strict inverse AL volume as if it were a harmless global density correction. The regular weighted master and its joint shrinking regulator semiclassical limit now have a mathematically necessary distinction from setting the regulator to zero first on the full original quantum state space.

**Proof scope:** Lean verifies every stated integer seven-spin Krylov recurrence and cross moment, together with the exact spectral-weight moment algebra. The original reversed trace's SU(2) intertwiner/auxiliary projection, full parity separation, genuine positive spectral root signs, nondense strict-limit form and buffered spectator extension are the analytic proof above.
