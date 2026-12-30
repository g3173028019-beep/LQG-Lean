[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual hybrid longitudinal inflaton: noncommuting quantum-background UV-renormalized operator at every finite background compression, all Fock modes

Use the original longitudinal gauge ordered Hamiltonian of Fernández-Méndez–Mena Marugán–Olmedo arXiv:1307.5222 §§III.B.2, Eqs.(51)–(52). Earlier packets found genuine all-mode instantaneous action divergence and the actual noncommuting operator-valued leading logarithm. Here give the positive construction: with precisely the compressed inverse-free operator-valued energy subtraction, the original source mode Hamiltonians, including all subleading source terms and all low modes, have a self-adjoint cutoff-independent completion at any fixed suitable finite background compression. The quantum background matrices need not commute. The ultraviolet counterterm is a specified new renormalization of the source expression, not claimed already present in the paper. Full noncompact quantum-background removal remains open.

## 1. Genuine finite quantum background, not a frozen c-number

Take P projecting to a finite span of actual positive volume kets tensor a finite smooth compactly supported scalar-field subspace. We use backgrounds on which the source coefficients compress to Hermitian matrices: one completely explicit class, without changing any displayed source matrix element, consists of scalar test subspaces of fixed even parity. In (52b) the Λ0 πφ²φ term flips parity and compresses to zero there, while the remaining φπφ+πφφ term is Hermitian. The other displayed source terms are already symmetric on the indicated core. All volume intermediate shifts/squares in (51)–(52) are evaluated **before** P compression. No replacement by squares of truncated directional matrices is made.

In this exact compressed space K, the source mode formula is
```
C_R = G⊗1 + M H0 
   + A Σ_(w≤R) w^-1 X_m^+
   + D Σ_(w≤R) w^-1 N_m + D3 Σ_(w≤R) w^-3 N_m
   + E Σ_(w≤R) i w^-2 X_m^- + F Σ_(w≤R) w^-3 X_m^+,
H0=Σ_all w_m N_m,  w_m=2π|n|, genuine real T³ modes.
```
Here G=P C0 P, M=P[16πG_N B^(-2/3)]P>0 with B=original inverse volume; A=P[4πG_N B^-1/3 F_infty^+ B^-1/3]P. The other Hermitian matrices D,D3,E,F are precisely the source F^- number correction and w^-3 number/pair correction, and (52b) w^-2 imaginary pair coefficient. They are finite and need not commute with A or M. The free term on modes above the interaction cutoff is retained as decoupled spectators; the original finite-mode cutoff can equivalently be embedded with this spectator free energy. The equal coefficients of sine/cos partners preserve original torus rotations (translation momentum). A genuine noncommuting example has at least two connected volume kets spanning distinct inverse volume eigenvalues: M is diagonal in volume, A has the actual nonzero Ω0² off-diagonal block.

Define renormalized source finite cutoff by adding the **matrix** subtraction
```
C_R^ren = C_R + (A M^-1 A) Σ_(W < w≤R) w^-3.
```
Here W is any sufficiently large fixed ultraviolet threshold; changing W alters only a finite bounded background matrix. This is the earlier precise leading counterterm in this compressed theory. If P commutes with M_original, A M^-1 A need not equal P(A_original M_original^-1 A_original)P; the latter includes positive excursions outside P. We do not identify these distinct operators when geometry cutoff is finite.

## 2. Exact conditional squeeze after positive congruence

Normalize by a bounded invertible positive congruence (not a similarity):
D_R=M^-1/2 C_R^ren M^-1/2.
All homogeneous matrices become tilde matrices by the corresponding congruence. The leading free coefficient is the identity and the exact leading pair matrix a=M^-1/2 A M^-1/2 is Hermitian. The normalized counterterm is exactly a² Σ w^-3. Diagonalize just a by a finite-dimensional unitary with eigenvalues a_j and projectors P_j. Choose W so w²>4 max_j |a_j| for w>W (enlarge if needed). For a-j eigenchannel, high-mode oscillator
w N_m+(a_j/w)(a_m†²+a_m²)
has the exact squeeze frequency Ω_(j,m)=sqrt(w²−4a_j²/w²)>0 and vacuum shift e_(j,m)=(Ω_(j,m)−w)/2. Let S_(j,R) be the product single-mode squeezing over W<w≤R with real signed parameters satisfying tanh(2 r_(j,m))=±2a_j/w² in the corresponding diagonalization convention. Since r_(j,m)=O(w^-2), Σ sinh² r finite in the actual T³ lattice (Σ w^-4<∞). The Fock unitaries converge strongly with their adjoints as R→∞ to S_j (fix the normalized squeezed vacuum phase by positive vacuum overlap, and extend convergence from finite occupation vectors). The controlled/background conditional unitary U_R=Σ P_j⊗S_(j,R) thus converges strongly with adjoints to U.

Upon conjugating by U_R, the counterterm removes exactly the sole leading divergent scalar in each diagonalized high-mode eigenchannel:
```
e_(j,m)+a_j²/w³
  = −4 a_j^4/[w^5 (Ω_(j,m)+w)²].
```
This exact rationalization follows by e=−2a_j²/[w²(Ω+w)] and Ω−w=−4a_j²/[w²(Ω+w)]. Its O(w^-7) tail is absolutely summable. The renormalized diagonal high operator converges on the common free high graph D(H0_high) to T=Σ_j P_j[Σ_(w>W) Ω_(j,m)N_m+∑_(w>W)(e_(j,m)+a_j²/w³)]. Its graph norm is equivalent to H0_high because frequencies comparable to w and the finite constants converge; T is exactly self-adjoint, bounded below. This holds for either sign of a_j. The squeezed domain in the original Fock representation is deliberately different from the bare finite occupation domain: the three-dimensional squeeze generally does not preserve D(H0) or even its form domain.

## 3. True noncommuting subleading source terms remain controlled after dressing

The high source corrections before squeezing are sums of N_m/w, N_m/w³, i X_m^-/w², X_m^+/w³ with finite matrix coefficients. Let O be any such high operator. For a scalar squeeze S_j the exact mode transformations replace N_m by cosh(2r_m)N_m plus sinh²r_m and a signed (1/2)sinh(2r_m) X_m^+; X_m^+ by cosh(2r_m)X_m^+ plus sinh(2r_m)(2N_m+1); iX_m^- is invariant for a real squeeze. Thus S_j^* O S_j has number terms with coefficients O(w^-1) or lower, pair coefficients in ℓ² (w^-2 or lower), and absolutely convergent c-number shifts (w^-1 sinh²r=O(w^-5), w^-³ sinh r=O(w^-5), etc.). These identities can first be checked for finite cutoffs and then on the H0 graph domain by the following estimates.

For any (c_m)∈ℓ², the paired annihilation sum P(c)=∑ c_m a_m² obeys
||P(c)ψ||≤||c||₂ ||N_total ψ||, since ∑ N_m(N_m−1)≤N_total². For creation use the exact commutator [P(c),P(c)^*]=Σ |c_m|²(4N_m+2), giving a uniform norm bound by C||c||₂(||N_total ψ||+||ψ||) and convergence of ℓ² tails. On high modes w>W, N_total≤H0_high/W, while N_m/w sums have relative H0 bound ≤W^-2. These estimates show that the transformed high subleading total is T-graph bounded with arbitrarily small bound by choosing W large (matrix norms finite, squeeze coefficients uniformly O(w^-2)). The constants need not be uniformly bounded as geometry compression is varied; W is chosen for this compression. All transformed subleading terms on D(H0_high) are symmetric in their original combined matrices, by graph convergence of the finite-cutoff symmetric forms.

Most importantly, noncommuting matrix coefficients are **not** simultaneously diagonalized. The (i,j) block of a transformed source term with coefficient D is D_ij S_i^* O S_j. Its norm on ψ is bounded by |D_ij| ||O S_j ψ|| = |D_ij| ||S_j^* O S_j ψ||, exactly the lower-frequency graph estimate above; no H0-domain preservation by S_i^*S_j is invoked. The mixed block operator is well-defined on D(H0_high): the exact squeeze on each mode, applied to a fixed H0 graph vector, puts it in the domain of the specific lower-order O by closedness/finite-cutoff convergence. The resulting operator has arbitrarily small T-relative bound. Constant homogeneous G similarly becomes the bounded block U^* G U, not a series of unbounded commutators. Consequently the high operator L_high=T+actual transformed high corrections+U^*G U is self-adjoint on D(H0_high) by Kato–Rellich and has the original finite high-occupation subspace as graph core (graph equivalence). All these results hold also at any finite interaction cutoff with free spectators and conditional U_R, uniformly in R≥W.

## 4. Full low modes included, even without an artificial stability assumption

There are finitely many genuine modes w≤W. They need not each be stable; they are not deleted. The high dressing unitary acts only on high modes, so their actual quadratic coefficients become bounded operators U^* ~tilde M U in the background×high Fock space for each finite matrix ~tilde M. Their coefficients multiplying low occupation number are linear, and each pair creation/annihilation changes the total low occupation by two. Decompose into even/odd total low-number sectors and consecutive blocks of step two. At each fixed block the low Fock multiplicity is finite, and its diagonal block is the self-adjoint high operator plus bounded Hermitian coefficients (finite low occupations), hence self-adjoint on the common high graph domain. Its neighboring off-diagonal maps are bounded with norms ≤C(n+1), because the finitely many low oscillator ladder pair amplitudes are ≤n+2 times their fixed matrix coefficients. Thus the exact full dressed operator is a symmetric block Jacobi operator with linear off-diagonal growth and self-adjoint onsite blocks.

For its deficiency vector, testing against a single block shows its component is in the onsite domain (the neighboring maps are bounded). Sum imaginary parts through block N at spectral defect i or −i. Internal terms cancel exactly; only boundary block remains, yielding
```
Σ_(n≤N)||ψ_n||² ≤ C(N+1)||ψ_N||||ψ_(N+1)||.
```
A nonzero ℓ² deficiency vector would require ∑_N (||ψ_N||²+||ψ_(N+1)||²)=∞ by the harmonic lower bound, contradiction. Both deficiency spaces vanish. Hence the original finite-low-occupation tensor D(H0_high) block domain is an essential core, and by onsite graph core density finite high occupations suffice. This completes the **entire Fock operator** in the dressed normalized representation, without assuming low finite oscillators are positive, without truncating the number of perturbation modes, and with its true noncommuting background matrices.

## 5. Actual strong resolvent cutoff removal and original matrix product

Let L_R=U_R^* D_R U_R with R≥W. On every fixed finite low/high occupation test in the proven graph core, L_R→L in norm: the diagonal high frequencies on occupied modes stabilize and the corrected scalar sum has absolutely convergent w^-7 tail; the high transformed lower-order coefficients converge by ℓ² pair tail, summable constants and diagonal number terms; the mixed background blocks use strong convergence of S_i,R^* S_j,R and these same transformed coefficients on the finite occupation tests. The low quadratic terms converge on those finite tests by strong convergence of their bounded controlled coefficients. Since all L_R and L are self-adjoint with this limit graph core, their nonreal resolvents converge strongly by the dense range estimate (L−z)core and uniform |Im z|^-1 bound. Strong U_R and adjoints transfer this to the normalized operators D_R.

Return to the actual original matrix congruence, C^ren=M^1/2 U L U^* M^1/2, which is self-adjoint on the inverse-image domain: bounded invertible congruence preserves self-adjointness by the definition of the adjoint (test y through the surjective bounded factor). For φ in the dressed core, take f_R=M^-1/2 U_R φ. Then f_R→M^-1/2 Uφ, and the actual C_R^ren f_R=M^1/2 U_R L_R φ converges in norm to C^ren M^-1/2 Uφ. These are a graph-core approximating family in the actual original Hilbert norm. The same resolvent argument gives C_R^ren→C^ren strong resolvent. Thus actual all-mode renormalized unitary constraint-parameter groups converge strongly uniformly on compact time intervals, and spectral calculus converges at continuous windows. Equal sine/cos corrections and squeezes maintain the original torus translation symmetry, so the argument restricts to its invariant physical momentum sector.

## Scope

At a genuine finite quantum background compression with noncommuting source matrices, this is a full positive mathematical renormalization construction: operator-valued subtraction determined by the earlier divergence, exact high conditional squeeze, all actual low and subleading high terms, self-adjoint closure and ultraviolet cutoff removal. It is not a proof that the original unrenormalized source instantaneous operator exists or that the counterterm has a unique physical normalization. Removing the background compression, choosing the uncompressed ordered counterterm and controlling unbounded background-dependent dressing remain genuine noncommuting problems; no full quantum gravity physical rigging or observational inflationary spectrum is asserted. The finite-background constructions may supply input to those next steps.

Lean boundary: HybridInflatonNoncommutingUVClosure.lean checks the exact source coupling factor, high frequency square, negative-vacuum shift and exact fourth-order counterterm remainder, and normalized congruence factor. Noncommuting controlled squeeze, infinite Fock graph domains, Carleman block argument and cutoff convergence are analytic proofs.
