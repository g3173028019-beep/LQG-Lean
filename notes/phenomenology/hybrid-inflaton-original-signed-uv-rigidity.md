[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original full signed hybrid inflaton: no finite dressed-frequency graph segment, and necessary ultraviolet loss on smooth all-mode data

**Model and result.** Use the actual uncompressed longitudinal massive hybrid operator at the perturbative order of Fernández-Méndez, Mena Marugán & Olmedo, [arXiv:1307.5222v2](https://arxiv.org/abs/1307.5222v2), Eqs. (43)–(52), with the **project's fixed operator-valued UV subtraction and its specified linear high-frequency dressing**. The subtraction is not an assertion about the unmodified paper. Use the full noncompact massive homogeneous scalar and positive volume lattice; do not replace any background coefficient by a scalar. Write S_n for the minimal closed normalized signed graph and S_o for the corresponding original undensitized signed graph, related on the actual graph core by f=M^(−1/2)F, S_o f=M^(1/2)S_n F. M^(−1/2) is bounded; M^(1/2) is not.

For each finite L above the fixed dressing threshold W define

    V_L = U_(>L) [H_background ⊗ F_(≤L) ⊗ Ω_(>L)].

Here U_(>L)=exp(i a⊗K_(>L)) is the genuine controlled squeeze of the actual high modes, with squeeze parameter a/ω² on each. The lower factor is completely arbitrary: infinitely many occupations, arbitrary low-mode correlations, unrestricted background. A state may be in V_L while containing infinitely many original bare pairs.

1. If F,F′ belong to the union of these V_L and S_n*F=F′, then F=F′=0. Likewise, if S_o*(M^(−1/2)F)=M^(−1/2)F′ then F=F′=0. This includes all choices of signed self-adjoint extension and their zero eigenstates, and also the ±i deficiency equations. **Any nonzero exact Hilbert eigenstate or deficiency vector must have dressed excitations at arbitrarily high frequencies**, in the precise normalized/prepared classes just defined. This is not the assertion that there are no such eigenstates or deficiencies altogether.
2. There is a quantitative all-mode result for the true smooth physical source graph: if a nonzero normalized input F=Uψ is compact-spectral in the true background a and smooth to every free-frequency order as specified below, a tagged high-frequency two-particle defect of its output has leading order ω^(-k) for some k∈{2,3,5}. Consequently U* S_n F does not belong to D(H_free^(7/2)). The same output regularity loss holds for U* S_o(M^(−1/2)F); the actual left M^(1/2) is kept. No UV-polynomial order is inferred merely from the dense graph being noninvariant. Both results apply on the actual residual-translation-zero sector: one may project any test onto that sector, since the closed source and the established test graph commute with translations. Individual real sine/cos components are used in the proof; the final energy moment summed over each physical shell is translation invariant.

The proof uses (i) the actual vector-valued compact spectral graph and source approximation of `hybrid-inflaton-conditional-physical-graph-domain.md`; (ii) the real source coefficients and core row formula in `hybrid-inflaton-original-bare-row-uv-resummation.md`; and (iii) the essential self-adjointness and injectivity of the genuine coefficient C proved separately in `hybrid-inflaton-background-coefficient-selfadjoint.md`. Bare row kets are *not* assumed to belong to the full UV-renormalized operator domain.

## 1. A single tagged physical oscillator and the noncommuting odd Taylor coefficients

Use original real oscillator m at frequency ω, u=1/ω, with annihilator b_m. On this mode the exact normalized terms are

    A N + P X⁺ + gu² X⁻ + a²u³,                     (ω>W)
    A=u^−1+(2a−d)u−C u³/2,       P=a u−C u³/4,
    g=iπG_N G_op,                 X±=b_m†² ± b_m².

The negative sign in X⁻ is on the annihilation part. The other source modes and the genuine background operator remain present. Set T=tanh(a u²). For a state with tagged mode in its precise conditionally squeezed vacuum (arbitrary rest), let r denote a fixed finite bare Fock row unoccupied in that mode. The exact tagged row relations are

    F_(r+2m)=−T F_r/√2,       F_(r+4m)=√6 T² F_r/4.

Against the output 2m row, the square-root coefficients of the tagged annihilation/creation terms are √12 and √2, respectively. Multiplying by √2, the tagged output is −(2A+a²u³)T F_r +3(P−gu²)T² F_r+2(P+gu²)F_r. On the 0m row of the input T F the tagged output is (a²u³−(P−gu²)T)T F_r. **Adding** cancels the subtraction and leaves exactly

    2 [ P(1+T²) − A T + gu²(1−T²) ] F_r .           (1)

All other source terms cancel in this sum of corresponding graph rows: the 2m input there is exactly −T F/√2 and those terms do not act on the tagged occupation. One must not incorrectly commute T with the background operators. For smooth graph inputs with a tagged squeezed vacuum, the exact full identity is

    √2 (S_n F)_(r+2m) + (S_n(T F))_r = (1).

Indeed it holds first for each actual finite operator cutoff containing m and then by the established strong moving graph convergence for F and TF. No standalone divergent bare counterterm is used.

At orders u through u⁵ all the odd terms of the bracket in (1) are

    order 1:  0,
    order 3:  L₃=−2a²+d a−C/4,
    order 5:  L₅=(4/3)a³+(1/2)C a.                   (2)

Use T=a u²−a³u⁶/3+O(u¹⁰), keeping the order-six term because A has free coefficient u^−1. In particular the last word is **Ca**, not aC. The mixed term gu²(1−T²) is even; it is not discarded from the full source. The exact ordered free-algebra Taylor coefficients of (1)/2 are kernel-checked in `LQG.Phenomenology.HybridInflatonOriginalUVRigidity`.

## 2. True weak bare rows for arbitrary signed-adjoint candidates with exact dressed frequency cutoff

Let F=U_(>L)(Ξ⊗Ω_(>L)) for an arbitrary Hilbert Ξ. Fix a finite row r and enlarge L if necessary to contain it (the V_L increase). Its homogeneous coefficient F_r is A_L(a) times a contraction of Ξ, where A_L(ξ)=∏_(ω>L)cosh(ξ/ω²)^(−1/2). This product is defined, bounded and has bounded ξ^k A_L(ξ) for every k: even one fixed factor above L bounds it exponentially in |ξ|. Thus F_r∈D(a^k) for every k without imposing any smoothness on Ξ. The same is true for F′ in the proposed graph segment. Nothing here gives arbitrary C or d graph regularity of F_r; those coefficients must still be tested weakly.

Here is the relevant signed adjoint lemma. Take η=χ(a)η₀, χ smooth compact, η₀ finite volume × scalar Schwartz. For K≥L let h_K=U_(>K)(η⊗r). This is in the *same actual minimal normalized graph*: in the original U coordinates its input has the finite inverse squeeze U_(W<ω≤K)* on a smooth compact a-spectral interval. It is a vector-valued smooth section with all number/free-energy moments in the finitely many involved modes, precisely the previously established domain. Then h_K→η⊗r in H. The renormalized source applications S_n h_K themselves need not converge in H; only their projections against the candidate class are used.

Let P_L project onto the bare high (>L) vacuum. For the source test action, undo U_(>K) first. In full norm,

    U_(>K)* S_n h_K = D_K(η⊗r) + o(1),

where D_K is the actual normalized expression for all modes up to K with the fixed subtraction and the real homogeneous term. The displayed leading vector can have divergent norm with K. To justify the o(1), the possibly divergent leading low pair sum a∑X⁺/ω and matching a² k_K commute **exactly** with U_(>K), as do the free low energies. After these, the low number terms act only on the fixed occupied modes; low pair vectors from the G_op/ω² and C/ω³ terms have convergent squared coefficient sums and total occupation increased by at most two. On such compact smooth tests the difference made by conjugating any fixed true left background coefficient with U_(>K) tends strongly to zero: the high quadratic generator has vacuum/fixed-number graph moments O(||ω^(-2)_(>K)||₂)=O(K^(-1/2)) and the polynomial weighted homogeneous graph propagation applies. This remains uniform on the convergent low-pair vectors, or follows by splitting off finitely many modes plus a uniform ℓ² tail. After undoing the high squeeze the >K leading corrected vacuum scalar is O(ω^−5) and pair term O(ω^−3); true G_op/ω² has pair norm O(K^−1/2), the remaining terms go to zero by stronger summability. The bounds in every needed compact spectral derivative precede applying the unbounded left background coefficients, as in the actual dressed graph construction. One may first make a finite higher UV cutoff and then remove it by that same construction. Thus divergent low terms are treated exactly, not by multiplying an unbounded error estimate by an uncontrolled K norm.

Next apply P_L U_(L<ω≤K)*. For L<ω≤K each unoccupied tested mode contributes its vacuum factor and tagged two-quanta/vacuum overlap ratio −tanh(a/ω²)/√2. Consequently the projected D_K test has a norm limit in the actual low Hilbert space: its vacuum coefficient is A_(L,K)(a)=∏_(L<ω≤K)cosh(a/ω²)^(-1/2), strongly tending to A_L(a); its low terms are the finite genuine ≤L row on η. In addition the three high sums acting on η, with their **adjoint order**, are

    B₀(a)η + B_C(a) Cη − iπG_N B_G(a) G_op η ,
    B₀(ξ)=Σ_(ω>L) [ξ²/ω³−(ξ/ω)tanh(ξ/ω²)],
    B_C(ξ)=Σ_(ω>L) tanh(ξ/ω²)/(4ω³),
    B_G(ξ)=Σ_(ω>L) tanh(ξ/ω²)/ω².

They converge on the tests: summands bounded in norm by constants times ω^−7 ||a⁴η||, ω^−5 ||a Cη||, ω^−4 ||a G_opη||, respectively. The true three-dimensional sums converge. Low bare target occupation neighbors are unchanged by the new high vacuum factors. This proves a **strong limit of the restricted test functionals**, since each projected vector converges in norm and the candidate low vector Ξ is arbitrary. It does not assume that a weak bare Fock row is an actual domain test.

Thus S_n*F=F′ gives the genuine row in distributions: the right side is F′_r and the left is the full ≤L row plus the original ordered tail B₀(a)+C B_C(a)+iπG_N G_op B_G(a) acting on the bare row. For S_o* M^(-1/2)F=M^(-1/2)F′, use actual graph tests M^(-1/2)h_K instead: ⟨M^(-1/2)F,S_o M^(-1/2)h_K⟩=⟨F,S_n h_K⟩ exactly, and the right-hand weak row is M^−1 F′_r. This keeps the unbounded densitization on its actual side. The asserted weak row has been obtained only for the declared candidate class, not for arbitrary distributions across all high frequencies.

## 3. Odd terms of the adjoint equations force the entire candidate to vanish

For a bare row r and any tagged ω>L, use the preceding lemma at a larger cutoff containing this tag. For all the other unoccupied modes above L, their exact vacuum and two-particle ratios return the same convergent tails B_j. Write ℒ for the ≤L row plus all three tails, acting on a whole family of low rows. It is independent of the tagged choice. In the 2m equation the contribution from every mode except m equals minus 1/√2 times [ℒ(TF)]_r, after removing the m vacuum-effective summand ℓ_m=a²u³−(P−gu²)T from ℒ. This correction is exactly the additional ℓ_m T F_r in (1). Consequently the exact weak relation is

    − [ℒ(TF)]_r + 2[P(1+T²)−A T+gu²(1−T²)]F_r
        = −D T F′_r ,

where D=I for normalized and D=M^−1 for the original equation. This does not require TF to be in the unknown signed domain: ℒ is evaluated by the preceding weak row identity against polynomial-graph tests, with the true K-independent coefficients. Alternatively this equality follows by explicit summation of the finitely enlarged cutoff rows and subsequent vacuum resummation for modes other than m.

The first term and the right side are even to the required order: test them against a fixed η of §2. Each needed ℒ*η component is a true Hilbert vector (all finite low operators, plus the polynomial-growth B_j(a) placing C or G_op on η). The neighboring F_r, F′_r have every a-moment by the vacuum projection. Thus T(a u²) on each such ket equals a u²−a³u⁶/3 with a controlled Hilbert remainder. No claim of norm analyticity in u on the whole unbounded spectrum is necessary; the real Taylor remainder is bounded by a constant times |a u²|^5 in the spectral theorem. Left unbounded coefficients in (1) are moved to the test before using that estimate. Testing the equation along the actual infinite frequency sequence u↓0 therefore forces its odd coefficients through degree five to vanish: successive division by powers of u identifies each Taylor coefficient even though the physical samples have positive u only. In particular, over every low row,

    (−2a²+d a−C/4) F_r=0,
    ((4/3)a³+(1/2)C a)F_r=0                           (weak).

These equations extend from η=χ(a)η₀ to arbitrary finite volume × compactly supported smooth scalar-momentum η₀. Indeed χ(a/T)η₀→η₀ in every required homogeneous polynomial graph if χ=1 near zero: use the established strongly continuous graph action of exp(it a) of polynomial growth, Fourier transform χ, and dominated convergence at t/T→0. The finitely many products of a,C,d on the left tests have precisely those polynomial graph bounds.

Put y=a F_r. It belongs to D(a²), and the second weak equation gives C_min* y=−(8/3)a² y on the genuine homogeneous core. The independent companion shows that this actual C is essentially self-adjoint and positive. Pairing with y gives

    0 = (4/3)||a² F_r||² + (1/2)⟨aF_r,C aF_r⟩.

Thus a²F_r=0 and hence aF_r=0 by the spectral theorem. The first weak equation now implies C_min*F_r=0. The actual massive infinite-line transport lemma of the companion gives ker C=0, so F_r=0. This holds for every finite bare Fock row r (enlarging L does not alter the candidate assumption). Completeness of the Fock basis gives F=0; the adjoint graph equation then also gives F′=0. In particular this reasoning excludes bound zero modes and deficiencies in the restricted tail class *for every actual extension*, not just the graph core.

## 4. Quantitative ultraviolet loss even for smooth nonzero inputs of infinite mode support

Use the previously established true compact-spectral section class strengthened only on its high input: ψ is a finite linear sum of background spectral sections of a, applied to finite-volume scalar-Schwartz seeds, with smooth compact ξ-support and Fock functions taking values smoothly in every D((1+N)^l(1+H_free)^p), for all nonnegative l,p. Here H_free=Σω N_m is the ordinary free energy in the original Fock representation *before* the actual dressing U. This class is dense, permits infinitely many genuinely excited frequencies and correlations, and lies in the signed source test graph after U. F=Uψ and Y=S_n F have all fixed homogeneous polynomial graph moments; one obtains them by the same compact spectral derivative estimates before applying any finite product of actual homogeneous coefficients.

For each high tagged m, project just that undressed mode to its vacuum: ψ_m=P_(vac,m)ψ. In all seminorms needed by the compact signed source graph, ψ−ψ_m=O_B(ω_m^−B) for any prescribed B. In fact 1−P_(vac,m) commutes with N,H_free and on its range H_free≥ω_m. The bound is uniform in m, also after finite ξ derivatives. In particular Uψ_m approximates F, and its full signed source action approximates Y to arbitrary inverse powers of ω_m, including all needed fixed homogeneous output weights. The same holds after multiplication by T(a u²), uniformly smooth on each fixed compact spectral interval. The exact tagged identity of §1 therefore holds for F with an O_B(ω^−B) error, with *arbitrary* B; no assumption about a last excited frequency is needed.

Define the measurable-in-coordinates deviation from a pure conditional tagged vacuum in any Hilbert vector Z by

    R_(r,m)(Z)=√2 Z_(r+2m)+T(a u²) Z_r .

For Z=Y the genuine identity gives its Hilbert vector expansion, for every sufficiently high real mode with r_m=0:

    R_(r,m)(Y)=u² J₂(r)+2u³ L₃ F_r+2u⁵ L₅ F_r+O_r(u⁶),
    J₂(r)=−(S_n(aF))_r + a Y_r + 2iπG_N G_op F_r.

Here T F = u² a F + O(u⁶) in the *true source graph topology*, by compact smooth spectral multipliers; the term T Y_r has the same Hilbert expansion on the output moment domain. The O(u⁶) estimate does not depend on the direction of the lattice mode. The true mixed-source even coefficient is displayed; the first and third inverse powers are not guessed by a commuting calculation. For an output Z=D Y with D=M^(1/2), or D=M, multiply the identity before forming the tagged readout. The second-order coefficient becomes −D(S_n(aF))_r +aD Y_r+2iπG_N D G_op F_r; the odd coefficients become 2D L₃ F_r and 2D L₅ F_r exactly. This uses weighted graph estimates for the left D remainder, not a commutation of D with a. These two choices include the actual original output S_o(M^(-1/2)F)=M^(1/2)Y and its representation in prepared-input coordinates.

For **every** fixed nonzero F_r, the two odd coefficients cannot both vanish: the same positive pairing of L₅ forces aF_r=0, then L₃F_r=−C F_r/4 cannot vanish. This statement now holds strongly since the smooth input has all required homogeneous graph powers. M^(1/2),M are injective. It follows that for any of Z=Y,M^(1/2)Y,MY the very first nonzero coefficient for this row is of order k=2,3 or 5. There are c_r,w_r>0 such that ||R_(r,m)(Z)||≥c_r ω_m^(-k) for **each** actual ω_m>w_r, not merely along a sparse sequence. No nonzero signed action can eliminate all high tagged pair output orders on these smooth inputs.

To convert the row result to genuine Hilbert regularity, put Z̃=U*Z and decompose it with the undressed vacuum and excited projections of the tagged mode. U P_(vac,m)Z̃ satisfies the exact tagged vacuum ratio (the other modes are arbitrary); its contribution to R is zero. The two bare row projections are contractions and ||T||≤1, so

    (1+√2) ||(1−P_(vac,m))Z̃|| ≥ ||R_(r,m)(Z)||.

Since N_m≥1−P_(vac,m), 3-dimensional lattice counting now implies divergence of the extended positive expectation of dΓ(ω^p)=Σω_m^p N_m for every p≥2k−3. Indeed Σ_{ω large}ω^(p−2k) diverges for p−2k≥−3, logarithmically at the endpoint. In particular p=7 always suffices. The occupation-basis inequality H_free^7≥Σω_m^7 N_m excludes Z̃ from D(H_free^(7/2)). For a nonzero second-order coefficient the stronger p=1 conclusion follows; it is **not** assumed to hold on all possible inputs. This diagnostic concerns genuine all-mode energy regularity of the source output, not a claim that the actual interacting evolution produces infinite physical stress in finite clock time.

There is a stronger eigenstate exclusion on the smooth class than a mere inference about moments of the unnormalized state. For S_o f=z f one has Y=z M^−1 F, whose tagged 2m and vacuum rows satisfy the same relation up to a background M^−1 commutator, contributing only *even* powers to the above expansion (the smooth prepared F differs from exact tagged vacuum to arbitrary order). The two odd coefficients are therefore still forced to vanish. The same holds immediately for S_n F=zF. Thus no nonzero such smooth prepared state solves the exact signed eigen-equation, including zero. The finite-tail adjoint result of §3 has no smoothness or compact-spectrum assumption on its low factor; this separate all-mode result removes the finite-tail assumption at the price of explicit smoothness hypotheses.

## Boundary

The result is an actual restriction on the microscopic signed physical-domain problem, for the specified original ordering and project UV prescription. It is not essential self-adjointness of the complete signed source, nonexistence of *all* physical zero vectors, a computation of the fixed-probe ordinary continuous zero-shell density, or a universal numerical lower bound on the norm of a physical state in a given high frequency. A state outside these dressed classes can have arbitrarily small but nonzero tails. Lack of an eigenvector *entirely in* a subspace does not imply zero projection or zero spectral measure of every probe in that subspace. No claim about higher-order nonquadratic perturbations or a paper correction is made.
