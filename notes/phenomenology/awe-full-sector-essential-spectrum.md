[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original full AWE Bianchi I/II: universal essential spectrum and exact remaining deficiency classification

This packet follows awe-full-sector-extension-limit.md, which gives existence (not uniqueness) of self-adjoint extensions of the actual original full rational anisotropy sectors and extension-independent high-volume test graph limits. Primary source operators: arXiv:0903.3397v1 (https://arxiv.org/pdf/0903.3397), arXiv:0910.1278v1 (https://arxiv.org/pdf/0910.1278). We now extract an exact essential-spectrum statement for every such extension, without replacing the full polymer operator by a finite truncation. Also characterize the remaining full Bianchi I essential self-adjointness problem precisely as a measurable scalar Jacobi limit-circle question.

## 1. The essential scalar-clock spectrum of every original full-sector extension

Let the full original counting Hilbert space H be the positive rational Bianchi I or Bianchi II sector chosen previously, T its densely defined symmetric original scalar-clock finite-stencil generator (canonically normalized as there), and S any self-adjoint extension agreeing with T on finite support. The previously derived genuine compact-envelope maps P_N from C_c∞(R³) satisfy

    ||P_N f||→||f||,
    ||S P_N f−P_N Θ_W f||→0,

where Θ_W is the flat Bianchi I regular differential generator or the curved Bianchi II exponential wall generator. The second statement uses only the shared finite-support graph and is uniform over S. The support volume of P_N f tends to infinity for every fixed compact q-support. We now convert this into a singular Weyl sequence rather than just a matrix-element limit.

For the flat generator Θ_W,I, the Fourier polynomial is a positive constant times
3 k_q²+2 k_q k_x+2 k_q k_y+k_x k_y. Its range is all R: set k_q=0, k_x=1 and vary k_y. Every open neighborhood of any such value has a positive-measure set of Fourier arguments by continuity, so belongs to the essential range. The self-adjoint regular flat multiplier has spectrum R.

For the curved generator, the exact gauge and coordinates from the preceding wall packet diagonalize it as
4πG(k_x k_y−p²), p>0 with KL spectral transform of the wall. It also has full real range, since p may be fixed positive (take p=1) and k_x=1, k_y variable. Every interval is attained on positive-measure spectral sets; the KL/Fourier representation confirms the spectrum is R.

Both regular operators have C_c∞(R³) graph cores. Thus for any chosen λ∈R select unit-norm f_j∈C_c∞(R³) with ||(Θ_W−λ)f_j||≤1/j: first choose a normalized vector in the spectral projector of a shrinking interval about λ, then approximate in graph norm by compact smooth data and normalize. For each fixed j choose N_j large enough for all the following simultaneously:

    ||P_Nj f_j||→1,
    ||S P_Nj f_j−P_Nj Θ_W f_j||≤1/j,
    ||P_Nj (Θ_W−λ)f_j||≤2/j,

and the support volume of P_Nj f_j exceeds j. Existence follows from graph consistency, convergence of sample norms for the compact smooth residual, and arbitrarily large N. The thresholds can be chosen independent of S. Set ψ_j=P_Nj f_j/||P_Nj f_j||, genuine normalized finite-support data in the original sector. Then

    ||(S−λ)ψ_j||→0,
    ψ_j ⇀ 0.

Weak convergence follows because the volume support escapes every fixed bounded-volume region and the tail norm of any fixed vector in the actual ℓ² Hilbert space tends to zero. Thus ψ_j is a singular Weyl sequence for λ. The self-adjoint Weyl criterion gives λ∈σ_ess(S). Since λ was arbitrary,

    σ_ess(S)=σ(S)=R

for every full-sector self-adjoint extension of both actual original operators. No extension can have compact resolvent or a gap in the real scalar-clock generator's essential spectrum.

For positive scalar-frequency physical states select S on Ran 1_(0,∞)(S) and H_clock=sqrt(S) there. For any ω>0 choose λ=ω² above. If P=1_(0,∞)(S), the spectral theorem gives

    ||(1−P)ψ_j||≤ ||(S−λ)ψ_j||/λ→0.

After projection/normalization the Weyl sequence remains weakly null and the positive spectral residual tends to zero. For E>0, |sqrt(E)−ω|≤|E−ω²|/ω; hence the same normalized projected sequence lies in D(H_clock) with (H_clock−ω) residual tending to zero. Therefore every ω>0 is in its essential spectrum. The essential spectrum is closed, so

    σ_ess(H_clock)=[0,∞).

This is an extension-independent exact absence of a positive scalar-clock spectral gap for either actual anisotropic model. It does not classify the spectral measure into absolutely continuous/singular/point parts; dense point spectrum could still give essential spectrum R. It also does not mean that matter density, which involves inverse volume and ordering, is unbounded: the separately established normalized signed-density bounds are entirely compatible with the full energy spectrum.

## 2. Exact character decomposition of the original full Bianchi I operator

Restrict now to Bianchi I on v_n=2+4n and rational angular orbit W², W=Q_{>0} as a discrete group. Its counting Hilbert space is ℓ²(N0)⊗ℓ²(W²). Under the unitary Fourier transform in the two anisotropy variables, it becomes L²(K²,μ;ℓ²(N0)) with K=∏_p S¹, product normalized Haar. Finite-support angular states transform to finite trigonometric polynomials. For each χ in the dual, the actual source six two-volume-step translations become the scalar polynomial

    A_n(χ)=a_n+b_n+c_n+d_n+a_n d_n+b_n c_n,
    a_n=χσ((v_n+4)/(v_n+2)), b_n=χσ((v_n+2)/v_n),
    c_n=χδ((v_n+4)/(v_n+2)), d_n=χδ((v_n+2)/v_n).

Each A_n is a finite trigonometric polynomial of prime phases, nonzero as a function (its trivial value is 6), hence its zero set Haar-null. Taking the countable union of these zero sets shows every off-diagonal coefficient is nonzero on a common conull set. The normalized volume prefactor on the corresponding link is the actual positive (v_n+2)sqrt(v_n(v_n+4)) times the fixed nonzero overall scalar. The diagonal coefficient is a real combination of the actual zero-step six-translation multipliers, since inverse shifts occur in pairs there. The reverse link is the complex conjugate of the forward one as required by the original symmetric ordering.

Thus the source core is the direct integral of half-line scalar complex Jacobi matrices J_χ on finitely supported volume sequences. A measurable diagonal phase transformation, fixed to one at n=0 and then chosen recursively using the nonzero complex coefficients, makes the hopping positive real. The fibre diagonal remains real. This is an exact algebraic reduction in the actual polymer Hilbert space, not Fourier transforming a hypothetical regular angular lattice.

## 3. The closure is the direct integral of the actual minimal Jacobi closures

For each χ close its finitely supported scalar Jacobi graph in ℓ²; call the minimal closed operator J_χ,min. The measurable field of these graphs is generated by the graph vectors (e_n,J_χ e_n), n≥0. Their pointwise entries depend continuously on finitely many prime phases for each n. Consider the closed direct-integral graph of the J_χ,min. The original full-sector finite-support angular/volume core corresponds to finite linear combinations p(χ)(e_n,J_χ e_n), where p is a trigonometric polynomial. We show it is graph dense in the whole direct integral.

Indeed, let (u(χ),v(χ)) be a direct-integral graph vector orthogonal to all such tests. For each fixed n, the scalar function
<u(χ),e_n>+<v(χ),J_χ e_n> lies in L²(μ), since the coefficients of J_χ e_n are uniformly bounded in χ for that fixed n. Orthogonality against every angular trigonometric polynomial implies this scalar function vanishes almost everywhere. Countably all n vanish simultaneously. The graph core generated by those fibre vectors is dense in each closed minimal graph by its definition, so the orthogonal graph vector vanishes fibrewise. This proves density in the direct-integral graph, hence the source minimal closure is exactly

    T_min = ∫^⊕ J_χ,min dμ.

The adjoint is the direct integral of the maximal adjoint Jacobi operators. One can verify this either by the usual direct-integral adjoint property, or by testing against all finite n trigonometric-polynomial graph vectors as above: the finite-stencil distributional recurrence holds almost everywhere and its result must be square-integrable. In particular the full deficiency spaces are the direct integrals of the fibre deficiency spaces.

## 4. Exact remaining self-adjointness criterion and symmetric extensions

For a half-line scalar Jacobi operator with every forward coefficient nonzero, the homogeneous defect recurrence at nonreal energy determines all its components from the first component and the fixed lower-end condition (there is no negative index). Consequently each deficiency space dimension is at most one. In the real phase gauge conjugation maps +i and −i deficiency spaces bijectively, so both dimensions are either zero (limit-point case) or both one (limit-circle case). The sets are measurable: start the unique formal nonreal-energy solution at e.g. value 1 at n=0, solve its measurable scalar recurrence using the nonzero off-diagonal coefficients, and test finiteness of the sum of squared components.

Let L⊂K² be the measurable set of limit-circle characters. Then the actual original full rational-sector operator is essentially self-adjoint **if and only if μ(L)=0**. If μ(L)>0, the full deficiency dimensions are infinite (the prime torus product Haar is nonatomic, and restricting positive measure subsets gives infinite-dimensional L²). This characterizes exactly the missing criterion. We have not determined μ(L), so no proof or disproof of full ESA is asserted.

Among extensions that commute with all actual anisotropy translation unitaries (the natural homogeneous angular shift symmetries of this constraint), the remaining choice is a measurable unit phase on L. Indeed these translations generate the multiplication von Neumann algebra L∞(K²) in the character representation; they separate the prime phases. A self-adjoint extension of the minimal operator is specified by a unitary from the +i to the −i deficiency space. Commutation with this multiplication algebra is exactly fibre decomposability. Since the two defect lines each have dimension one on L, choose measurable normalized defect vectors via the recurrence and assign one measurable phase per character, with no choice off L. Conversely any such measurable phase defines a translation-invariant self-adjoint extension by the direct-integral version of the von Neumann construction. This claims the parameterization only among symmetry-respecting extensions, not that every extension must satisfy that physical preference.

Thus the real quantum spectral gap is not absence of available full scalar-clock energy values (the essential range is universally R), but the remaining fibre limit-point/limit-circle measure and physical extension selection. Those can affect detailed scattering and physical spectral measure even though the prepared high-volume limits and this essential-spectrum statement are independent of the choice.

## Lean boundary

AWEFullSectorEssentialSpectrum.lean checks the finite exact symbol range and uniqueness algebra of a scalar nonzero-coefficient Jacobi row. Weyl sequences, measurable direct-integral graph closure, defect classification and extension parameterization are analytic proofs, not asserted full Lean verification or a solution of the remaining measure-zero criterion.
