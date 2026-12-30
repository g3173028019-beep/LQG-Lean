[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# How much the actual propagated sign disagrees with the instantaneous frozen signs

The instantaneous positive operator L(t)=√[Θ+q exp(2at)N²] on the original physical volume space has a genuine spectrum, but it is not the [true one-sign scalar generator](lqc-exact-single-sign-scalar-clock-generator.md) H(t). Their difference has a concrete all-channel measure. Give the negative-sign incident field its true unit-current normalization: if z∈K, use h=a^{−1/2}D^{−1/2}z and q₀=E(t)h, p₀=−iH(t)q₀. The two frozen Cauchy-sign coordinates at this same scalar slice are (L^{1/2}q₀ ± i L^{−1/2}p₀)/2; in particular the *wrong* sign is

    B_τ z = −½ L^{−1/2}(H−L)q₀,          τ=exp(at).

This definition includes the true finite-clock position and derivative and the actual instantaneous lattice square root. It is not obtained by fitting isolated Bessel modes or treating their flux as number probability. At every finite clock B_τ is Hilbert–Schmidt. Its large-τ asymptotic even holds in that operator ideal:

    || τ B_τ exp(iDτ) − (i/4) D⁻¹ ||_HS → 0,
    Σ_{j≥1} ||B_τ e_j||² = π²/(96 d² τ²) + o(τ⁻²),       D=dN.

The sum is independent of the choice of orthonormal incident basis. It is the total squared instantaneous opposite-sign response of a unit-flux preparation in each orthogonal channel, not a measured number of universes or the probability of finding the full matched constraint state in a Fock vacuum.

## Cancellation in the true sign/frozen-square-root difference

In K the two generators each have order one in volume; H−L is nevertheless bounded K→K at fixed t, with a uniform O(1) bound toward the future. Here are details needed before taking an all-volume trace. Write F(τ)=√τ E(t) and L̃=L/(aτ). In the exact odd sine representation, the optical coordinate y∝∫db/v(τ,b) from the [complete frozen eigenbasis](lqc-exact-instantaneous-spectrum.md) diagonalizes L̃ as a positive multiple of |−i∂_y| on the periodized odd space. This identity is first checked on finite linear combinations of its actual eigenfunctions, a core; the smooth optical pullback preserves the Sobolev norms. For a positive angular Fourier ray in that optical coordinate, the expression before taking the odd part is just −iv∂_b. The negative angular alias must be kept when passing back to the physical sine space.

The true model for F on a negative temporal input is the odd part of A(τ,b) f(Q_−(τ,b)) and F−F_model maps K→K₁, with its τ derivative bounded K→K. At large τ the two remainder norms are O(τ⁻¹) by the genuine zero-terminal Duhamel bound on the undifferentiated input and its time derivative. In optical y coordinates the forbidden negative Fourier block of A f(Q_−) is infinitely smoothing: its phase is jQ_−(b(y))+my with derivative bounded below by c(j+m). The reflected chiral term has the same estimate with signs reversed. At late clocks the norm of this alias with one spatial derivative is actually O(τ⁻²), since both angle changes are rigid translations plus O_Cᵏ(τ⁻²) and A=1+O_Cᵏ(τ⁻²). Differentiate in the O(τ⁻²) angle/amplitude deformation from the rigid translation and integrate by parts sufficiently many times, as in the sign-invertibility proof. The constant Fourier mode is harmless for the derivative and for the odd projection.

On the surviving chiral part i∂_τ and −iv∂b cancel their differentiations of f exactly by Q_τ=−vQ_b. Only the transport derivative i(A_τ+vA_b)=−i(v_τ/2v)A remains, O(τ⁻³) late. Therefore ||iF'−L̃ F||_{K→K}≤C/τ at large τ; both the derivative of the Duhamel correction and L̃ times that correction obey the same bound. At finite τ the identical estimates hold with a finite clock-dependent constant. Using uniform late boundedness of the true F and its inverse, and H/a=iτF'F⁻¹−iI/2, gives the needed bound on H−L. The argument is not the erroneous assertion that L−aτD is bounded K→K.

For a fixed finite number vector e_j, L̃²=D²+τ⁻²Θ/a² gives exactly

    (L̃−dj)e_j = τ⁻² (L̃+dj)⁻¹ (Θ/a²)e_j.

Together with the [actual finite-core generator expansion](lqc-exact-single-sign-scalar-clock-generator.md), this shows (H−L)e_j→−ia e_j/2. The uniform bound extends convergence strongly to all K. Likewise A₀(τ)=F(τ)exp(iDτ) tends strongly to I, by the true finite-channel expansion and boundedness. No all-volume operator-norm convergence of A₀ is assumed.

## The trace limit without a mode cutoff

Put Λ=L/(aτ). Positivity and the original true form bound 0≤Θ/a²≤C D² yield D²≤Λ²≤(1+Cτ⁻²)D². By order of negative fractional powers for strictly positive operators,

    (1+Cτ⁻²)⁻¹ᐟ⁴ D⁻¹ᐟ² ≤ Λ⁻¹ᐟ² ≤ D⁻¹ᐟ².

Here D⁻¹ᐟ² has singular values (dj)⁻¹ᐟ², which are in Schatten 4. The positive differences Λ⁻¹ᐟ²−D⁻¹ᐟ² with their sign reversed are dominated by O(τ⁻²)D⁻¹ᐟ², so their Schatten-4 norm is O(τ⁻²). The same non-late inequalities have finite τ-dependent factors. With the actual incident normalization,

    τ B_τ exp(iDτ)=−(2a)⁻¹ Λ⁻¹ᐟ² (H−L) A₀(τ) D⁻¹ᐟ².

Both ends are Schatten 4, hence their product with the bounded middle is Hilbert–Schmidt. In a sandwich between fixed Schatten-4 endpoints a strongly convergent uniformly bounded middle converges in Schatten 2: approximate both endpoints by finite ranks and use Hölder for Schatten norms to bound the tails. The moving left endpoint just proved converges in Schatten 4. This proves the stated norm limit. Finally ||D⁻¹/4||²_HS=Σ 1/(16d²j²)=π²/(96d²), including the true physical first volume and all higher ones. Sign reflection of the original real equations gives the analogous conjugate result for the other individual temporal input. For a fully reflected physical solution, the two components must still be combined before evaluating its actual detector probabilities.

Lean 4.37.1 LQCExponentialFrozenSignTotalMixing.lean verifies the flux splitting, physical squared normalization, summable all-volume rational tail and coefficient arithmetic; the exact optical square root, true angle transport, order bounds and Hilbert–Schmidt convergence are analytic.
