[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original quantum Bianchi II: continuum curvature wall and physical scalar-clock reflection

Primary source: arXiv:0910.1278v1 (https://arxiv.org/pdf/0910.1278), Ashtekar–Wilson-Ewing Bianchi II, Eqs.(3.16),(3.20),(3.26)–(3.30),(3.33). Use the directly specified operator ordering and canonical p_T²/2 normalization, rather than the inconsistent overall Bianchi-I block coefficient in the displayed aggregate equation (3.39). The latter discrepancy has been separately documented for the source versions in awe-sharp-density-band.md. The result is an actual growing-band polymer-to-Wheeler–DeWitt quantum convergence retaining a nonzero curvature wall, followed by exact quantum reflection within that limiting physical model. This is different from a purely effective Kasner calculation.

## 1. Original scalings that retain the curvature wall

Let v run over the positive even lattice and write q=log(v/N), x=log λ2−(1/4)log N, y=log λ3−(1/4)log N. Then λ2λ3=L=N^(1/2)e^(x+y), and the original shape factor L^4/v²=w=e^{4x+4y−2q}. This keeps the actual quantum curvature term finite in the raw scalar-clock generator as N→∞. It is not the previously considered high-volume signed-density edge, which requires a different shape scaling.

Use d(v)=sqrt(v+1)−sqrt(v−1) for v≥2 and β=α sqrt(Δ)/(4πγ sqrt(Δ))^(1/3)>0. In the canonical constraint p_T²/2+Cgrav=0, write Θ=−2Cgrav/ℏ², so ∂_T²Ψ=−ΘΨ. The source fourth term (3.26)/(3.27) gives in the interior the exact original scalar-clock contribution

    Θ_4 Ψ = 4i πG β L^4 d(v)
                [d(v+2) Ψ(v+2)−d(v−2) Ψ(v−2)].

No angular shift occurs in this term. From (3.30), the fifth term is exactly

    Θ_5 Ψ = −16πG β²(1+γ²) L^8 d(v)^8 Ψ.

Rescale Ψ=√(2/v) Φ(q,x,y), whose norm matches the logarithmic volume Riemann measure for step size 2. The flat Bianchi I part, using the direct source ordering and canonical normalization, yields the previous exact Taylor limit −4πG Q with

    Q=3∂q²+2∂q∂x+2∂q∂y+∂x∂y.

Indeed each orientation sublattice has the same step-four second-order stencil; changing the norm rescaling constant does not change the operator Taylor calculation.

The rescaled fourth term is

    4iπG β L^4 sqrt(v)d(v)
       [d(v+2)/sqrt(v+2) Φ(q+log(1+2/v))
        −d(v−2)/sqrt(v−2) Φ(q+log(1−2/v))].

For fixed smooth compact Φ, uniformly on its one-step compact enlargement,
sqrt(v)d(v)=1+O(v^-2), d(v±2)/sqrt(v±2)=(v±2)^-1(1+O(v^-2)). The difference in brackets equals 4v^-2(∂q−1)Φ+O(v^-3) by the two exact log shifts. Thus its limit is 16iπGβ w(∂q−1)Φ; the error after multiplication by L^4=O(N²) tends to zero on every compact (q,x,y) support. The fifth term similarly converges to −16πGβ²(1+γ²)w²Φ because L^8 d(v)^8→w². Altogether the limit differential expression is

    Θ_II=−4πG[Q−4iβ w(∂q−1)+4β²(1+γ²)w²].

The first derivative's lower-order term is essential to its symmetry in the actual logarithmic Riemann measure: ∂q w=−2w, so w(∂q−1)=w∂q+(∂q w)/2.

## 2. Exact gauge removal and genuine curvature wall

Let A be the symmetric matrix of Q in (q,x,y), with first row (3,1,1), second (1,0,1/2), third (1,1/2,0). For k=(−2,4,4), the exponent of w, Ak=(2,0,0) and k^T A k=−4. Define the unitary connection phase U=e^(−iβ w). Differentiation yields

    U⁻¹ Q U = Q−4iβ w(∂q−1)+4β²w².

Consequently

    Θ_II=U⁻¹ [-4πG(Q+4β²γ² w²)] U.

This is an exact transformation of the limiting expression, not a phenomenological omission of the imaginary term. Let z=−q+2x+2y, retaining x,y as tangential coordinates. The linear coordinate Jacobian has absolute determinant one. Covector dz has A-norm −1 and is A-orthogonal to dx,dy. Thus w=e^{2z}, Q=−∂z²+∂x∂y, and in this coordinate/gauge representation

    Θ'_II=4πG[∂z²−∂x∂y−4β²γ² e^{4z}].

The one-dimensional wall H_z=−∂z²+4β²γ²e^{4z} is nonnegative self-adjoint, limit point at both ends, with C_c∞(R) a core. One justification of essential self-adjointness is the standard whole-line positive-potential Schrödinger cutoff deficiency argument: an L² solution to (H_z±i)f=0 is locally H²; a real compact cutoff of growing width in the integrated equation bounds cutoff derivative energy by its norm and cutoff derivative times ||f||. The imaginary part then forces ||f||²=0 by Cauchy–Schwarz and sending width→∞. Equivalently, a continuous nonnegative one-dimensional potential on the complete line admits the unique usual self-adjoint Schrödinger realization.

Fourier transforming x,y gives the direct integral of real operators 4πG(k_x k_y−H_z). This is a self-adjoint spectral sum: use product representation of the H_z spectral resolution and the two Fourier variables. C_c∞(R³) is a core for Θ'_II, by first truncating both individual spectral variables of H_z and the real tangential multiplier k_x k_y, then approximating by finite sums of tensor products of graph-core vectors for each individual factor. The tangential constant-coefficient multiplier has C_c∞(R²) core by Fourier approximation followed by spatial smooth cutoffs of Schwartz functions. Taking the tensor graph-norm approximations separately controls the sum graph norm. The coordinate and smooth unitary phase preserve compact smooth functions, so the same holds for Θ_II. No positivity of the full anisotropic generator is assumed.

## 3. Original polymer growing volume-band resolvent limit

Take the positive even band I_N defined by |log(v/N)|≤(1/4)log N, with zero continuation through the two artificial boundary rows. Its minimum volume tends to infinity and its log range exhausts R. In the actual rational anisotropy orbit, define Θ_N as the compression of the canonically normalized original source operator into this band. Although the band is finite in volume, angular coordinates are not cut off. The fifth term is diagonal −c_v L^8 with all c_v>0 for each fixed N; its natural multiplication domain is D(L^8) over the finite slices. Fourth-term coefficients are constants depending on the finite slice times L^4 and change only volume. They are relatively bounded with arbitrarily small relative bound with respect to that diagonal operator, using the scalar L^4≤ε L^8+(4ε)^−1. The flat first-three-term block is bounded on the finite band because all its angular shifts are unitary and coefficients finite. Kato–Rellich yields self-adjoint Θ_N on D(L^8), and finite-support states are a core. This fact is independent of the unbounded full-volume source constraint.

For a fixed Φ∈C_c∞(R³) use volume sampling √(2/v) Φ(q, ·,·). For the angular samples use the compensated rational-prime construction of awe-regular-anisotropy-band.md on each band, with the log-coordinate offsets (1/4)log N in each angular variable. The uniform shifted-grid Riemann estimates remain valid with these offsets. Every actual flat angular shift belongs to the finitely generated subgroup selected for I_N; its box-boundary error can be made arbitrarily small compared with the finite row coefficients. For example choose exponent-box width L_N' so M_N√((1+H_N)/L_N')→0, where M_N bounds the flat row weights and H_N every prime exponent shift vector, and choose independent log-rational mesh δ_N→0. On the compact smooth angular supports, multiplication by the actual L-dependent potentials commutes exactly with sampling, and the fourth term shifts only v, hence creates no angular cutoff error. The resulting P_NΦ is actual finite support in the source sector and satisfies

    ||P_NΦ||→||Φ||,    ||Θ_N P_NΦ−P_N Θ_II Φ||→0.

The latter follows from §1 uniform Taylor estimates and the angular intertwining estimate; the support and its finite-stencil enlargement lie strictly inside the volume band for all sufficiently large N. The nonuniform growth of Θ_N operator norms or their unboundedness from the angular wall is harmless on the test-domain consistency estimate.

Use the uniform self-adjoint resolvent bound |Im z0|^-1 for both Θ_N and Θ_II. On f=(Θ_II−z0)h with h∈C_c∞ the consistency identity implies
||(Θ_N−z0)^−1 P_N f−P_N h||→0. The range of this test core is dense since Θ_II is self-adjoint. Approximation of fixed test f,g by range vectors, the same resolvent bound and norm convergence of P_N give

    <P_N g,(Θ_N−z0)^−1 P_N f>→<g,(Θ_II−z0)^−1 f>.

As in awe-wheeler-dewitt-clock-limit.md, Stone–Weierstrass approximation by algebra of nonreal resolvent functions extends this to all continuous spectral functions vanishing at infinity. In particular for any compact positive-energy filter a(E) away from zero, the original filtered scalar-clock evolution a(Θ_N)e^(iT sqrt(Θ_N)) on the positive spectral part converges in all test transition amplitudes to the limiting quantum Bianchi II positive-frequency evolution. Bounded smooth geometric multiplications inserted between such filtered states also converge by exact sampling and approximation by test vectors. This is a physical spectral statement retaining the wall, not only a pointwise difference-equation limit.

## 4. Exact quantum wall scattering at scalar-clock physical energies

For fixed tangential real k_x,k_y, let H_z=-∂z²+4β²γ²e^{4z}. Its generalized scattering states at p²>0 that decay into the z→+∞ wall solve the modified Bessel equation. Put u=βγ e^{2z}, so d/dz=2u d/du; the equation reduces to

    u² ψ_uu+u ψ_u−(u²−p²/4)ψ=0.

The decaying solution is K_(ip/2)(u). At z→−∞ its standard small-u expansion gives

    ψ(z) ~ 1/2 Γ(ip/2)(βγ/2)^(-ip/2) e^(−ipz)
           +1/2 Γ(−ip/2)(βγ/2)^(ip/2) e^(ipz).

Thus with the conventional spatial incoming carrier e^(ipz) directed towards increasing z, the reflected-to-incoming amplitude is

    S(p)=Γ(ip/2)/Γ(−ip/2) · (βγ/2)^(-ip).

It has unit modulus for real p because the gamma factors are conjugate and βγ/2>0. The source's connection phase tends to 1 on the free side z→−∞, so it does not alter this asymptotic reflection ratio. Tangential momenta are unchanged and normal momentum reverses, the quantum wall analogue of the single Bianchi II Kasner reflection. If one uses the opposite temporal/spatial sign convention for incoming waves, the phase is conjugated; the unit reflection and momentum map are invariant.

The scalar-frequency constraint is E=4πG(k_x k_y−p²). The positive-energy physical branch is k_x k_y>p², with scalar frequency sqrt(E), and the reflection preserves it exactly. Wave packets of compact spectral support inside this branch have the exact limiting unit-modulus scattering multiplier. The convergence in §3 is for finite scalar times and arbitrary fixed such filters; it does not exchange the limit N→∞ with infinite scattering times, so the phase should be understood as the exact scattering of the derived continuum wall, not a proof of the full polymer S-matrix or Planck-bounce reflection law. Establishing that additional exchange is a distinct dynamical problem.

## Lean boundary

AWEBianchiIIQuantumWall.lean checks the exact wall-coordinate symbol, asymmetric shift drift, exponent metric identities, residual wall coefficient and Bessel differential algebra. Taylor estimates, gauge phase differentiation, self-adjoint operator cores, growing-band spectral convergence and exact limiting Bessel scattering are analytic statements, not claimed full Lean verification.
