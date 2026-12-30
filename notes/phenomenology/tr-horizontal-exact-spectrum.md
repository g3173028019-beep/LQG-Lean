[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The complete horizontal original density: an ordinary and an associated Legendre channel

Scope: γ>0, the horizontal separated extension β=0 mod π, and precisely the positive-frequency, externally projected, inverse-*original*-volume density in [Assanioussi–Dapor–Liegener–Pawłowski, arXiv:1906.05315v1, printed p.16 §IV.B(ii), Eq.(67); HTML (69)](https://arxiv.org/pdf/1906.05315v1#page=16). Use the signed full Θ between the two inverse volumes as in [the source/domain audit](tr-actual-sandwiched-density.md), not an inserted positive part. Set A=1+γ², D=4ρ/ρc, and X=1−2A D. The answer for this selected extension is exact:
* D has purely absolutely continuous spectrum [0,1/A] of multiplicity two. No negative, zero, or embedded point spectrum. Merely establishing the positive-sign principal symbol would not imply this.
* Postselect the original first volume label |v|=4 onto the actual positive Hilbert space, success probability A⁻². On the normalized postselected state **ρ/ρc is uniform on [0,1/(4A)]**, including its entire measurement law, not just mean 1/(8A).
* The complementary channel is NOT a second copy with the same marked-site law. Its cyclic resolvent in x=1−2A D is 4Q_(1/2)(x)/Q_(−1/2)(x). Both together determine arbitrary physical preparations. Compare the [exactly one simple negative eigenvalue for vertical β](tr-vertical-negative-index.md): the sign and point spectrum really depend on the extension. No assertion that the horizontal choice is mandatory.

## Identifying the whole physical space, not just the angular symbol

Use the original tape disk h(z)=Σ_(n≥1) f_n zⁿ/√n, h(0)=0, with homogeneous analytic Dirichlet norm Σ n|h_n|², and initially real coefficients. On z=e^(iθ), θ=2π−2b, write ξ=(γ²−1)/A. The forbidden inner arc is cosθ<ξ; the allowed outer arc cosθ>ξ. Put
```
 w=(1+z)/(1−z),   s=√(w²+γ²),  L=√A,    y=(s−L)/(s+L).
```
Use positive-real branches within Re w>0. The image of s is Re s>0 minus the real slit 0<s≤γ: square the half-plane, translate by γ², take the principal square root. The two lips are exactly the reflected halves of the forbidden arc; the outer arcs map to the imaginary boundary. The map to y is a conformal disk with one straight slit, z=0 maps to y=0, and y′(0)=1/A. Composition maps the full zero-initial-value disk Dirichlet space isometrically into the original volume tapes, since Dirichlet energy is the planar integral of |h′|² and the slit has zero area.

This image is **precisely** the horizontal positive-gravitational subspace. For the inclusion into that subspace it suffices to take real polynomials H(y), H(0)=0. On both lips H is real; hence ∂θ Im(H(y(z))) vanishes on the forbidden arc. The true negative-gravity raw modes at β=0 have odd integer orders ν=1,3,…, bare trace proportional to ν^(−1/2) cos(νx) on the inner chart and zero on the outer (the matching factor is cos(πν/2)). Their Dirichlet pairing with H is zero, by the angular half-derivative formula ∫(raw cos trace)∂θ Im H. H's derivatives at wall points are locally integrable, without a jump or contact term. The constant is not an original n≥1 ket. Completeness of the signed source spectrum thus places each H in the true P_+ subspace. Density gives the full inclusion, also after complexification.

For the reverse inclusion take a smooth compact positive-spectral superposition away from k=0. The original horizontal eigenfunction, with κ(k)=(2k tanh(πk/2))^(−1/2), has raw trace κ(k) cos(kZ) outside and κ(k) cosh(kx)/cosh(kπ/2) inside. Its analytic completion (up to subtraction of its real disk constant and the common tape conversion factor) is
```
 C_k=κ(k) cos(k u)/cosh(kπ/2),   u=arsinh(w/γ).
```
Indeed u=i x on one inner half, and u=Z+iπ/2 on the neighboring outer half; their reflections give the conjugates. These are the actual normalized modes, not freely imposed boundary conditions. Since s/γ=cosh u and cos(ku) is even entire in u, C_k extends analytically in s across 0<s≤γ, including s=γ where u=0: at that interior endpoint the local even expansion removes the square-root branch. The same holds after smooth compact superposition. Its actual finite Dirichlet norm transfers to the extended disk since the slit has zero area. A smooth compact spectral core is dense and the isometric composition image is closed, giving equality. In particular y(z)ⁿ/√n is a **complete original physical basis** for n≥1.

## Conjugating the literal observable

The exact original five-band quadratic form is E=Re∫ d conj(h)(−i∂θ)h dθ/(2π), d=A(1−cosθ)(cosθ−ξ). Let T=(1−z)√(1−2ξz+z²)/(2z), T²=−d/A on the original circle. T is real on the forbidden arc and purely imaginary on the outer arc, and has zero phase current in both. H(y(z)) is real on the forbidden arc. The product current identity therefore gives
```
 E=A ||T h−(T h)(0)||²_Dir,        T=2s/[L(s²−A)]=(1−y²)/(2Ay).
```
The pole at z=0 is removed in Th by h(0)=0. This identity follows first on real polynomials by integration; the wall derivatives are integrable. Complex inputs follow from polarization of the conjugation-invariant real symmetric forms. On this dense range multiplication by y or the backward shift modulo constants is bounded in the Dirichlet norm by the elementary weighted shift coefficients. Thus the conjugation is an actual bounded-operator identity on all physical states, not a formal first-order symbol.

In the y-disk, the previous form becomes ||(y⁻¹−y)H mod constants||²/(4A). In the normalized basis e_n=yⁿ/√n it follows that X has zero diagonal, and its only links are
```
 X_(n,n+2) = (n+1)/(2√(n(n+2))) = X_(n+2,n),       n≥1 .
```
This includes both low boundary rows because the constant's Dirichlet norm is zero. Let n=2(j+c)+1, j=0,1,… . The odd ladder is c=0, the even ladder c=1/2. Writing a formal solution as √(2(j+c)+1) U_(j+c) gives exactly the usual Legendre degree recurrence at x, with the left boundary absent in each ladder. This proves the full γ dependence is only the density scale for the horizontal extension.

## Both spectral measures

For the odd ladder the recurrence and normalized initial condition are those of the orthonormal Legendre functions √(2j+1)P_j on ([−1,1],dx/2). Polynomial density makes this unitary, and the cyclic vector has uniform law. For any full disk vector H, the Dirichlet inner product of the original input z with H(y(z)) reads H′(0)y′(0)=H′(0)/A (for real inputs). Thus Pz=y(z)/A, so the first volume measurement above uses a genuine projected original label, not an unrelated spectral trial.

For even c=1/2 the decaying solution for x>1 is √(2(j+c)+1) Q_(j+c)(x), using the classical, *unnormalized* Legendre second-kind Q (not Olver's gamma-rescaled bold Q). Its decay follows, for example, from the [large-degree fixed-argument asymptotics](https://dlmf.nist.gov/14.15#iii). The boundary resolvent G_c(x)=⟨e₀,(x−X)⁻¹e₀⟩ from the missing left site and the [degree recurrence](https://dlmf.nist.gov/14.10) is (2c+1)Q_c/(c Q_(c−1)); by analytic continuation this gives the Stieltjes transform on the cut plane. In particular G_(1/2)=4Q_(1/2)/Q_(−1/2). Its interior density in x is
```
 dμ_even/dx = 4/[𝖰_(−1/2)(x)² + π² 𝖯_(−1/2)(x)²/4],   −1<x<1 ,
```
where 𝖯,𝖰 are real Ferrers functions. This follows from the [upper-lip formula](https://dlmf.nist.gov/14.23#E2) with the indicated Q normalization, and P_c Q_(c−1)−P_(c−1) Q_c=1/c by the Legendre Wronskian and derivative recurrence. The denominator does not vanish in the interior by the nonzero Wronskian. The even cyclic law, together with the odd one and their Jacobi polynomials, gives all finite marked preparations by the spectral theorem.

For an independent exclusion of embedded atoms: both ladders have links a_j=1/2+O((1+j)⁻²). For |x|<1 the constant transfer matrix is diagonalizable with unit-modulus conjugate eigenvalues. Removing its free powers from successive transfer steps leaves factors I+E_j with Σ‖E_j‖<∞ and uniformly bounded tail inverse product. No nonzero solution is square-summable. At the two endpoints boundedness and absence of atoms follow directly: the norms of (y⁻¹±y)H mod constants have sum of squares 4‖H‖². A saturated endpoint would force H=Cy/(1±y²), not in H² unless identically zero. These bounds give no spectrum outside. On compact interior intervals the Weyl functions have smooth finite upper-lip limits and positive density; Stieltjes inversion excludes singular continuous mass there, and the two remaining points cannot support a continuous measure. Thus the two mutually orthogonal cyclic ladders each have simple a.c. spectrum and their sum has multiplicity two, without leaving a possible exceptional embedded level.

**Verification scope.** Stock Lean 4.37.1 leaf ThiemannHorizontalDensitySpectrum d9c480ed8120 checks the actual original angular radical, its slit-coordinate multiplier, projection's first derivative, both full Jacobi recurrences, two endpoint squares, and even-chain exact Weyl/Wronskian coefficients. The source harmonic/Hilbert identification, Legendre functions and spectral theorem are analytic as documented, not themselves a full kernel proof.
