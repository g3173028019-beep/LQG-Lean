[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Sharp ultraviolet tensor production on an actual LQC massless bounce: hybrid fractional singularity versus dressed inverse-square Stokes scattering

This goes beyond the polynomial ultraviolet estimate in hybrid-massless-tensor-legendre-ir.md, using the actual tensor equations of the [Mena Marugán, Vicente-Becerril, Yébana Carrilero paper, arXiv:2409.18302v1](https://arxiv.org/html/2409.18302v1) (Eqs. 6 and 9, with the source's effective LQC background). It concerns pure massless scalar, an entire two-ended contracting/expanding background and the common asymptotic Jost vacuum. Its ultraviolet limit is a mathematical property of those effective equations, not a claim that trans-Planckian modes are reliably described by microscopic LQG. It does not test their different massive-inflaton NO-AHD power-spectrum computation.

## 1. Dimensionless true background and analytic conformal inverse

Set t_B=(24πGρ_c)^(-1/2), x=t/t_B=sinh y, a=a_B cosh^(1/3)y. Scale conformal time by u=a_B η/t_B and wave number by K=k t_B/a_B. Then
    u(y)=∫_0^y cosh^(2/3) v dv,
    μ_uu+[K²+S(u)]μ=0,
    S_h=(1/9)cosh^(-4/3)y,
    S_d=(1/9)cosh^(-4/3)y−(4/9)cosh^(-10/3)y.
These are the true canonical tensor masses, not a potential fit. Both are real for real u and decay as O(u^-2). Let
    D=∫_0^(π/2) cos^(2/3) v dv
     =√π Γ(5/6)/(2Γ(4/3)).
On the strip |Im y|<π/2 choose the logarithm of cosh y in the right half-plane. There Re u'(y)>0 because arg u'∈(−π/3,π/3). The strip is convex, so integrating u' along any connecting straight segment proves injectivity: Re((u(y₂)−u(y₁))/(y₂−y₁))>0. The inverse is analytic. Boundary values at y=s±iπ/2 obey
    Im u(s±iπ/2)=±[D+sin(π/3)∫_0^|s| sinh^(2/3)v dv].
This follows by following first the imaginary axis and then the boundary line, using cosh(s±iπ/2)=±i sinh s. Also |u(y)|→∞ uniformly as |Re y|→∞ for |Im y|≤π/2, by its exponential primitive (with bounded lower-order term). Therefore the image contains the entire horizontal strip |Im u|<D: any finite image boundary is on the two displayed curves, and the real axis is in the image. The same observations give analytic extension of the inverse across each point of Im u=±D other than u=±iD. More explicitly, the boundary map is locally nonsingular for s≠0, and the image near a boundary point of the inverse strip has no other finite escape. The large-|Re u| estimates on all closed sub-strips extending to these horizontal boundaries are uniform since u∼(3/2)2^(-2/3)sign(Re y) exp(±2y/3) at the corresponding end. Thus both S_h,S_d and their u derivatives have uniform O(|Re u|^-2), O(|Re u|^-3) tails.

Only the lower boundary will enter the positive-K Jost reflection. Write w=u+iD and z=y+iπ/2. The interior above this singularity has
    cosh y=−i z[1+O(z²)],
    w=i (3/5)(−iz)^(5/3)[1+O(z²)],
    cosh y=[−i w/(3/5)]^(3/5)[1+O(w^(6/5))].
These relations hold by analytic Puiseux inversion with the indicated branch (positive cosh when w is positive imaginary), throughout the upper half of a sufficiently small w-disk, including limiting real w≠0. The differentiated remainder estimates follow from convergent analytic power series in the local fractional coordinate. Consequently, uniformly approaching the lower singularity,
    S_h(u)=C (−iw)^(-4/5)+O(|w|^(2/5)), C=(3/5)^(4/5)/9,
    S_d(u)=(4/25)w^-2+O(|w|^(-4/5)).
The local dressed coefficient has the positive sign: −(4/9) cosh^(-10/3)y = (4/9)(3/5)² w^-2 + less singular terms. The undifferentiated hybrid remainder is continuous at w=0 and has derivative O(|w|^-3/5). Both branches are defined by continuation from Im w>0.

## 2. Exact Jost contour shift and stability under L¹ convergence

Use incoming μ∼exp(−iKu) and μ∼α exp(−iKu)+β exp(iKu) at future infinity (unit normalization 1/√(2K) would cancel from coefficients). For any σ<D, set q=Re u with u=q−iσ and normalize the shifted incoming mode by multiplication by e^(Kσ), so on this line it has incoming e^(−iKq). Its shifted potential is S_σ(q)=S(q−iσ); the outgoing coefficients are α_σ=α and β_σ=e^(2Kσ)β. This is an exact relation: analytic continuation of the incoming all-line Volterra solution agrees with the shifted incoming solution by contour deformation, because S is analytic between the lines, decays uniformly at both ends, and for fixed K,σ the plane-wave kernel on the intervening finite-width strip is bounded. In particular this continuation can be seen using the first-order plane-wave coefficients: they are analytic and their derivatives at either end are uniformly O(|q|^-2) times the corresponding bounded amplitudes, as controlled by the finite-height vertical continuation and L¹ integral equation. Hence their limits on vertical segments at the ends agree. The normalization changes only the second plane-wave coefficient by the displayed exponential.

For any complex integrable S_σ ordinary variation of constants gives
    A′=−i S_σ(A+B e^(2iKq))/(2K),
    B′= i S_σ(A e^(−2iKq)+B)/(2K),
    (A,B)(−∞)=(1,0).
The integrated absolute-coefficient norm is bounded by exp(||S_σ||₁/K). Thus at fixed K the scattering map is continuous under L¹ changes of the potential (difference equation and Grönwall). If ||S_σ||₁ is uniformly bounded and K large,
    B(+∞)=i/(2K)∫ S_σ(q)e^(−2iKq)dq+O(K^-2)
uniformly, because A−1 and B are O(K^-1). The error statement here is applied on shifted lines, not the original real line where a polynomial error alone could obscure the exponentially weak actual reflection.

## 3. Sharp hybrid lower-boundary Fourier asymptotic

For hybrid the boundary potential S_{h,D}(q)=S_h(q−iD+i0) is integrable. The local Puiseux expansion and uniform tails bound the approach by C'(1+|q|^-4/5) on any bounded interval, and a uniform integrable tail. It follows that S_{h,σ}→S_{h,D} in L¹ as σ↑D. The exact continuation identity and continuity of the scattering map imply
    e^(2KD) β_h=i/(2K)∫_ℝ S_{h,D}(q)e^(−2iKq)dq+O(K^-2).
Near q=0, S_{h,D} = C (−iq+0)^(-4/5)+remainder. The latter after subtracting the leading singularity with a smooth compact cutoff has integrable first derivative, giving Fourier transform O(K^-1). For p=4/5, the singular local transform satisfies
    ∫ (−iq+0)^(-p) χ(q)e^(−iξq)dq
       = (2π/Γ(p)) ξ^(p−1)+O(ξ^-1), ξ→+∞,
where χ=1 near zero. One derivation starts with the Laplace representation (ε−iq)^(-p)=Γ(p)^(-1)∫_0^∞ t^(p−1)e^(−εt+iqt)dt and its tempered Fourier transform 2π ξ^(p−1)e^(−εξ)/Γ(p) for ξ>0. As ε↓0 the limit is a locally integrable branch and the omitted smooth-tail function has integrable derivative and vanishes at infinity, so its oscillatory Fourier transform away from zero is O(ξ^-1). This also follows by integrating the two real half-line singular powers, whose phases are e^(±iπp/2) and whose coefficients sum to 2π/Γ(p).

Therefore the actual hybrid amplitude has the exact leading coefficient
    β_h(K) ~ i C_h K^(-6/5) e^(−2DK),
    C_h = π 2^(-1/5)(3/5)^(4/5)/(9 Γ(4/5)) >0.
In particular the corresponding particle production is |β_h|²~ C_h² K^(-12/5)e^(−4DK), not merely superpolynomially small. The relative error tends to zero because the O(K^-2) shifted scattering error and the O(K^-2) Fourier-remainder contribution are both smaller than K^-6/5.

## 4. Sharp dressed limit: exact rescaled inverse-square Stokes model

The dressed boundary is not integrable, so applying the hybrid boundary Born approximation would be wrong. Instead choose σ_K=D−1/K and rescale X=Kq. The exact normalized shifted dressed equation becomes
    M_XX+[1+U_K(X)]M=0,
    U_K(X)=K^-2 S_d(X/K−iD+i/K).
It has incoming e^(−iX) and outgoing β_K=e^(2KD−2)β_d. The Puiseux remainder proves
    ||U_K−(4/25)/(X+i)²||_{L¹(dX)}=O(K^-1).
Indeed, in the original q coordinates the subtracted local remainder is O(|q+i/K|^-4/5) with uniformly bounded integral; away from q=0 both the exact function and the inverse-square comparison have uniformly integrable tails. Changing variables gives the extra factor K^-1. This is the fully rescaled exact physical operator, not a formal Stokes matching with an unspecified error. Since the scattering map at fixed dimensionless frequency one is continuous in complex L¹, β_K converges to the exact reflection amplitude of this inverse-square shifted equation with g=4/25.

For this model set W=X+i, ν=√(1/4−g)=3/10. Define the normalized Hankel waves
    h_1(W)=√(π W/2)e^(i(πν/2+π/4)) H_ν^(1)(W),
    h_2(W)=√(π W/2)e^(−i(πν/2+π/4)) H_ν^(2)(W).
Then h_1∼e^(iW) and h_2∼e^(−iW) at the right end. The incoming solution along the line Im W=1 is e^(-1)h_1(−W), since −W approaches the positive real direction at the left end with imaginary part −1, and h_1(−W)∼e^(−iW)=e^(1−iX). On the right the continuation `−W=e^(−iπ)W` below the cut gives
    H_ν^(1)(e^(−iπ)W)
      =2cos(πν)H_ν^(1)(W)+e^(−iπν)H_ν^(2)(W),
which follows by writing Hankel waves in terms of J_ν and J_−ν (or [DLMF §10.11](https://dlmf.nist.gov/10.11)). The square-root factor acquires e^(−iπ/2). With the displayed asymptotic normalization this gives the exact connection
    h_1(−W)=h_2(W)−2 i cos(πν) h_1(W).
Thus the incoming solution e^(-1)h_1(−W) has outgoing coefficient for e^(+iX) equal to −2i e^(−2)cos(πν), and coefficient for e^(−iX) equal to 1. The model has a complex potential, so this latter pair need not satisfy a real-potential flux identity; the original physical real-line scattering does. Undoing the exact contour normalization yields
    β_d(K) ~ −2i cos(3π/10) e^(−2DK).
In fact the rescaled L¹ estimate makes the coefficient error after factoring the exponential O(K^-1). The leading nonzero Stokes coefficient is not the ordinary Born value, which would be −2π i (4/25); direct high-K expansion on the original real line cannot capture this distinction. This analysis uses the exact original metric-derived negative dressed mass near the bounce, not an artificial instantaneous jump.

## 5. Physical comparison and proof status

Both effective prescriptions have precisely the same leading ultraviolet exponential slope because D is fixed by the common complex conformal bounce. But the algebraic prefactors are demonstrably different:
    |β_d|² / |β_h|² ~ [4cos²(3π/10)/C_h²] K^(12/5).
Both in/out β have every polynomial ultraviolet momentum moment finite (and, using the earlier logarithmic infrared results, the three-dimensional number and energy integrals are finite). The stronger algebraic suppression of hybrid is a physical distinction between the actual tensor generation channels on one specific pure kinetic trajectory. There is no claim about real high-energy validity of the effective equations, all background states, inflationary potential choices, or a microscopic decision between them. Proof status: the finite arithmetic of the exact local exponent, coefficient, and Bessel index is checked separately in MasslessTensorUltravioletStokes.lean; complex analytic inverse, Jost continuation, Fourier transform and rescaled inverse-square scattering are the analytical proof here, not fully kernel-verified differential-equation analysis.
