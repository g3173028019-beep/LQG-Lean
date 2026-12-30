[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual propagating spherical scalar characteristic of the covariant Han–Liu μ̄ Hamiltonian: nonhyperbolic sector and a superluminal Nariai branch

This is distinct from the 2025 Alonso-Bardaji scale-independent dust model, and from the homogeneous AOS black hole. Use M. Han and H. Liu, [arXiv:2212.04605v1 (08 Dec 2022)](https://arxiv.org/html/2212.04605), published [PRD 109,084033 (2024)](https://doi.org/10.1103/PhysRevD.109.084033). The source's spherical physical Hamiltonian (20), its radial diffeomorphism constraint (102), and the original full local PDE (130)–(133) are used, not its restricted stationary Killing ansatz (134). A principal cone for the actual (1+1) physical mimetic-time field emerges, with squared characteristic speed that can be negative on allowed smooth homogeneous anisotropic solutions, and is strictly greater than the metric light speed squared at the exact expanding Nariai stationary branch matching the source's numerical core scales. This establishes a Cauchy/hyperbolicity limitation of the full local continuum equations; it does not deny the existence or metric regularity of the particular numerically constructed Killing-symmetric solution, prove the global approach to the attractor, or make a claim about microscopic quantum LQG dynamics.

## 1. Actual local canonical Hamiltonian and principal cone in physical time

Set X=E^x>0, Y=E^φ>0, P=K_x, p=K_φ, d=β√Δ>0. The paper's physical H at N=1, shift zero (20) uses kinetic density
    T=√X Y/(2G d²)[sin² u−4 sin² v],
    u=2d√X P/Y,       v=d√X P/Y+d p/(2√X),
and ordinary spatial-curvature terms. The metric is exactly
    ds²=−dt²+(Y²/X)dx²+X dΩ² .
The constraint D=Y p'−P X'=0 remains first class; the Hamiltonian density is **not** a constraint because the mimetic scalar is physical time φ=t (paper §2, §5.2). In particular treating H=0 as a constraint would remove or alter actual allowed solutions and their perturbations. The Poisson bracket in the paper is {K_j,E^k}=Gδ_j^k, so Ė=−G δH/δK, K̇=G δH/δE.

For compactly supported variations away from endpoints, integrate the original spatial potential by parts:
    ∫ dx/(4G√X)[−2X X'Y'/Y²+2X X''/Y+(X')²/(2Y)−2Y]
     =∫ dx [−(X')²/(8G√X Y)−Y/(2G√X)] .
Thus the only highest second spatial derivative in the momenta equations is
    δṖ=(1/(4√X Y)) δX''+lower derivative terms,
where all background coefficients are evaluated locally; δṗ has at most first derivatives. Direct differentiation of T gives
    G T_PP = 4 X^(3/2)/Y (cos 2u−cos 2v).
Since δẊ=−G T_PP δP−G T_Pp δp+lower algebraic terms, the propagating second derivative in δẌ has coefficient
    (X/Y²)(cos 2v−cos 2u).
Therefore the radial speed relative to the **physical metric orthonormal radial direction** is
    c_s²=cos 2v−cos 2u .
The factor X/Y² converts to coordinate speed squared and equals the metric radial light speed squared. This expression comes from the actual Hamiltonian's momentum Hessian, not substitution of a homogeneous FLRW Friedmann sound speed. It is confirmed directly from the source's original PDE (130)–(133) below.

To avoid an unphysical gauge mode, an independent radial-diffeomorphism reduction is available wherever X'≠0. Fix areal radial gauge X(x) and solve the actual D constraint P=Y p'/X'. The reduced canonical pair is (p,Y) with the same bracket, because δX=0 on the gauge slice. In this local gauge the physical reduced Hamiltonian density is
    H_red=Y A(X,p,p')+B(X,X')/Y,
    B=−(X')²/(8G√X),
    A=√X/(2G d²)[sin²(2d√X p'/X')−4sin²(d√X p'/X'+d p/(2√X))]
      −1/(2G√X).
The preserving radial shift is N^x=G A_{p'}=G T_P/X'. It is not an independently imposed lapse choice. The principal coupled physical perturbations in the comoving derivative ∂t−N^x∂x are
    D_t δY = G Y A_{p'p'} δp'' + lower terms,
    D_t δp = 2G B Y^-3 δY + lower order terms.
Here A_{p'p'}=4 X^(3/2)/(G X'^2)(cos 2u−cos 2v), so their combined speed coefficient
    2G² B A_{p'p'}/Y²=(X/Y²)(cos 2v−cos 2u)
agrees exactly. Shift only adds coordinate advection, not a change in the relative propagation cone. This construction is valid away from areal extrema; the direct homogeneous calculation below treats X'=0 without using that gauge.

## 2. Direct original PDE and constraint-preserving physical perturbations at homogeneous anisotropic backgrounds

For clarity choose β=1, as in the paper's actual black-hole calculations (125), and d=√Δ. Use the authors' variables in (129):
    E^x=e^(2ψ), E^φ=e^(ξ+ψ),
    K_x=ζ₂ e^ξ/8, K_φ=−(ζ₁+ζ₂)e^ψ/4,
    U=d ζ₂/2=2u,     V=d ζ₁/4=−2v .
They give the original local proper-time evolution (132)–(133):
    ξ̇=sin U/(2d),      ψ̇=−(sin U+2 sin V)/(2d).
From exactly (130)–(131), the highest spatial derivatives are
    U̇=2d e^(−2ξ) ψ'' + terms with at most first derivative,
    V̇=−d e^(−2ξ) ψ'' + terms with at most first derivative.
Consequently ψ̈=e^(−2ξ)(cos V−cos U) ψ'' + lower principal order, the same c_s² as before. In these variables the actual radial constraint is
    V'+U'/2+(V+U) ψ'=0 .
Indeed D=−e^(ξ+2ψ)/d times this bracket. For a spatially homogeneous *exact* solution of the original PDE, let U,V,ξ,ψ be time-dependent with no spatial dependence. The original Hamiltonian ODE is smooth for X,Y positive and requires only D=0, which holds identically; this defines actual local solutions, not arbitrary frozen inconsistent background data.

The time gauge is the physical mimetic clock. At these homogeneous backgrounds δψ is invariant under residual radial diffeomorphisms, since the background ψ'=0 and ψ is the logarithm of physical areal radius. For each nonzero Fourier mode of spatial frequency n in the radial coordinate, the linearized constraint becomes exactly
    δV=−δU/2−(V+U)δψ .
It is preserved by the original linearized evolution by first-class constraint preservation (103). The remaining exact linear mode system for (δψ,δU) is closed on this homogeneous background:
    δψ̇ = [(cos V−cos U)/(2d)] δU + [(V+U)cos V/d] δψ,
    δU̇ = −2d e^(−2ξ) n² δψ + C₁(t)δU+C₂(t)δψ .
C₁,C₂ are smooth bounded functions on any small time interval of regular background evolution; from (131) there is no δξ nonderivative contribution at homogeneous background, since all e^(−2ξ) gradient terms vanish there. The δξ equation is then driven by δU and cannot eliminate the invariant δψ. This exact reduced constraint-preserving system proves the cone is physical even at X'=0.

## 3. Actual regular background with negative characteristic speed and failure of Sobolev Cauchy estimates

Take an initially homogeneous smooth Kantowski–Sachs geometry with finite X,Y>0, U=0, V=ε in (0,π). The prescribed values determine original K_x,K_φ exactly and obey D=0; no additional H=0 constraint applies. The homogeneous Hamiltonian ODE has a regular local solution through this data. Choose a compact time interval [0,T] small enough that cos V−cos U≤−η for some η>0, by continuity. This includes a potentially very low initial holonomy phase ε (although growth at wavelengths beyond the validity of an effective model is not a claim about the quantum UV). It produces negative c_s² on an actual regular mimetic solution sector. Spatially homogeneous solutions can be used on a local radial product domain or a compact periodic radial quotient; the finding is local and does not require this homogeneous test background to be asymptotically Schwarzschild.

For explicit high-frequency ill-posedness of the continuum linearized Cauchy problem, scale the second Fourier amplitude to δU/n. The exact reduced system above becomes a two-dimensional ODE with leading real matrix
    n M(t),        M=[[0, c_s²/(2d)], [−2d e^(−2ξ),0]] ,
plus coefficients bounded uniformly in n. M has distinct real eigenvalues ±λ(t), λ=e^(−ξ)√(−c_s²)>0, uniformly separated on [0,T]. A smooth uniformly bounded eigenbasis and inverse put the system into v̇=n diag(λ,−λ)v+C(t)v, with uniformly bounded C on that interval. Start with v₊(0)=1,v₋(0)=0. For all sufficiently large n the cone v₊>0, |v₋|≤v₊ is invariant: at either boundary, the ±nλ terms point strictly into the cone compared with the bounded couplings. Within it v₊ grows at least exp[(n λ_min−C₀)t] for a uniform C₀. Choose the growing eigenbasis orientation with nonzero first component on both directions; if a bound specifically on δψ is desired, a smaller fixed cone |v₋|≤κ v₊ for suitable κ>0 is likewise invariant for large n and gives |δψ|≥c v₊. Thus a gauge-invariant metric perturbation itself, not just the constrained momentum or a residual gauge perturbation, has exponential-in-n growth. Real perturbations can use cosine modes, and the radial periodic quotient gives a concrete Sobolev norm. The exponential outruns any finite difference in Sobolev weights, so the linearized continuum solution operator is not bounded from initial to fixed positive time data in any finite-loss Sobolev estimate. This establishes genuine lack of strong hyperbolicity of the full physical local system on this admitted background sector.

The statement is about the specified local effective **continuum PDE**. For a microscopic model with a cutoff it does not establish instability all the way up an unbounded physical spectrum; nor does it establish that every background or the particular numerical black hole trajectory crosses this region. It identifies an allowed sector where the inferred smooth covariant geometry does not automatically supply a well-posed local initial value problem.

## 4. Exact expanding Nariai branch, strict superluminal metric-relative characteristic

The source §7.1 finds a numerical asymptotic dS₂×S² core, ψ=log r₀ constant, ξ increasing in physical time at rate 1/a₀, U,V approaching constants. Analyze the exact stationary branch of the full local PDE, without claiming proof of the global Killing-trajectory attraction. For ψ'=0, U,V constant and ξ=t/a₀+g(x) with arbitrary static radial-coordinate choice g, the spatial derivative terms of (130),(131) vanish. From ψ̇=0 and expanding ξ̇>0,
    sin U+2 sin V=0,    a₀/d=2/sin U>0 .
The two constant-momentum equations give
    (U+V)sin U=A,       A=4cos V−cos U−3,
    2d²/r₀² +4(U+V)sin V+A=0 .
Using the first relation yields A=2d²/r₀²>0. In particular cos V>cos U (otherwise A≤3cos V−3≤0), establishing radial hyperbolicity at every such positive-radius expanding stationary solution. No assumption of a metric light cone for the additional scalar has been made.

The exact branch matching the source's numerical radii uses U∈(π/2,π), V=−arcsin(sin U/2)∈(−π/6,0). Define
    f(U)=(U+V(U))sin U−4 cos V(U)+cos U+3 .
Then f'(U)=(U+V)cos U−V' sin U<0 on this interval because V'=−cos U/(2cos V)>0 and U+V>0. In particular f has at most one root on that branch. An elementary strict rational bracket locates the exact root in (23/10,12/5). At U=23/10 use sin U∈(0.745,0.747), cos U∈(−0.668,−0.665), |V|∈(0.381,0.383), cos V∈(0.926,0.929). At U=12/5 use sin U∈(0.675,0.676), cos U∈(−0.738,−0.737), |V|∈(0.344,0.346), cos V∈(0.940,0.942). All brackets follow from the alternating Taylor sums through terms n=5,6 of sine/cosine, plus monotonic sine on the arcsine comparison range; exact rational polynomial inequalities are checked in Lean. The sign bounds are
    f(23/10)>(2.3−0.383)·0.745−(4·0.929+0.668−3)>0,
    f(12/5)<(2.4−0.344)·0.676−(4·0.940+0.737−3)<0.
The intermediate-value theorem and strict derivative supply a unique exact root in this interval. Across it, cos V>0.926 and cos U<−0.665; hence
    1.591 < c_s²=cos V−cos U < 1.680 < 1.7 .
This is a strict superluminal characteristic relative to the physical metric cone of the actual spherically symmetric mimetic-time model. It is a local propagation statement about the continuum physical scalar, distinguished from the metric null geodesics themselves. Approximate bisection (not used for the proof) gives U≈2.3330468752,V≈−0.3700283493, c_s²≈1.62286807, c_s≈1.27391839, r₀/d≈1.18685715,a₀/d≈2.76516660. The latter scales agree closely with the source Fig.8 numerical fits r₀/√Δ≈1.186 and a₀/√Δ≈2.769; we do not equate approximate fitted numbers with exact identities. The exact root and geometry provide a real regular Nariai solution of the source's full local equations. For the numerical black hole asymptote, its exhibited phases/scales are consistent with this branch, but global convergence of the specific exterior-to-core solution has not been established analytically here.

A covariant Lagrangian with a physical clock need not force perturbation characteristics to follow the metric null cone. Therefore this superluminality alone is **not** a contradiction of diffeomorphism covariance, and does not prove physical superluminal signaling in the underlying full quantum theory. The nonhyperbolic admissible sector from §3, however, is a distinct continuum mathematical obstruction to an unrestricted local Cauchy formulation, even though the particular radial ODE and regular stationary core may remain valid.

Proof status: stock HanLiuCovariantRadialCharacteristics checks finite exact rational Taylor/bracket inequalities and coefficient identities. The physical Hamiltonian reduction, constraint-preserving real mode analysis, Sobolev failure, stationary existence/uniqueness and speed comparison above are analytic. No full Lean build, no high-frequency PDE integration, and no numerical long-distance black hole evolution was needed.
