[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True two-polarization nonlinear geometry: the original T² material sector has hyperbolic target symmetry

The earlier exact plane-polarized original Einstein/material sector identified one true determinant-free gravitational shear with a canonically normalized massless scalar, preserving all local reference constraints under rotation with the independent scalar. Here retain BOTH physical transverse polarization coordinates, with no artificial diagonalization of the transverse metric. The exact original reduced ADM Hamiltonian has the negatively curved hyperbolic-plane wave-map target, admits real target SL(2,R) canonical transformations preserving the full base geometry and reference source, and contains a genuine nonlinear coupling between the two polarizations. Every target geodesic is a true invariant scalar-equivalent sector (not just one coordinate choice); arbitrary two-field excitations do not have such a flat scalar reduction. We also exhibit a true nonzero short-clock quantum relative geometry response from an initial cross-polarized perturbation to the other material shear coordinate. This is an exact nonlinear ORIGINAL continuum material symmetry-sector construction and a controlled original full-source finite-mode physical transfer, not a modification or exact symmetry of the finite quantum lattice.

## 1. Actual two-polarization symmetry sector and exact ADM kinetic/gradient reduction

Use original Han–Liu arXiv:2101.07659v1 signed Gaussian-reference dust gravity + independent massless real scalar and the true regular analytic principal continuum source. Impose actual y,z commuting material translations and simultaneous transverse inversion (y,z)→(−y,−z), but NOT the individual transverse reflections that forced a diagonal shear in the preceding polarized packet. This permits the full two-by-two positive transverse metric while forbidding base–fiber cross components, consistently with actual continuum symmetry preservation. The genuine spatial metric and ADM spacetime metric in this sector may be written
    ds²=−N²dt²+A²(dx+N^xdt)²+B² γ_AB dy^A dy^B,
    γ positive symmetric 2×2, det γ=1.
All functions A,B,γ,φ depend on t,x; the independent scalar has no transverse gradient. The Gaussian reference J may have an x component but no transverse components by symmetry. We expose lapse and shift in the actual constraints and later return to the original physical N=1,N^x=0 material gauge. The true volume V=AB² and transverse area determinant B⁴ are independent of the target shape γ. 

Define proper coordinate derivative D_ℓ=A^-1∂_x and normal time derivative D_t=(∂t−N^x ∂x)/N. The transverse mixed extrinsic curvature is
    K^A_B=k_B δ^A_B + (1/2)(γ^-1 D_t γ)^A_B ,
    k_B=D_t B/B,
and the actual axial curvature K^x_x=k_A=[dot A−∂_x(N^x A)]/(N A). Since det γ=1, tr(γ^-1D_tγ)=0 identically. Therefore the actual trace θ=k_A+2k_B and the quadratic extrinsic expression splits into base term plus
    Tr K²−θ² = k_A²+2k_B²−(k_A+2k_B)²
                          +(1/4) tr[(γ^-1 D_t γ)²].
The spatial 1D base plus transverse fiber scalar curvature is also the exact analogous split
    R^(3)=−4 B_ℓℓ/B−2(B_ℓ/B)²−(1/4) tr[(γ^-1 D_ℓ γ)²].
To see it directly set transverse second fundamental matrix α=B_ℓ/B I+γ^-1γ_ℓ/2 on the true spatial fibers. Their intrinsic curvature vanishes; the full spatial scalar is −2 ∂_ℓ trα−(trα)²−trα², and trα=2 B_ℓ/B, trα²=2(B_ℓ/B)²+tr[(γ^-1 γ_ℓ)²]/4. Thus no omitted mixed higher nonlinear terms in the two tensor modes are needed for this exact source identity. These are geometric expressions of the original ADM constraint, not a separate sigma model choice.

Parametrize every positive determinant-one transverse γ globally by real u,v:
    γ=[[e^u, e^u v],
        [e^u v, e^(-u)+e^u v²]] .
The determinant is one and the first diagonal is positive; conversely γ11>0 fixes u=log γ11, v=γ12/γ11. Direct exact two-by-two multiplication gives
    (1/2) tr[(γ^-1 dγ)²] = du²+e^(2u)dv² .
This is the true two-polarization target metric: one coordinate is log transverse shape, the second is normalized offdiagonal shear. The matrix contraction follows, e.g. E=e^u, (γ^-1 dγ)11=du−E² v dv, (21)=E² dv, (12)=2v du+(1−E²v²)dv, (22)=−(11). All determinants and trace factors are checked in the finite Lean algebra. With κ=16πG the genuine original Einstein-Hilbert ADM density N V/κ(R+TrK²−θ²) consequently gives the exact shape Lagrangian
    L_pol = N V/(2κ)[ (D_t u)²+e^(2u)(D_t v)²
                          − A^-2(u_x²+e^(2u)v_x²) ] .
The true base canonical momenta are unaffected by shape velocities since that term contains no dot A or dot B. Its true momenta are
    p_u=V D_t u/κ,        p_v=V e^(2u) D_t v/κ,
and its precise contribution to the ORIGINAL constraints is
    C_pol=κ/(2V)(p_u²+e^(−2u)p_v²)
                      +V/(2κ A²)(u_x²+e^(2u)v_x²),
    D_pol=p_u u_x+p_v v_x .                                  (1)
The original independent scalar contributes separately C_φ=Π²/(2V)+V φ_x²/(2A²), D_φ=Πφ_x. Thus the total Gaussian reference signed material Hamiltonian at its physical lapse and shift is exactly the base C plus these fields, and the actual original momentum residual is their pointwise D sum. No new term for scalar or dust reference stress is introduced.

## 2. Actual hyperbolic target, canonical symmetries, and physical charges

The two-dimensional genuine polarization target metric dσ²=du²+e^(2u)dv² has constant intrinsic Gaussian curvature −1. Indeed its only nonzero independent Christoffel symbols are Γ^u_vv=−e^(2u), Γ^v_uv=Γ^v_vu=1; R_uvuv=−e^(2u), determinant e^(2u), giving −1. Equivalently write y=e^(−u)>0, x=v, giving the hyperbolic half-plane metric (dx²+dy²)/y². The actual independent scalar contributes a flat extra factor if normalized as ϕ=√κ φ under the same kinetic prefactor. Thus the original continuum polarization+scalar kinetic target is H² × R with common normalization, not three independent flat scalar fields. This identifies the actual nonlinear geometry-specific two-polarization coupling beyond the earlier single scalar equivalence.

For any fixed real M∈SL(2,R), transform transverse shape by γ' = Mᵀ γ M. The parameterization remains genuine positive symmetric and determinant one. Its matrix Maurer–Cartan term transforms exactly by conjugacy:
    γ'^(-1)dγ'=M^-1 (γ^-1 dγ) M .
Both temporal and spatial quadratic traces are invariant, hence this is a true target isometry of the original gravitational shape action. Its cotangent lift on (u,v,p_u,p_v) preserves the true canonical form p_u du+p_v dv and the inverse kinetic target metric, while leaving A,B and their momenta unchanged. The exact original C_pol,D_pol in (1) are invariant pointwise (D_pol is the canonical contraction of target momentum and field derivative), as are independent scalar, true base C,D and total signed physical material H. Therefore the corresponding continuum actual regular solutions have identical base geometry, volume, transverse area determinant and true local reference energy/current residuals, including nonzero J_x, in the SAME physical dust time. The transverse metric itself generally differs: M with integer entries can also represent a torus coordinate reidentification, but an arbitrary real M is not a diffeomorphism of the fixed periodic labeled torus. Here it is a real physical source-sector shape symmetry with the material labels fixed, not an assumption that all such transverse geometries are gauge identical.

For concrete target Killing generators take vector fields in (u,v) coordinates
    K1=(0,1),
    K2=(1,−v),
    K3=(2v,e^(−2u)−v²).
They are the translation, signed dilation and signed special conformal isometries of the hyperbolic half-plane. Direct finite differentiation gives [K2,K1]=K1, [K2,K3]=−K3, [K1,K3]=2K2. The genuine canonical momentum charges J_i=∫(p_u K_i^u+p_v K_i^v) dx (transverse coordinate torus volume included in V convention) are exact conserved continuum charges because the constant target transformations preserve actual C and D. Their canonical Poisson brackets are {J_i,J_j}=−J_[Ki,Kj] with the convention {q,p}=1, directly from the cotangent momentum-map algebra. Thus the actual target source symmetry closes a real sl2 algebra. This is distinct from the full physical gauge constraint algebra, and we do not assume these charges quantize without anomaly on the underlying finite graph full Hilbert.

## 3. Geodesic scalar subsectors and genuinely nonlinear two-polarization coupling

The exact polarization field equations from the above ORIGINAL reduced action, in actual base g2 and transverse radius B, are the weighted wave-map equations
    D_2 u − e^(2u) g2^ab ∂_a v ∂_b v = 0,
    D_2 v + 2 g2^ab ∂_a u ∂_b v = 0,
    D_2=□_2+2∇log B·∇ .
The independent scalar obeys D_2 φ=0. These follow by the exact target Christoffel terms (or direct action variation) and are genuine equations of both transverse geometry degrees consistent with the original base Einstein/dust equations.

Every unit-speed affine geodesic Γ(s) in this actual hyperbolic target gives an invariant genuine scalar subsector: set (u,v)=Γ(χ̃) for a real field χ̃(t,x). The wave map equation becomes Γ' D_2χ̃ + (∇_Γ'Γ') |∇χ̃|²=Γ' D_2χ̃, so it reduces exactly to the linear-on-base true scalar wave. Its true shape energy and momentum equal those of χ=χ̃/sqrt(κ) by the unit-speed condition, yielding the exact general geodesic version of the previous single-polarization scalarization. The real target isometry group acts transitively on oriented unit geodesics (hyperbolic half-plane), so these include transverse metrics with both nonzero actual polarization coordinates, not only the diagonal v=0 chart. In this sector rotation of χ with the actual independent scalar φ is the preceding genuine nonlinear O(2) canonical equivalence preserving the full base/real dust response. However maps whose target image is genuinely two-dimensional are not reducible to that geodesic sector by a constant target isometry (isometries are diffeomorphisms); the actual negative target curvature and Christoffel terms matter.

For a concrete genuine physical nonlinear polarization result, take an actual unpolarized analytic plane-symmetric regular base initially, with independent scalar zero and u=v=0 background, true dust/reference regular (background J_x may even be nonzero). Perturb by a small real cross-polarization profile v=λ f(x), with true initial v_t=0, u=u_t=0, and unchanged base initial geometry and canonical base momenta. These are actual material canonical initial data; the true reference normal residuals adjust accordingly and remain regular for sufficiently small λ. At zero independent scalar and the zero shape center, the first true v wave evolves linearly on the actual base, first u and base response vanish by target reflection symmetry, and the exact second coefficient u_2 in the original nonlinear polarized metric equation satisfies
    D_2 u_2 = g2^ab ∂_a v_1 ∂_b v_1.
At the true initial material proper time its value and first time derivative vanish by the actual preparation. In lapse-one, zero-shift original material coordinates,
    u_2,tt(t0,x) = (∂_t v_1)^2−A(t0,x)^(-2)(∂_x f)^2
                = −A0(x)^(-2) f_x² .
For any nonconstant analytic f and a smooth nonnegative spatial detector supported where f_x≠0 this strict negative initial material acceleration persists as a strict negative u_2 response for sufficiently small nonzero positive proper times by continuity of the actual full coupled regular dynamics. This is a genuine relation of two true material shape readouts: u=log γ11 is the normalized chosen y-axis metric norm relative to transverse area, while v=γ12/γ11 is the offdiagonal normalized shear in the original physical labeled chart. A wave on the target geodesic would instead obey the scalarized reduction; here the curve u=0,v varying is a nongeodesic target profile, so the actual nonlinear coupling appears. We do not claim that these coordinate polarization amplitudes are invariant under a changed transverse material frame; both are fixed real material geometric detector definitions (their target-isometry transform is given above). 

For the actual quantum relative counterpart, prepare a positive two-sign genuine localized gravity displacement ensemble ±sqrt(h) of the selected v tangent at zero polarization center, with the corresponding canonical p_v and identical common gravity/scalar reference. The actual original full signed H on each fixed graph, followed by the true regular resolving continuum source's finite analytic parameter-jet convergence, identifies its relative material u detector at order h with exactly u_2 above. Thus this is an actual strict nonzero finite proper-time nonlinear matter-free geometry polarization response measured on true original physical states, not merely the classical abstract curvature of a hyperbolic target. This actual result keeps the full underlying base/reference dynamics, which enter the nonlinear principal jet but do not add an alternate leading u source at this order by the true symmetry.

## 4. Original finite graph transfer and exact scope

All exact wave-map constraint and target-symmetry statements above concern the true regular continuum principal sector recovered from the ORIGINAL AL/holonomy–flux signed source. They do not assume the original gravity lattice polarization operator is a free scalar, or that a constant target M acts as a unitary symmetry of the original exact finite graph quantum gravity Hilbert. For any fixed admissible regular small analytic initial profile in this sector and its target-transformed counterpart, the established actual Gauss lift/analytic coupled nonlinear principal comparison gives convergence of the corresponding genuine original finite graph physical preparations to the actual continuum equations. Their exact canonical continuum target identity therefore transfers equality of base volume/metric/reference stress responses between these actual source solutions in that ordered classical comparison. For fixed resolved relative quantum displacements at their regular centers, the same actual nonlinear Hessian transfer gives the corresponding base response identities and genuine selected u_2 detector above. It is not necessary to suppress physical cross-polarization graph terms: the actual complete source's smooth resolving limit determines the precise original sigma target.

This result adds the exact non-flat two-polarization target, its canonical symmetry and conserved target charges, all geodesic scalar-equivalent sectors and one strict finite-time actual nonlinear polarization response. It leaves open full nonpolarized high-frequency lattice quantum control, any finite-Planck exact target-group representation or anomaly, arbitrary transverse dependence beyond this consistent symmetry sector, full graph continuum uniqueness and arbitrary nonregular dust evolution. No paper correction or modified reference matter couplings are introduced.

**Verification.** HLLActualTwoPolarizationHyperbolicTarget.lean verifies exact unimodular target determinant and kinetic trace, genuine canonical Hamiltonian terms, negative target curvature normalization and Killing brackets, and the strict original nonlinear polarization acceleration. The actual ADM warped geometry, target cotangent lift, real physical reference response and original finite-graph principal/Hessian transfer are analytic arguments above.
