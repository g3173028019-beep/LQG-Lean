[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Global visibility and exact finite redshift of the regular-center singularity in a matched local covariant AB star

This strengthens the previous corrected ab-regular-center-finite-time-singularity.md: the central singularity in a *chosen finite no-crossing star* can emit an actual outgoing radial null geodesic reaching future null infinity of the original matched vacuum spacetime, and that ray has a finite nonzero energy transfer to infinity. Use the same original Alonso-Bardaji Hamiltonian and positive-mass marginal dust solution of [arXiv:2410.20529v2](https://arxiv.org/html/2410.20529v2) (04 Jun 2025), Eqs.(15),(35)–(38),(53), not a new matching or a different vacuum. No generic global nakedness claim is made for large stars or arbitrary profiles; this is an exact admissible small finite star counterexample to blanket nonsingularity.

## 1. Choosing the star boundary in the existing outgoing-ray wedge

Let b∈(0,1), c=1−b, as in the prior proof (in the exact homogeneous physical-density case it suffices to take b=1/2). Write
    m=L a x³[1+O(x²)], r₀=Lx, a>0,
    τ₀(x)=τ_c+A x²+O(x⁴), A>0,
    ṙ=−Q√(2cm/r),    Q=1−2bm/r,
    ds²=−dτ²+B² dx²+r²dΩ²,     B=r'/Q^(3/2)>0.
The earlier explicit profile m=L a x³ has strict shell ordering for every x>0. The corrected exactly uniform physical-density profile has strict shell ordering on a positive interval 0<x≤δ by the exact p<pcrit criterion (and the same positive time offset). Either provides regular constraint data and a finite star whose boundary can be chosen at any x_s in that interval. The local outgoing null curve previously constructed by a barrier and compactness argument has
    τ(x)−τ_c ∼ C x^(7/3),    y(x)=r/(2m)∼Y x^(-2/3), C=2LaY>0 ,
holds on a positive interval 0<x≤δ', and remains entirely untrapped, y>1 there. The region includes the physical initial center (for τ<τc), not a puncture. Choose a positive fixed x_s smaller than both δ and δ', satisfying 2m/r₀<1 initially; retain only the interior radial range 0≤x≤x_s. This choice is not a time-dependent surgery: the exact comoving star radius is fixed already on the initial slice. Its mass parameter m_s=m(x_s)>0 is finite. Arbitrary macroscopic L makes the initial curvature small without changing any of these dimensionless comparisons.

The ray now exits the star at (τ(x_s), r_s) with r_s>2m_s. Its past affine parameter is finite and R₄ diverges as x^-4 at the same singular endpoint, as rigorously proved previously. The Darmois matching at x_s between the original dust and the original vacuum is exact: equal mass parameter and b, κ=0, Ω²=Q, matching h=−dτ²+r_s²dΩ² and angular extrinsic curvature r_s Q_s^(3/2)dΩ² (source Eq.34), zero time extrinsic curvature. This grants a C¹ matching metric in regular normal coordinates, sufficient to extend this geodesic through the finite density discontinuity, without a distributional thin shell. Only local smoothness on both sides and the ordinary Darmois matching are used. At exit the outward photon derivative has
    dr/dλ = k^τ(ṙ+r'/B)=k^τ Q(√Q−√(c/y))>0,
since Q−c/y=1−1/y>0. The tangent is genuinely outward relative to the comoving boundary, not a ray moving outward only in label coordinates.

## 2. Exact global exterior continuation and future null infinity

Immediately outside that chosen boundary the actual diagonal vacuum metric (15) in the untrapped exterior is
    ds²=−F_v(r)dt²+G_v(r)dr²+r²dΩ²,
    Q_v=1−2b m_s/r, F_v=(1−2m_s/r)/Q_v,
    G_v=1/[Q_v²(1−2m_s/r)] .
The normalized future timelike Killing field ∂t exists throughout r>2m_s. The outgoing future radial null ray's conserved photon energy E=F_v dt/dλ>0 gives
    dr/dλ=E/√(F_v G_v)=E Q_v^(3/2)>0 .
This exact ODE continues for every r≥r_s with Q_v>0 and remains untrapped. At exit the boundary's areal radius is decreasing and the ray's increasing. Subsequently the actual boundary continues monotonically collapsing by (37a) towards 2bm_s; the photon remains strictly outside it and cannot enter a nonvacuum or trapped region. Its affine length to r=∞ is infinite, since dλ/dr=1/(E Q_v^(3/2))→1/E.

In addition there is a genuine conformal future null infinity, not just infinite areal radius. Define r_* through dr_*/dr=√(G_v/F_v), u=t−r_*. The ray has u constant. Let z=1/r, with z the new conformal factor in this paragraph only (not the Hamiltonian's Ω). Then
    z² ds²=−z² F_v du²+2 Q_v^(-3/2) du dz+dΩ² .
F_v and Q_v are smooth analytic near z=0, Q_v(0)=F_v(0)=1. The conformal metric is nondegenerate there and its normal dz is null; the boundary z=0 is therefore future null infinity in the outgoing chart. Our future null ray of fixed u meets this boundary, with positive finite exterior energy. This is global visibility for the specifically chosen small finite star: the null geodesic with curvature-singular finite-affine past endpoint extends to the asymptotically flat future null infinity of the original complete star-plus-vacuum matching. No need to integrate an arbitrary larger star or to identify every generator of the event horizon. The global spacetime itself is singular and cannot have a C² regular extension through that past endpoint.

## 3. A physical invariant photon observable and exact attenuation formula inside the star

The outgoing photon has affine components k^τ>0 and k^x=k^τ/B. An invariant energy that matches the normalized static exterior energy is particularly simple in this sector. Use the unit dust flow u=∂τ and outward unit radial spacelike n=B^-1 ∂x. Define the future-directed spherical Kodama vector K^a=ε^{ab}∇_b r, choosing orientation so K^τ=r'/B=Q^(3/2), and write
    w=√[2c m/(r−2bm)]=√[c/(y−b)],
    ṙ=−Q^(3/2) w,
    ξ_loc=Q^(-3/2)K=u+w n .
Its norm is −1+w²<0 exactly in the untrapped region y>1. This constructs ξ_loc geometrically from the physical metric, the areal radius and Q; it is not an independently postulated Killing field of the time-dependent dust interior. In vacuum the same normalized Kodama vector equals the asymptotically normalized timelike Killing field ∂t because F_v G_v=Q_v^-3. The Darmois conditions make ∇r continuous, and Q agrees at the boundary, so ξ_loc has continuous value there. Thus
    ℰ(x)=−g(ξ_loc,k)=k^τ(1−w)
is a local scalar photon-energy observable with ℰ(x_s)=E, the actual sensed energy in the asymptotically flat exterior's common normalization.

The physical null geodesic equation gives d log k^τ/dx=−∂τ B. To derive an exact evolution for ℰ, prime means a coordinate-x derivative at fixed τ in the next identities. Using ṙ=−Q^(3/2)w and ṁ=0,
    ∂τ B=−w'+3b m' w/(r Q) ,
where the terms containing Q_r r' cancel between the time derivative of r' and of Q. Also B∂τw=−r' w w_r, and total along-ray dw/dx=w'+B∂τw. Consequently
    d log ℰ/dx=−∂τB−(w'+B∂τw)/(1−w)
       =−m' [w w_m/(1−w)+3b w/(r Q)] .
Using w_m=w r/[2m(r−2bm)] in the positive mass domain, the exact balance equation is
    d log ℰ/dx = − m' [
        c r/((r−2bm)²(1−w)) + 3b w/(r−2bm)
      ] .
No approximate effective density, external luminosity defect, or GR substitution enters. The coefficient is strictly positive for y>1, b,c>0. Thus the normalized Kodama energy of every outward untrapped photon is strictly attenuated through a strictly positive mass-gradient region on this marginal solution, regardless of the sign of the raw comoving k^τ derivative. The exterior has constant E. A separate symbolic differentiation directly from B and the actual original f=ṙ confirmed both identities exactly (zero residual); the Lean leaf checks the finite cancellation corresponding to the first transition.

## 4. Finite nonzero transfer from the singular endpoint and a small-star asymptotic

Along the actual singular outgoing ray of §1 we already know k^τ→k₀ in (0,∞) from ∂τ B=O(x^-2/3). Also w→0 since y→∞. Therefore the endpoint limit ℰ(0+)=k₀ is finite and positive (it is a limiting local frequency, not a physical emitter assumed to exist at the singular point). The exact Kodama evolution gives
    E/k₀ = exp(−∫₀^{x_s} m'(x) [
       c r/((r−2bm)²(1−w)) + 3b w/(r−2bm)
       ] dx) .
On this ray m'=3La x²[1+O(x²)], r=C x^(7/3)[1+O(x^(1/3))], w=√(c/Y)x^(1/3)[1+O(x^(1/3))], Q=1+O(x^(2/3)). Hence the integrand is
    (3cLa/C) x^(-1/3)+O(1)
and is positive integrable. Thus E/k₀ lies in (0,1) for any one chosen x_s of §1; the photon is not hidden by infinite redshift before reaching null infinity. Moreover for the family of admissible fixed-radius boundary choices tending to the center,
    log(E/k₀)=−(9cLa/(2C)) x_s^(2/3)+O(x_s)
              =−(9c/(4Y)) x_s^(2/3)+O(x_s) .
The O(x_s^(1/3)) contribution to log k^τ cancels the leading outward matching Doppler shift in this invariant energy; the surviving leading loss is negative and of order x_s^(2/3). This is a precise nonperturbative physical transfer statement on the actual singular ray. It does not assign a physical emitter at a singular point, merely relates the limiting positive affine-normalized frequency in the original geometric light cone to the asymptotic observer's conserved energy. Because the finite ratio is independent of the affine rescaling of k, it is a genuinely invariant redshift comparison.

Source scope: §§III.3, IV.1 and VII of the 2025 paper describe the complete star and the resolution of its GR singularities; the fixed-positive-mass boundary and vacuum-only geodesic calculations remain valid. This chosen no-crossing, initially regular, optionally precisely uniform-density star gives a global singularity visible to future null infinity within the actual nonhomogeneous local effective model, despite the harmonic core behavior of individual m>0 shells. The original broad statement therefore needs a further restriction on central data or a change to the dynamics; this is not a conclusion about the full LQG Hamiltonian or all effective models, nor a literature-priority claim.

Proof status: stock ABGlobalNullVisibility checks only finite algebra of the timelike region, exact redshift cancellation and coefficient; all geodesic existence, convergence, conformal completion, matching and differential/integral redshift proofs above are analytical. There is no finite box standing in for the collapsing physical metric.
