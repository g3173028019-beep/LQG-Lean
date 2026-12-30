[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Anisotropic Einstein–scalar by the physical Regge strut, including resolved approach to a singularity

Consider all homogeneous Bianchi-I massless-scalar trajectories
 q_i=c_i t^{p_i}, φ=φ₀+k log t,  Σp_i=1, Σp_i²+k²=1
in units 8πG=1, c_i>0. The spatial scalar momentum is Q=c₁c₂c₃ k.
The Einstein source is R_{μν}=∂μφ ∂νφ; substitution verifies these
solutions directly. The goal here is not to assume that the finite
prisms obey those equations, or that isotropic scalar proves the
anisotropic case. We use the same geometric Regge model and affine
scalar as continuum-regge-scalar-clock.md; vary all three scales,
the scalar and the strut. The flat permutation (1,0,0) with k=0
is the degenerate trivial clock and is excluded below.

### The freely matched strut has a strict sign on the ENTIRE nonflat scalar-Kasner cone

Let z=(q₁,q₂,q₃,φ), s=1/n² and let the true finite-space Lagrangian
be L_s=L_prism,s(q,V)+q₁q₂q₃ w²/2. In one slab the action is EXACTLY
∫ L_s(z_straight,z'_straight)dt: gravity is linear in q, while the
swept triaxial volume in the scalar term integrates all cross terms
of three affine widths. At fixed h, endpoints, compare it to the
stationary continuous finite-s principal action. With v=(z₊−z₋)/h
and a the local continuous classical acceleration, the difference is
  S_d−S_e = h³ D + O(h⁴),  D=aᵀ L_vv a /24.
Derivation: expand the true path about the midpoint of the straight
line. Its displacement to the required order is a(t²−h²/4)/2
(vertex coordinate t centered at 0), its velocity perturbation a t;
the mean velocity perturbation vanishes exactly. Taylor integration
of the true path gives the correction [L_zz[v,v]−L_vv[a,a]]h³/24
to h L(mid,v), using L_z=L_vz v+L_vv a. Integrating L on the
STRAIGHT line has correction L_zz[v,v]h³/24. Thus the scalar volume's
nonlinear q dependence is not incorrectly dropped. On a regular
compact phase tube all remainder derivatives have their usual smooth
scaled bounds in (z,v,h) by the inverse function theorem for the
Legendre Hessian (invertible, though gravitationally indefinite).

For fixed common endpoint z and CANONICAL incoming momentum p, set
U_d(z,p,h)=∂_h S_d(z,z₊,h) at the endpoint satisfying −∂_z S_d=p.
One obtains U_d=−H(z,p)+3 h² D(z,p)+O(h³). Indeed differentiating
the action defect at FIXED ENDS contributes h²(3D−v·D_v); the true
p_e at the same ends is p−h²D_v, contributing +h²v·D_v to −H.
Self-adjointness identifies the actual previous energy at (z,p) with
U_d(z,p,−h_old). Matching to U_d(z,p,+h_new) propagates the ORIGINAL
strut equation, provided the quadratic coefficient is nonzero.

On the proposed s=0 orbit the physical coefficient is explicit:
  aᵀ L_vv a=(c₁c₂c₃/t³) J,
  J=k²−2 Σ_{i<j}p_i(p_i−1)p_j(p_j−1)
   =2[e₂−e₂²−e₃],  e₂=Σ_{i<j}p_i p_j=k²/2, e₃=p₁p₂p₃.
The +k² comes from the actual scalar acceleration −k/t². For k≠0,
0<e₂≤1/3. If e₃≤0 positivity is immediate; if e₃>0 all p_i>0
(two negative require the third >1, impossible). Each p_i≤1, hence
3e₃≤e₂ and J>0. For nonflat vacuum e₂=0 and e₃<0. Thus positivity
survives uniformly on a compact orbit tube for all sufficiently
small s. Factoring the analytic squared clock as before gives a
unique local forward h_new=h_old+O(h_old²), not the spurious
backward root. Keep p_φ=Q exact by cyclicity and choose one gravitational
component with v_i≠0 to meet the initial lapse constraint by IFT.
This costs O(s+h₀²), since ∇_p(−H)=−v. Regular symmetric straight-line
variational integration has local phase error O(h³): from the above
smooth principal-action defect, the endpoint displacement is O(h³)
after inverting S_z z₊=O(1/h), and the O(h²) final-momentum term cancels
its matching O(h²) initial one by endpoint smoothness. Equivalently
p₊−p₋=h∫₀¹ L_z dt and (p₊+p₋)/2=L_v(mid,v)+O(h²) by endpoint
variation of the straight-line integral. Both give a uniform O(h³)
residual for the regular Hamilton midpoint flow. Stepwise Grönwall
at the ACTUAL matched clocks gives O(s+h₀²) convergence of the whole
phase on any fixed compact regular time interval.

With true projected dual hinge areas from continuum-kasner-holonomy.md,
rotations →p_i p_j/t², boost sections →p_i(p_i−1)/t². The requisite
centered velocity difference is still a h-smooth endpoint map; its
linear coefficient is half the true matter-coupled acceleration
(variational second-order accuracy), and h_new−h_old=O(h_old²).
Consequently Rhat₀₀→(φ')²=k²/t², every orthonormal directional
Rhat_ii→0, with full anisotropic Weyl curvature retained. Approaching
t=T→0, use z_i=T^{p_i}X_i, φ=ψ+k log T, t=T u. The TRUE scalar
action rescales without a leftover singular factor (spatial volume T,
velocity 1/T, time measure T); the three gravitational half-slopes
carry σ_i=n⁻² T^{2p_i−2} exactly as in the vacuum derivation. Applying
the preceding compact analytic proof to the rescaled regular data
shows T²Rhat₀₀→k²/u² and T²Rhat_ii→0 on any 1≤u≤C provided
 nT^{1−p_min}→∞ and h₀/T→0. This proves existence of a tuned branch
near that interval, not propagation from fixed t=1 uniformly through
a singularity, and not a statement about general inhomogeneities.

### Independent finite-time solution detects a matter/geometry defect with the same coefficient

In the space-refined action s=0 but at a NONZERO time step, choose
Cayley half-increments a_i=δ p_i, K_i=(1+a_i)/(1−a_i), R=ΠK_i,
q_i→K_i q_i, h→Rh. With E=Σa_i a_j and d=Δφ, the EXACT slab equals
 (Π qbar_i)/h ·[−4E+(1+E/3)d²/2].
The 1+E/3 comes from integrating the full changing physical volume.
The true constraint is exactly d=2δ k/sqrt(1+δ² k²/6) with its
chosen sign. Scalar momentum is constant because Π qbar_i/h is
constant. In each scale-end derivative the differentiated prefactor
multiplies the zero constraint; the two remaining E derivatives match,
since (1+a_i)/K_i=1−a_i and ∂_{a_i}E=a_j+a_k. This explicitly solves
ALL original stationary equations in that mixed-resolution sector.
For small positive δ, R>1. Choose the proper-time origin so t→Rt.
The actually fitted metric exponents P_i=log K_i/log R and scalar
slope k_d=d/log R then satisfy
  ΣP_i=1,   1−Σ P_i²−k_d²=(δ²/3) J+O(δ⁴).
Indeed log K_i=2δp_i+2δ³p_i³/3+…, and the cubic/quartic symmetric
polynomial in the difference reduces identically to J. Thus the
strict (finite mesh) measured Einstein–scalar deficit has precisely
the SAME physical coefficient that makes the original adaptive strut
regular. The two diagnostics are independent: the one-time fit does
not by itself prove the finite-n or singular-approach theorem above.
Stock 2347682d checks both reductions of J and the directional Ricci
identities; the finite-action/regularity and GR limit joins are analytic.
