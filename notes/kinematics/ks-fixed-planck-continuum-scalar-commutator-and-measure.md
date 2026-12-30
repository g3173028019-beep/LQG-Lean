[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Fixed-ℏ action of the *single* nonlinear vacuum scalar commutator on smooth continuum cylinders

The previous [fixed-ℏ result](ks-fixed-planck-shift-smooth-and-weak-polymer-limits.md) left open whether the half-density divergence in the single Hamiltonian commutator survives spatial refinement. It can actually diverge on a genuine smooth Minkowski slice, at a computable rate. A different smooth sampling density removes this term for **all** positive polarized configurations and all scalar lapses. What remains on every smooth cylinder functional is precisely the classical structure-vector action, at fixed ℏ. This is a renormalized sequence of finite-dimensional sampling habitats, *not* a nonzero weak operator on the counting Hilbert space, not an inductive-limit measure, and not separate continuum definitions of H[N] and H[M].

## Exact finite-site trace of the real scalar commutator

Use the exact local kinetic/periodic centered-curvature regulator and smooth cardinal KS electric basis of the linked construction. At spacing h=2π/n set r=log P₁, y=log P₂, z=log P₃, V=exp[(r+y+z)/2], F=exp[(3r−y−z)/2], g=D_h r, w=D_h(y−z). Then the actual gravitational potential is
  U_N=−(h/κ)∑ F[N(g²−w²)/4+(D_hN)g].
Put W=N D_hM−M D_hN and form, at each site,
  A=F g W,
  I=N D_h(F[Mg/2+D_hM])−M D_h(F[Ng/2+D_hN]),
  J=N D_h(F M w/2)−M D_h(F N w/2).
The coefficient B of the fixed-ℏ first-order commutator on electric labels is the one derived directly from both scalar operators, not an externally imposed diffeomorphism. Its three logarithmic velocities satisfy exactly
  V B₁/P₁=−A,       V B₂/P₂=A−I−J,       V B₃/P₃=A−I+J.
Derivation: the r,y,z Euler gradients of −κ U_N/h are respectively α_i F[N(g²−w²)/4+(D_hN)g] minus δ_i1 D_h(F[Ng/2+D_hN]), plus (δ_i2−δ_i3)D_h(F N w/2), with α=(3/2,−1/2,−1/2). Antisymmetrizing N,M and multiplying by the off-diagonal electric kinetic coefficient gives the displayed triple.

Write Δ_lm=N_l M_m−M_l N_m and C_l=∑_m (D_lm)² F_m Δ_lm, where the only nonzero D_lm are ±1/(2h) at the two neighbors. Since D_ll=0, the *diagonal* logarithmic derivatives of the three V-scaled velocities, doubled, are (−3A,−A+C,−A+C). In particular I has no own-site y or z derivative; J gets a contribution through w at neighboring sites with D_lm D_ml=−(D_lm)². Also ∂log V/∂r_i=1/2. Therefore the full flat-density trace is exactly
  div_flat B=∑_l(C_l−2A_l−I_l)/V_l.
This includes the derivatives of the structure vector itself and of the spatial gradients. Taking a continuum Lie derivative first and assigning a formal value δ(0) would give a different answer.

## An intrinsic positive sampling density and exact link cancellation

Use the nodal density ρ_n=∏_l [P₁l² V_l]⁻¹; here P₁ is the transverse Killing-orbit area and V is the local cell volume density. In the original KS counting norm sample a smooth envelope as I_s(√ρ_n Φ) with the same s=ℏκλ as before and a compact cutoff equal to one near the data. This is not a change to the background exponentials, the Hamiltonian regulator or the genuine KS operators. Dividing their action by the same positive prefactor converts the flat half-divergence into ½ div_ρ B. The exponents of P₁,P₂,P₃ are −5/2,−1/2,−1/2. Direct substitution gives exactly
  div_ρ B=∑_l(C_l−A_l/2)/V_l.
Pair the two orientations of each neighbor edge, writing Δ_l=Δ_{l,l+1} and u_l=F_l/V_l. Because **F_l V_l=P₁l²**, this is precisely
  ∑_l Δ_l/(4h²) [ (P₁,l+1²−P₁,l²)/(V_l V_{l+1}) − h(u_l g_l+u_{l+1}g_{l+1}) ].
The bracket is O(h³), by symmetric expansion about the midpoint and (P₁²)′=2P₁²(log P₁)′, for every smooth periodic profile bounded away from degeneracy. Each Δ_l=O(h), with O(h⁻¹) links. Hence div_ρ B=O(h)→0. If P₁ is spatially constant the cancellation is **exact at every n and for arbitrary N,M**.

The velocities above converge uniformly with O(h²) truncation to B₁=−S P₁′, B_j=−(S P_j)′ (j=2,3), S=(F/V)(NM′−MN′)=a⁻²(NM′−MN′). For a smooth cylinder Φ[P]=φ(∫ξ_{αi}P_i dx; α=1,…,k), use the periodic nodal Riemann-sum arguments; summing ∂_{P_il}Φ_n B_il converges to the derivative of Φ along this continuum vector. Thus, at fixed ℏ>0, taking λ→0 per lattice and then h→0, the single commutator [H_N,H_M]/(iℏ) in this renormalized sampling converges pointwise at smooth positive geometry to
  iℏ dΦ_P[−L_S P].
Precisely, at finite n use the already established smooth-sampling/differential action, divide by √ρ_n evaluated at the data, then refine. The commutator is evaluated on the same embedded reduced electric configurations that enter the two original scalar operators. The conclusion holds for general positive smooth polarized initial data off the scalar and spatial constraints. This is not norm convergence on one continuum Hilbert space; ρ_n is not asserted projectively consistent and individual scalar constraints need not converge. No full-3+1 gauge averaging is assumed.

## An actual vacuum on which naive smooth sampling fails

The exact trace identity and smooth velocity limit give
  h div_flat B=−½∫ S(5r′+y′+z′)dx+O(h²);
the integrated S′ term vanishes by periodicity. The coefficient is not identically zero. On the genuine compact Minkowski Cauchy graph T=(3/5)sin x, P=(1,b,b) with b=√(1−9cos²x/25). Take N=1 and M=log b. Then S=b⁻²(log b)′ and
  div_flat B=−81π/(1280 h)+O(h).
Indeed ∫ b⁻²[(log b)′]² dx = 4a⁴∫₀^∞ t²/(t²+1−a²)³ dt = π a⁴/[4(1−a²)^{3/2}]=81π/1280, with a=3/5 and t=tan x in one quadrant. The same data have div_ρ B=0 **even before spatial refinement**. On an envelope locally equal to one the unweighted commutator thus has a genuine fixed-ℏ 1/h contact divergence, where the density-adjusted commutator has none. This comparison does not imply a physical scalar anomaly in gauge-invariant amplitudes.

## How much choice is left?

Among universal positive product weights ∏ P_{il}^{α_i}, the three exponents above are forced: take one varying r_i at a time and N=1,M=r_i; ∫(F/V)(r_i′)²>0. More generally use ∏ exp[G(r,y,z)] with a smooth arbitrary one-site G. Invariance of the leading integrated trace for all smooth data and lapses requires and suffices that
  ∇[(∂_y+∂_z−1)G−(5r+y+z)/2]=0.
Indeed B·∂G contributes −∫S(∂G·(r′,y′,z′))+∫S(∂_yG+∂_zG)′. The linear span of NM′−MN′ contains every smooth periodic weight: all zero-mean ones follow from N=1, and a nonzero constant from the sine/cosine pair. The general solution is the preceding logarithmic weight plus a constant and
  exp[(y+z)/2] U(r,(y−z)/2)
for any smooth U. This is exactly a spatial weight-one density, since √(P₂P₃) is a one-density along x, and the transverse area and P₂/P₃ are scalars. Its integral is invariant under the generated spatial flow. Thus the remaining ambiguity has a physical characterization; it is not an arbitrary counterterm fitted to the Minkowski example.

**Verification.** The attached native leaf checks the finite electric velocities' diagonal trace, weighted cancellation, actual paired-neighbor algebra, and weight-one Lie derivative identities. The continuum estimates, canonical/sampling interpretation and classification are analytical; no continuum measure existence or solution of the full quantum constraints is claimed.