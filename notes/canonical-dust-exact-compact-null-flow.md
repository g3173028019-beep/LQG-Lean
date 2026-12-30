[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Compact propagating Brown null boundary: exact continuum spacetime and exact timelike initial data

**What changes relative to the all-fixed-jets result.** The limiting Einstein equations on an actual compact polarized two-Killing sector can be solved for a nonzero null dust beam at every positive orbit area. Its global existence as a *periodic metric* imposes a momentum condition absent in a local patch. The actual massive Brown dust constraints on an initial slice can be met exactly with the same nonzero beam momentum. This is a result for the continuum dynamics at the boundary of the square root, not a proof of unfiltered graph dynamics at nonzero time. No assumption about the full LQG physical Hilbert space is used.

**Fields.** Signature −+++, zero cosmological constant, Einstein equation Ric−Rg/2=κT with κ>0. The label x has period L and y,z have fixed torus periods. In the orthogonally transitive polarized subfamily fix the area R of a unit Killing orbit to be t>0 and use the conformal coordinate on the base:
    
    ds² = exp(2a)(−dt²+dx²) + t[exp(P)dy²+exp(−P)dz²].
    u = t−x,   T = [F(u)/t] du ⊗ du ,    F>0 periodic.

This is conserved null dust, not a null coordinate change of a vacuum solution. The gradient k=−grad u is affine, and √|g| (F/t)k is the conserved flux with components (F,F,0,0) in these coordinates. Direct substitution in the four-dimensional Einstein tensor gives exactly

    P_tt + P_t/t − P_xx = 0,
    a_t = t(P_t²+P_x²)/4 − 1/(4t) + κF(u),
    a_x = t P_t P_x/2 − κF(u).

The derivatives of the two right sides commute by the first equality and F_t+ F_x=0. Direct evaluation of all 16 Ricci components is included separately rather than relying just on propagation of two constraints. The signs can be tested in the vacuum homogeneous Kasner case P=r log t, which gives a=(r²−1)log(t)/4+const.

**The closed momentum budget.** A periodic a exists iff
     
    (t/2L) ∫ P_t P_x dx = κ average(F).
    
The left side is constant in area time by the wave equation and integration by parts. This rules out an everywhere positive single right-moving beam on a homogeneous or single standing-wave polarization on this torus. It does *not* rule out a beam with a wave carrying compensating momentum, two counterpropagating beams, or a nonperiodic geometry. It is crucial not to compare to a globally periodic vacuum with exactly the same nonzero-momentum P: the vacuum primitive has monodromy in that case.

Here are actual smooth periodic examples, not only a necessary condition. Pick k=2πm/L, m>0. Let
     
    P=r log(t/t0)+p(t)cos(kx)+b(t)sin(kx).
    
Each amplitude solves w''+w'/t+k²w=0 (a standard order-zero Bessel initial value problem) on (0,∞). Its weighted oriented Wronskian W=t(p'b−b'p) is constant, and the mean of t P_t P_x/2 is k W/4. At t0 set p=0,p'=δ≠0, b=η,b'=0; choose η=4κ mean(F)/(k t0 δ). One spatial quadrature and one time quadrature now give a real periodic smooth a at every t>0 (no claim of completeness at t=0). The solution tends smoothly on compact positive-area intervals to a standing wave when the beam amplitude tends to zero at fixed δ. A separately nonzero, arbitrarily small fixed beam is allowed.

If two different positive profiles F and G have equal means, the very same P works for both. Their base conformal factors differ by κ times a *periodic* primitive of F−G evaluated at t−x, up to one constant. Orbit area and polarization as functions of (t,x) coincide; the matter is nevertheless observable. Fix the orbit periods and hence R=t. Since (∇R)²=−exp(−2a), a source-sensitive scalar is
    
    R Ric(∇R,∇R) / [(∇R)²]² = κ F(t−x).
    
Thus F is recovered up to the arbitrary origin of the conjugate periodic area coordinate x; a constant profile and a nonconstant one are not isometric as marked G2 solutions. In both examples the Ricci scalar and Ricci-tensor-squared vanish identically; neither scalar alone detects the beam.

**Exact massive initial constraints and near-null proper clocks.** Fix t0, the above a(x),P(x),P_t(x), and choose 0<ε<1, v=√(1−ε²). Keep the spatial metric, initial lapse exp(a), zero shift, R_t=1 and a_x fixed. Change only the initial a_t from its null value by +κF(1/v−1). For n=exp(−a)∂_t and s=exp(−a)∂_x choose the future unit velocity U=(n+v s)/ε and proper density
    
    ρ = ε² F exp(−2a)/(v t0).
    
The covariant source on the slice is [F/(v t0)](dt−v dx)⊗(dt−v dx): T_tt=F/(v t0), T_tx=−F/t0. The momentum equation is EXACTLY unchanged on the entire torus; the scalar equation requires precisely the a_t increment just stated. Indeed the direct ADM constraint components are G_tt=a_t/t+1/(4t²)−(P_t²+P_x²)/4 and G_tx=a_x/t−P_tP_x/2. These two identities use only the initial lapse/spatial and extrinsic-curvature jets. One must *not* impose conformal base plus R=t simultaneously on the subsequent massive development; massive dust has nonzero trace.

In the original continuum Brown normalization, √q=t0 exp(a), E=T_nn=F exp(−2a)/(v t0). Thus the absolute gravitational scalar is F exp(−a)/v, the coordinate momentum magnitude |C_x|=F, and the positive rest Hamiltonian is h_ε=ε F exp(−a)/v. All three are densities relative to the marked torus coordinates. The integrated Brown energy tends to zero, while the flux profile is fixed and nonzero. The Gaussian energy tends to ∫ F exp(−a) d³x, not zero. The timelike Cauchy data converge at rate O(ε²) in each fixed smooth norm for these inputs. Periodic dust labels can be used as angular labels on the initial torus; a single globally exact velocity potential is not required for Brown dust.

For analytic F the local development also has a regular limit without dividing by the rest mass: write K=εU, σ=ρ/ε² so T=σ K⊗K. Evolve the Einstein equation in a fixed harmonic chart with ∇_K K=0 and div(σK)=0. The timelike *slices* stay spacelike at the limit, K^0 is bounded away from zero, and one may use the usual first-order Einstein reduction so no equation is solved by division by g(K,K). This is a locally noncharacteristic analytic Cauchy system with analytic dependence on ε²; propagation preserves g(K,K)=−ε² and the constraints. The limit agrees locally with the explicit null solution by uniqueness (up to the matched chart). It is only the *null* spacetime that was explicitly evolved for all t>0, not the entire massive family or any finite-mesh quantum Hamiltonian.

**Verification and scope.** The companion Python script computes Christoffels and Ricci directly and substitutes the equations; it also checks the two massive initial constraints before substitution. A small stock Lean leaf isolates the wave flux jet, periodic mean balance and dust mass-shell factors. These are not claims of end-to-end Lean GR evolution. This is the same continuum rest-density Hamiltonian of Brown and Kuchař (gr-qc/9409001), and a global continuum benchmark for the signed HLL cubic regulator (arXiv:2005.00883v3); it does not on its own transfer the original graph's all-fixed-jet convergence to finite time.
