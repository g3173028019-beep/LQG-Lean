[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Explicit spin transport on the nonzero-mass flat-Barbero collar and exact Gauss-projected AL states

For the C=1 true Schwarzschild collar one need not rely merely on a qualitative flatness theorem or on small-loop Taylor coefficients. There is a smooth, single-valued quaternion spin frame for *every* point of the collar that computes every open transport. This gives exact equality of complete Gauss-projected graph heat states centered on the two opposite-time spatial connections.

## The frame and connection, including derivatives

Use s²+γ²u²=1, s>0 and the regular oriented coframe e=N dρ+r dN of the spherical collar. Write φ=atan2(γu,s), c=cos(φ/2), d=sin(φ/2). Equivalently c=√[(1+s)/2] and d=γu/(2c), giving a smooth single sign choice over the whole annulus and its two-pole charts. Define the global SU(2) matrix

    g(ρ,N)=c I−i d (N·σ).

In real quaternion notation g=(c,d N), |g|²=c²+d²=1. For any differentiable path let v=dN/dl, N·v=0, λ=dφ/dl. Then in the quaternion algebra

    2 g⁻¹ dg/dl = (0, λN+2cd v+(c²−d²−1) N×v).

This follows by multiplying (c,−dN) by (−dλ,cλN+2dv); no coordinate patch for angular directions is singular. On the actual C=1 slice the constraint data give u'=sk and s'=−γ²ku, hence dφ/dρ=γ(su'−us')=γk. With τ_v=−i v·σ/2 the displayed formula is precisely

    g⁻¹dg=τ_(γkN) dρ + τ_(γu dN+(s−1)N×dN)=A.

Thus the actual open holonomy in the right-ordered convention H'=H A(dot x) is g(p)⁻¹g(q), independently of the path. The formula solves the ordinary transport ODE directly and still holds along absolutely continuous segments; opposite transport conventions invert the corresponding words. Arbitrarily subdivided products telescope and closed paths give the identity SU(2) matrix, not just normalized trace one. The selected continuation is not a fictitious flat spacetime: m>0 and the spacetime tidal curvature is nonzero at that same slice.

## Equality of genuine quantum graph preparations, at every width

Take any finite oriented graph anywhere in this annulus, with arbitrary shared vertices, loops, edge lengths, and positive per-edge heat times t_e. With normalized SU(2) Haar factors and real (zero electric momentum) centers H_e, the usual product vector is ψ_H(h)=∏_e k_(t_e)(h_e⁻¹H_e), up to a center-independent normalization. A vertex gauge change of the centers H'_e=v_s(e)⁻¹ H_e v_t(e) is exactly the graph vertex-action unitary on this vector (or its inverse according to vertex convention): k_t is a class function. Consequently their compact vertex Gauss projections P_G ψ agree *as vectors*. These projections are nonzero because the real heat kernels are strictly positive. The result includes edges that leave and re-enter the sphere and has no large-spin, small-ħ or small-loop limit.

For each of the two time-reversed C=1 slices, H_e=g(p_s)⁻¹g(p_t) is a pure vertex gauge transform of the identity-centered graph data. Accordingly their normalized invariant heat vectors **coincide exactly for every finite graph and every positive choice of heat times** with the same real-center prescription. More generally the radial-gauge equivalence already proved for C constant ≠1 gives the same conclusion, although those common graph centers are not pure gauge. Position-only heat packets cannot both represent the different full gravitational phase-space states. The accompanying three-petal transverse-flux construction is genuinely different: it puts in the actual transported electric-frame directions and detects u even on C=1. This does not say that every flux-sensitive quantum state must share the same Wilson marginal.

**Native scope.** ALSchwarzschildFlatTransport verifies the full quaternion Maurer–Cartan derivative for an arbitrary sphere tangent and arbitrary radial increment, the true vacuum radial phase, concrete quaternion associativity/inverses and the endpoint-only/all-closed identities for arbitrarily long finite lists of points and all unit spin-frame assignments. The match to a smooth path's ODE and the Haar heat-state projection argument are analytic. No full LQG physical projector is identified with this finite vertex Gauss projector.
