[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Schwarzschild: when off-sphere Wilson loops do read trapping, and when an entire spatial collar is blind

The project's existing spherical result compared the pullback of the real Barbero connection to one sphere. Passing to a **three-dimensional collar** changes the question. Generically, two contractible Wilson measurements which include a radial–tangential plaquette recover both future null expansions there. Nevertheless there exist genuine, nonzero-mass Schwarzschild black-hole and white-hole slices with the same spatial metric on an open collar and **the same Wilson traces of every loop in that collar**. For one particularly simple horizon-crossing family both spatial SU(2) connections are exactly flat. This is a distinction between the real spatial connection and spacetime curvature, not a failure of the Schwarzschild solution or a claim about arbitrary quantum states.

## Actual spherical ADM and Barbero fields, in a regular internal frame

Let proper radial distance be ρ, outward s=dr/dρ>0, normal derivative u=n_time(r), and K=(k,u/r,u/r) in the proper radial and two orthonormal tangential directions. We use K=(1/2)L_n q. The spatial metric is dρ²+r²dΩ²; the marked round area supplies r. Let N:S²→R³ be the internal radial unit vector, Jv=N×v for its tangent plane. The regular rotated-Cartesian coframe e=N dρ+r dN gives the torsion-free spin connection Γ=(s−1) N×dN directly from de+Γ×e=0. In convention τ_a=−i a·σ/2 the real Barbero connection is

    A=γ k N dρ + γu dN + (s−1) N×dN.

For context on these actual variables see [Bojowald and Świderski, *Spherically symmetric quantum geometry: Hamiltonian constraint*](https://arxiv.org/abs/gr-qc/0511108); all coefficients used below are derived in the displayed regular-frame convention. For unit-sphere tangent v the angular curvature is (C−1)N times the unit-sphere area form, C=s²+γ²u²; the radial–angular row is γ(u'−sk)v+(s'+γ²ku)Jv. Primes mean proper-radial derivative. The angular antisymmetrization of (s−1)N×dN supplies 2(s−1); dropping it would give a spurious flat-space signal.

Vacuum Codazzi gives u'=sk. The vacuum Hamiltonian and Misner–Sharp mass equations give s'−ku=m/r² and s²−u²=1−2m/r, with m constant on a vacuum collar. Indeed the scalar curvature is −4s'/r+2(1−s²)/r², and the DeWitt extrinsic term is 4ku/r+2u²/r². Thus at an oriented spatial orthonormal frame (outward,e1,e2=Je1) write

    X=F(e1,e2)=x N,                 x=(C−1)/r²,
    F(outward,e1)= y e2,            F(outward,e2)=−y e1,
    y=(s'+γ²ku)/r,                  C'=2sr y.

## A concrete closed-loop measurement that crosses the sphere

Calibrate the marked directions and the areal radius from the spatial geometry; do not prescribe extrinsic momentum. Transport the angular plaquette X on its sphere by a short tangent connector, shifting its base by ±η along e1. The angular planes are the actual tangent planes of that same round sphere. On the internal unit normal, D_(e1)N=(s e1−γu e2)/r. Since x is spherically constant,

    d1=F(outward,e1)·D_(e1)X=−xy γu/r,
    d2=F(outward,e2)·D_(e1)X=−xy s/r.

These are measured by genuine **connected normalized Wilson traces**, not by assuming access to components of an unframed connection. For normalized W=tr/2 use W(f g_trans)−W(f)W(g_trans), where f is the chosen radial–tangential plaquette and g the displaced angular one carried back to its base. In real quaternions this equals exactly minus the dot product of their vector parts. Take the difference between displacements +η and −η: multiplying by −2/(ε⁴η) and first taking plaquette size ε→0, then η→0, gives the indicated contraction. The order avoids any higher-jet model of a finite plaquette. Individual plaquette traces independently give |x|,|y| from their fourth-order terms.

Whenever x y≠0, s>0, γ≠0, the measured values determine s=r|d2|/|xy|, u=(s/γ)d1/d2, and hence

    θ_out=2(u+s)/r,      θ_in=2(u−s)/r,      m=r(1+u²−s²)/2.

These are the future null normals n_time±outward with mutual product −2. The signs distinguish a future versus past marginal or trapped sphere, without a tangential matter probe. For ordinary ingoing/outgoing spatially flat Painlevé–Gullstrand slices s=1,u=∓√(2m/r), y=−x/2 and x=γ²u²/r², so this positive result applies at every finite r>0 including the horizon. Purely in-sphere holonomies, by contrast, do not supply the mixed contractions. These are expansion readouts of a specified symmetry sphere, not a nonglobal definition of an event horizon.

## Exact vacuum counterfamily even for all collar loops and the whole spatial metric

Choose m>0, C₀>0 and restrict to an annulus about r=2m. Set

    u_±(r)=±sqrt[(C₀−1+2m/r)/(1+γ²)],
    s(r)=sqrt[(C₀+γ²(1−2m/r))/(1+γ²)],
    dρ=dr/s,                 k_±=du_±/dr.

The square roots are strictly positive on a neighborhood of the horizon. Both slices have exactly the same intrinsic metric. They obey u'=sk and s'−ku=m/r²: differentiation gives ku=−m/[(1+γ²)r²] and s'=γ²m/[(1+γ²)r²]. Their Barbero C equals C₀ throughout, so **all** mixed radial curvature F_(ρA) vanishes, not merely at one sphere. The normal u<0 solution is an actual ingoing Schwarzschild slice: in advanced Eddington–Finkelstein coordinates with f=1−2m/r take the radial unit tangent (dv/dρ,dr/dρ)=(1/(s−u),s) and its future unit normal (1/(s−u),u). They have norms +1,−1 and zero cross term by f=s²−u²; the denominator stays nonzero at the future horizon. Integrate dv/dρ along the prescribed r(ρ). Its angular K is u/r and Codazzi fixes its radial K as above. Exact time reversal produces the outgoing branch smooth at the past horizon (equivalently use retarded coordinates there). At r=2m one slice has θ_out=0, θ_in<0; the other has θ_in=0, θ_out>0. Just inside, one is future trapped, the other anti-trapped.

In radial parallel gauge A_ρ=0, the identity F_(ρA)=0 forces A_A independent of ρ. At one chosen sphere the two angular connections are gauge equivalent: a rotation about N aligns the two complex tangent coefficients s+iγu of equal modulus √C₀. Directly it aligns D_A N=s dN−γu JdN; no undetermined N component remains, since both A_A and the angular derivative of a fixed-angle rotation about N have zero N component after this gauge action. Extend over the collar in radial parallel gauge. All radial transports used are themselves rotations about N. Thus all based holonomies are conjugate and **all closed Wilson traces on the entire open collar coincide**, even if a path leaves the sphere repeatedly. Intrinsic metric measurements coincide as well, and the intertwiner preserves the radial internal area normal. This does not intertwine arbitrary tangential flux/triad insertions or probes with a fixed matter frame; indeed these can distinguish the signs.

Choosing C₀=1 is stronger: x=0 and y=0, so F_A=0, and on the simply connected collar I×S² both SU(2) connections are gauge equivalent to zero. Their every closed Wilson holonomy is exactly identity. At the same time spacetime is Schwarzschild with nonzero mass and nonzero Weyl curvature. Explicitly u²=2m/[(1+γ²)r], s²=1−2γ²m/[(1+γ²)r], k=−u/(2r), 2r s'=γ²u². No four-dimensional flatness is asserted. For C₀≠1 the angular curvature is nonzero, so the indistinguishability does *not* require a flat spatial connection. These local annuli suffice: no assertion about asymptotic ADM falloff at infinity, or behavior at the central singularity, is needed.

**Native vs analytic.** ALSchwarzschildWilsonCollar checks both full curvature rows in the regular coframe, the vacuum mass relation, the two independent staple contraction channels, the flat-connection nonzero-mass algebra, the actual Eddington–Finkelstein embedding norm rows and the null-expansion product. Gauge equivalence along a collar, the limiting Wilson reconstruction and smooth spacetime embedding argument are given explicitly above. The result concerns a known signed real γ and an oriented time convention.
