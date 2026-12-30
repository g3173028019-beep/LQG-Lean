[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A finite equatorial real holonomy gives the signed Kerr angular momentum

The derivative D_X^A n of the electric normal, including all previous optical traces, discards the rotation of a tangent frame *about* n. That missing component measures the boost connection of the normal bundle. At a Kerr bifurcation sphere D_X^A n is identically zero for both signs of angular momentum. Yet a **single finite equatorial** Barbero holonomy with an oriented electric frame, plus the area, recovers the signed Kerr angular momentum. No radial neighbor, late-time fit or value of Ω_H is supplied. The finite readout has a definite aliasing condition.

## Intrinsic differential geometry and gauge

Use the previous K=+½ Lie_ν q convention and positive triad. For outward spatial normal s and internal n=e(s), choose oriented orthonormal surface tangent fields t₁,t₂, identified with their internal images, t₁×t₂=n. They only need be defined patchwise. Write ϖ(X)=q(t₂,∇ˢ_X t₁) for the **intrinsic** two-dimensional Levi–Civita spin connection, from the surface dyad and two-metric alone. The flux/triad fixes spatial tangent alignment; an isolated unmarked Wilson trace is not the measurement below. Consider

    b_A(X) = t₂·D_X^A t₁ − ϖ(X).

For the torsion-free real connection Γ̃+γK̃, this is γ K̃(X,s). Indeed ∇^Σ_X t₁ and ∇ˢ_X t₁ have the same t₂ component, while t₂·(K̃(X)×t₁)=K̃(X)·n. Both spin terms acquire the same derivative if the local dyad rotates; b_A is therefore a global one-form, not the spin connection of a non-existent global dyad on S². For ℓ=ν+s, k=(ν−s)/2, ℓ·k=−1, the normal-bundle connection ω_X=−k·∇_X ℓ equals K̃(X,s). A normal boost ℓ↦e^fℓ changes ω by df. Thus −∫_S ω(φ)dS/(8πG) is independent of the boost for divergence-free tangent φ on a closed surface. On a vacuum axisymmetric isolated horizon it is the oriented angular momentum for the marked period-2π generator φ ([Ashtekar–Beetle–Lewandowski](https://arxiv.org/abs/gr-qc/0103026)). For an arbitrary screen or matter system it is the corresponding **geometric surface term**; a total rotational Hamiltonian may have further field contributions.

There is a complementary Holst–Dirac correction. In the on-Cartan-shell Bojowald–Das convention A_h=Γ̃+γK̃+g e×j, g=γκ/4. Then b_A(X)=γω_X+g j·(n×X). The pre-half-density correction proportional to j⁰ e(X) is tangent and drops out. Thus metric optical traces require *normal* axial spin density, whereas normal-bundle angular momentum requires *tangential* axial spin density. On the previous lawful homogeneous polarized Einstein–Dirac slice take a coordinate ball of radius r with j=j e_z, uniform K=Hq and rotational φ=e_z×x. Its geometric angular momentum vanishes, yet dropping the axial term gives

    J_blind−J_geom = −(κ/(32πG))∫_S (φ×j)·n dS
                   = −(1/2) j (4πr³/3).

The equality uses (φ×j)·n=jr sin²θ, κ=8πG. It is the negative of the integrated uniform spin-½ polarization in this normalization, not a universal formula for total spin of an enclosed region; for variable j the surface integral also receives the curl-current term by Stokes/divergence.

## Actual nonlinear rotating vacuum solution, signs, and the horizon integral

Take subextreme Kerr 0<|a|<M, with M a length and the sign of φ=∂_ϕ fixed relative to an oriented asymptotic frame. On a Boyer–Lindquist t slice put

    Σ=r²+a²cos²θ,  Δ=r²−2Mr+a²,  𝒜=(r²+a²)²−a²Δ sin²θ,
    N=√(ΔΣ/𝒜), β^ϕ=−2Mar/𝒜, q_ϕϕ=𝒜 sin²θ/Σ, sʳ=√(Δ/Σ).

These are the actual metric, shift and lapse, not freely fitted connection data; compare e.g. [Kerr line element and ZAMO lapse, Eqs. (11)–(16)](https://academic.oup.com/mnras/article-pdf/462/1/565/18469405/stw1565.pdf). Stationarity with this K sign gives K_{rϕ}=−q_ϕϕ ∂_rβ^ϕ/(2N), hence

    ω_ϕ = −Ma (r∂_r𝒜−𝒜) sin²θ /(√𝒜 Σ²).

No divergent lapse or time-normal component survives this contraction. Evaluate at r=r₊, with R=r², b=a², B=R+b=2Mr, u=cosθ. The actual area element is B sinθ dθ dϕ. Since rΔ′=R−b at this root, r∂_r𝒜−𝒜=3R²+bR+b(R−b)u². The gravitational surface charge is Ma/(4G) times the integral from −1 to +1 of

    (1−u²)[3R²+bR+b(R−b)u²]/(R+bu²)².

An exact primitive is F(u)=u[3R+b+(b−R)u²]/(R+b u²). Its endpoint values are −2 and +2; hence J=Ma/G. This is a check against the physical rotation charge independent of the readout construction.

## One finite tangent-frame holonomy, not a shrinking arc

Approach the bifurcation sphere on the stationary t=constant exterior slice (or its smooth doubled extension). Its spatial shape tensor is S_AB=½sʳ∂_r q_AB→0. Its tangent K_AB vanishes too: the only potentially nonzero entry K_θϕ is proportional to ∂_θ β^ϕ/N=O(√Δ). The induced metric and all the normal derivatives W_X=e⁻¹D_X^A n therefore coincide for a and −a, even pointwise (W=0). Opposite spins are compared with the same marked rotation generator, not by reflecting the identifying frame. These optical data alone cannot distinguish them.

Since W=0, the tangential connection preserves n **along every horizon curve**. Its adjoint parallel transport lies in SO(2) between tangent planes, as does the intrinsic Levi–Civita transport. For an entire equatorial orbit read their relative signed rotation by both cosine and sine with the electric dyad and n. Choose inverse transport order so that the calibrated phase is exp(+i∮ b_A). The two real rotations commute; no nonabelian path-order approximation occurs. In fact intrinsic tangent transport around the equator is the identity in SO(2), as follows by reflection/equatorial geodesicity, but the prescription does not need a choice of spin lift.

Exactly at the equator let x=a/r₊, so |x|<1. The connection integral above gives

    ω_ϕ(eq)=−x(3+x²)/2,
    phase_eq=exp[−iπγ x(3+x²)],
    A_H=4π(r₊²+a²),                  J=A_H x/(8πG).

The cubic has derivative 3(1+x²), and maps (−1,1) to (−4,4). A single **closed** equatorial phase is globally injective for 4|γ|<1 (also at equality on the open subextreme domain). At γ=19/80 it leaves 0.05π before the phase branch cut even in the extremal limit. On the calibrated branch an angular error δφ gives |δx|≤|δφ|/(3π|γ|). Explicitly x=2 sinh[asinh(−ω_ϕ(eq))/3]. If 4|γ|>1 there are genuinely distinct signed x with equal phase. One marked fraction f of the same equator, compared at both endpoints to intrinsic transport in the chosen stationary slice, repairs the wrap when 4|fγ|<1. Alternatively an entire continuous family of closed latitudes fixes the phase lift from a pole where ω_ϕ=0; this is insensitive to exact normal boosts. Measuring only an ordinary unmarked SU(2) character would throw away orientation, so this is not a sign determination from a Wilson trace alone.

This exact finite construction is a smooth classical Kerr-sector result. Its finite group transport and marked electric contractions have the usual localized AL/KS packet realization; it does not assert a normalizable eigenstate of simultaneously sharp continuum Kerr data, or that one equator suffices for arbitrary distorted horizons. KSHorizonTwist checks oriented 3-vector contractions, the actual horizon shift reduction, the Kerr primitive numerator and boundaries, the cubic difference/conditioning identity, area-to-charge conversion and uniform-spin contraction. The continuum metric, calculus, limiting surface and angular integrations are analytic as labeled.
