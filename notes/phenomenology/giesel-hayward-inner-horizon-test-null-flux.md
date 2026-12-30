[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact incoming test-null-flux amplification at the physical Hayward inner horizon

This note strengthens the physical observable from giesel-hayward-mimetic-clock-inner-horizon.md, using the same actual nonbouncing class II∩III Hayward reconstructed vacuum of Giesel–Liu–Singh–Weigl, [arXiv:2405.03554v1](https://arxiv.org/html/2405.03554) §4.2 Eq.(80). There is a clean exact conserved test null stress that exhibits an invariant divergent outgoing-ray contraction in the regular metric at the finite affine outgoing inner horizon. We only study a test stress on the original fixed spacetime (not a new backreacted Hamiltonian, no nonlinear mass inflation or quantum particle creation claim). The same no-crossing matched homogeneous star can keep this ray permanently in vacuum, so the effect is not a pathology of the dust interior. A prescribed smooth incoming test matter flux is an additional diagnostic, not an assumption made by the original source.

## 1. Advanced null time and the exact test stress conservation law

Recall the physical ingoing clock PG metric of the Hayward vacuum,
    ds²=−f dt²+2G dt dr+dr²+r²dΩ²,
    G=√(1−f)>0,
    f=1−r_s r²/(r³+α²r_s).
The same model's future clock vector is u=∂t−G∂r with T=t. Let v be the standard advanced null time, related to the physical clock in this patch by
    v=t+∫^r dρ/(1+G(ρ)).
It is real and smooth at either ordinary horizon for finite clock time. In these coordinates the metric is exactly
    ds²=−f dv²+2dv dr+r²dΩ² .
Take l_a=−∂_a v, so l^a=−∂r is future ingoing radial null and affinely geodesic. Indeed a gradient null vector has `l^b∇_b l_a=1/2 ∇_a(l²)=0`. For any differentiable nonnegative test flux F(v), define
    T^test_ab = F(v)/(4π r²) l_a l_b .
This is an exact conserved stress on the fixed background: ∇_a[(F(v)/(4πr²)) l^a]=−r⁻²∂r[r² F(v)/(4πr²)]=0 by √(-g)=r² sinθ; together with l^a∇_a l_b=0 this gives ∇^a T^test_ab=0. Its total flux through a sphere has the normalization F(v). Therefore the test field is not an arbitrary assigned coordinate component with no conservation, and F(v) can be freely prescribed as incoming null-matter data.

The clock observer u measures
    T^test_ab u^a u^b = F(v)/[4πr²(1+G)²],
because dv(u)=1/(1+G). This is finite at the inner horizon for bounded F, and decays there if F(v)→0. The crossing outgoing ray probes a very different invariant contraction.

## 2. Exact outgoing-ray contraction and sharp affine singularity thresholds

As established previously, for r_s>(3√3/2)α there is a simple inner horizon r_-, with positive κ_-=−f'(r_-)/2, G−1=κ_-(r−r_-)+O((r−r_-)²). On the actual future outgoing trapped null ray, dr/dλ=−e for a constant e>0 (negative Killing energy in the trapped region), and r−r_-=e(λ_*−λ). Physical dt/dλ=e/(G−1). Along this ray the advanced time evolves as
    dv/dλ = e/(G−1)−e/(1+G)
            = 2e/(G²−1) = −2e/f .
Thus for s=λ_*−λ→0⁺,
    dv/dλ ∼ 1/(κ_- s),   v=−(1/κ_-)log s+O(1).
The additive constant depends on affine normalization and regular initial conditions but does not affect divergence criteria. The test-matter flux on the actual outgoing null tangent is
    T^test_ab k^a k^b = [F(v)/(4πr²)](dv/dλ)²
                      ∼ F(v)/(4π r_-² κ_-² s²) .
This scalar is measured with the crossing affinely normalized outgoing tangent, not a divergent coordinate component or a misidentified vacuum energy density. Its asymptotic follows directly in the original solution and persists when the metric is written in the regular outgoing EF extension at the inner horizon (k has finite nonzero tangent there).

For explicit positive polynomial incoming tails with F(v)∼A v^(−p), p>0, A>0, the invariant null contraction diverges as
    g(s)=T^test(k,k) ∼ C s^(-2) [log(1/s)]^(-p),
    C=A κ_-^(p−2)/(4πr_-²)>0 .
Its single affine integral ∫_s^{s_i} g(σ)dσ diverges for every finite p; indeed asymptotic C s^-1[log(1/s)]^-p follows by differentiation or a standard positive regularly varying estimate. The endpoint double integral, equivalently
    ∫₀^{s_i} σ g(σ)dσ,
converges exactly when p>1, since the substituted log variable gives ∫^∞ u^(−p)du. Thus the test stress may have a finite double-integral but cannot have a bounded continuous stress contraction or a finite single focusing-flux integral. This is a statement about the actual stress, not application of an Einstein focusing equation to a different effective gravitational theory.

For comparison a positive exponential tail F(v)∼A exp(−σ v), σ>0, has g(s) asymptotic to a positive constant times s^(σ/κ_-−2). To justify the exact asymptotic power including its multiplicative constant, use the smooth simple-root expansion in dv/dr=−2/f to integrate v=−κ_-^-1 log s+v₀+O(s); exponentiating gives a finite nonzero constant exp(−σ v₀). The invariant contraction is bounded precisely at σ≥2κ_-, its single integral finite precisely at σ>κ_-, and its double weighted integral finite for every σ>0. Borderline σ=κ_- produces a log divergence of the single integral; the bounded σ=2κ_- case has a positive finite limit. Compactly supported late-v flux is zero sufficiently close to the endpoint, so no automatic divergence is claimed if the actual incoming source is absent or decays fast enough.

These are sharp exact amplification criteria for prescribed conserved test-null-matter tails, in the actual regular Hayward metric of the effective theory. They show why finite static curvature and finite energy density in the infalling clock observers do not bound all physical crossing fluxes near its outgoing inner horizon. We do not assert the black hole's actual collapse generates a specific polynomial Price tail without solving its scattering problem, nor infer the fully backreacted geometry or a nonlinear mass-inflation theorem from this fixed-background diagnostic. Coupling this test stress to the full modified Hamiltonian and establishing the resulting dynamics remains a separate research task.

Proof status: stock GieselHaywardInnerHorizonTestFlux checks finite algebra of the characteristic energy, denominator, and elementary exponent comparison; the exact conserved null stress, affine amplification, and sharp asymptotic integration are analytical. No matter flux is added to the original solution itself.
