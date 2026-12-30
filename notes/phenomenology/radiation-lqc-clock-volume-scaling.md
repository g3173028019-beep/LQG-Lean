[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Nonperturbative scaled physical clock evolution and volume distribution in the original radiation LQC

This continues the original quantum model of Pawłowski–Pierini–Wilson-Ewing [arXiv:1404.4036](https://arxiv.org/html/1404.4036), Phys.Rev.D90.123538, Eqs.34–36, rather than replacing its difference operator by an effective trajectory. The earlier notes radiation-lqc-flux-spectrum.md, radiation-lqc-weyl-density.md and radiation-lqc-soft-site-density.md proved the actual positive Jacobi Hamiltonian's unique self-adjoint evolution, spectral measure and soft-site half-Cauchy scaling. We now prove an entire **physical volume probability distribution under true positive-frequency evolution**, starting at the actual normalized minimum-volume site in each positive semilattice, as its offset tends to zero. The exact limiting continuum system is a half-line with a boundary atom of mass one. It is not the usual Dirichlet or Neumann Wheeler–DeWitt endpoint. The scaled limiting volume law has infinite first and higher volume moments at every nonzero scaled clock time. This is a deep-quantum family of initial states, not a claim about regular semiclassical wave packets.

## Actual quantum clock and volume normalization

Write H_ε=Θ_ε/κ₀ with the original fixed positive κ₀. The positive semilattice ν_n=ε+4n, d_n=ν_n^(1/3), w_n=d_n^-2, c_n=(ν_n+2)^(2/3), r_n=c_n^-1 has the weighted variables u=dψ. For ε<2 its true lower penalty vanishes, and the regular generalized eigenvector at energy ζ² is defined exactly by
    u₀=1, p_-1=0,
    p_n=p_(n−1)−ζ²w_n u_n, u_(n+1)=u_n+r_n p_n.
Let Λ=w₀=ε^-2/3. At the physical radiation clock difference A_γ−A_γ0=Λ t/√κ₀ choose the original state
    ψ_ε(t)=exp(i Λ t √H_ε) δ₀.
Changing the global sign of physical frequency conjugates it and does not affect probabilities. Its volume observable on that physical slice is diagonal V_n=α_V ν_n, with α_V the original positive volume normalization.

Let x₁=0, x_n=Λ^-1 Σ_(j=1)^(n−1) w_j for n≥1, and cell I_n=[x_n,x_(n+1)). These cells partition [0,∞), because Σw_n diverges. Define an exact isometry J_ε from the original gravitational ℓ² into the common Hilbert space K=C⊕L²(0,∞) by
    (J_ε ψ)_atom=ψ₀, (J_ε ψ)(x)=√Λ d_n ψ_n on I_n.
Indeed |I_n|=w_n/Λ, so the tail norm is Σ_(n≥1)|ψ_n|². The atom represents the true smallest positive-volume site, not the removed ν=0 site. The earlier uniform Weyl estimate proves that the spectral law η_ε of Y=Λ√H_ε at δ₀ converges weakly and tightly to η(dy)=2dy/[π(1+y²)], y≥0.

## 1. True regular eigenfunction scaling

For ζ=y/Λ put q_n=Λ p_n. At the first site q₀=−y² and u₁=1−r₀y²/Λ, exactly. In the tail,
    q_n=q_(n−1)−a_n y² u_n, u_(n+1)=u_n+h_n q_n,
    a_n=w_n/Λ, h_n=r_n/Λ.
The corresponding matrix on (u_n,q_(n−1)) is 
    M_n=[[1−y²h_n a_n,h_n],[-y² a_n,1]].
Fix 0<a≤y≤b<∞. Compare it with exp(a_n A_y), where A_y=[[0,1],[-y²,0]]. Their difference is bounded by C_(a,b)(|r_n−w_n|/Λ+w_n²/Λ²), uniformly for n≥1 and all sufficiently small ε. The uniform tail sums Σ|r_n−w_n| and Σw_n² are finite. Since exp(x A_y) is uniformly bounded and invertible for all real x and y∈[a,b], conjugating each error by the exact accumulated propagator gives a product of identity plus summable perturbations, whose distance from the identity is O_(a,b)(Λ^-1), uniformly over all n. The actual initial vector (1−r₀y²/Λ,−y²) converges uniformly to (1,−y²). Hence, uniformly over all n and y∈[a,b],
    u_n(y/Λ)=Φ_y(x_n)+O_(a,b)(Λ^-1),  Φ_y(x)=cos(yx)−y sin(yx).
The maximal cell width is O(Λ^-1). This is true uniform regular-eigenfunction convergence on every compact strictly positive scaled spectral band, not first taking a fixed lattice-site limit. The sine coefficient is produced by the heavy original first site and cannot be replaced by an ordinary reflecting Neumann wall.

## 2. Exact self-adjoint limiting string and normalized spectral transform

Define the positive closed quadratic form Q(a,f)=∫|f'|² on K with domain f∈H¹(0,∞), a=f(0). It is closed because the trace is continuous in the H¹ norm, and it is dense in K: smooth tails away from zero approximate any L² function, while arbitrarily narrow smooth boundary peaks can independently approximate the atom in the Hilbert norm (no bounded-energy requirement for density). Its operator L has domain f∈H², a=f(0) and acts as
    L(a,f)=(-f'(0),-f'').
Integration by parts proves this action, including the sign of the actual dynamic boundary condition. Conversely a form-domain element in the operator domain has distributional f''∈L² by compact-tail tests, hence f∈H², and trace testing independently identifies the first component. Thus eigenprofiles at positive y² have f'(0)=−y² f(0), precisely Φ_y with atom one. L is nonnegative self-adjoint by the closed-form construction. For ζ in the upper half-plane with ζ² nonreal, the resolvent applied to e₀=(1,0) is
    (L−ζ²)^-1 e₀=−(1,e^(iζx))/(ζ²+iζ),
because the tail solution decays and its first component fixes the forcing. This also holds at ζ=iκ, κ>0. The scalar Weyl function m(z)=−1/(ζ²+iζ) gives the probability measure η above by Stone inversion; there is no atom at zero (limit y→0 of y²m(−y²)=0), and no negative spectrum by positivity. Alternatively the explicit normalized measure integrated against (y²−z)^-1 directly gives m(z), proving the whole law without an omitted singular term.

The vector e₀ is cyclic. If (a,f) is orthogonal to all of its resolvents then the formula at ζ=iκ yields conjugate(a)+∫conjugate(f(x))e^(-κx)dx=0 for all κ>0. Cauchy–Schwarz and κ→∞ imply a=0. Uniqueness of the Laplace transform of an L² function now implies f=0, as follows by multiplying by e^(-x) to define an L¹ function and analytic continuation to the ordinary Fourier transform. Thus the spectral theorem identifies K unitarily with L²(η), with e₀ mapped to 1. Its inverse kernel is exactly (1,Φ_y(x)). A direct verification avoids a hidden generalized-eigenfunction normalization: for x≥0,
    ∫ Φ_y(x)/(y²−ζ²) η(dy)=−e^(iζx)/(ζ²+iζ).
To see this, use 1/[(1+y²)(y²−ζ²)]=(1/(1+ζ²))[1/(y²−ζ²)−1/(y²+1)] and the Fourier cosine integrals (π i/2ζ)e^(iζx), (π/2)e^(-x) respectively. Their negative x derivatives give the sine integrals for the y sin term, canceling the e^(-x) contributions exactly. The integral is absolutely convergent as a whole; x=0 follows directly from the cosine integrals. The exceptional ζ=i follows by continuity. Pair against compact-tail test vectors and use cyclicity of the resolvent kernels in L²(η) to obtain the stated transform on their dense span. In particular any bounded spectral cutoff times the clock phase gives its Hilbert inverse as the ordinary compact-band integral, with its precise L²(η) norm.

## 3. Strong norm limit of actual physical relational volume wave functions

By the actual cyclic Jacobi spectral theorem, the original normalized polynomials representing δ_n at δ₀ are P_n(ζ²)=(d₀/d_n)u_n(ζ), with P₀=1; this follows directly from the published recurrence and uniqueness with the first-site normalization. For any continuous compactly supported cutoff χ(y) on a strictly positive band, define ψ_ε^χ=χ(Λ√H_ε)ψ_ε(t). Then
    (J_εψ_ε^χ)_atom=∫χ(y)e^(ity)η_ε(dy),
    (J_εψ_ε^χ)(x∈I_n)=∫χ(y)e^(ity)u_n(y/Λ)η_ε(dy).
The exact cancellation √Λ d₀=1 is essential here. The eigenfunction estimate, compact-band continuity and weak measure convergence show convergence locally uniformly in x (and at the atom) to (∫χe^(ity)dη,∫χ e^(ity)Φ_y dη). This also gives weak convergence in K because the norms are bounded and compact-tail test functions are dense. The limiting K norm squared is exactly ∫|χ|²dη by the just-proved spectral transform, while the actual norms squared are ∫|χ|²dη_ε and converge to it. Weak convergence plus convergence of norms yields strong K convergence for each cutoff. Finally remove χ, choosing 0≤χ≤1, supported away from zero and infinity with η probability outside χ arbitrarily small. The original and limiting squared cutoff errors equal ∫(1−χ)² dη_ε and η respectively; those converge by weak convergence. The resulting full statement, at every finite fixed scaled t, is
    J_ε exp(i Λ t√H_ε)δ₀ → exp(it√L)e₀ strongly in K.
This is a norm theorem for the actual true radiation-clock positive-frequency dynamics, not merely convergence of an eigenvalue spectrum or a finite-grid simulation.

The source's true volume V becomes V/Λ³. Integral comparison on the uniform ε-tail gives x_n=(3/4)ν_n^(1/3)/Λ+O(Λ^-1), uniformly in n≥1; likewise within a cell, because its maximal width is O(Λ^-1). Consequently the probability law of the exact relational volume V/Λ³ converges weakly to the pushforward of the measure
    |a(t)|² δ₀ + |f(x,t)|² dx
by x↦α_V(4x/3)³, where (a(t),f(t))=exp(it√L)e₀. The original volume at the atom tends to zero in that scaling. To justify the pushforward, bounded continuous test functions converge uniformly on compact x sets, strong norm convergence implies convergence of squared moduli in L¹, and the limiting tail is tight. All statements concern the true physical Hilbert spaces of the published original operator at specified clock slices.

## 4. Explicit continuum wave and unexpected high-volume tail

The limiting atom amplitude is a(t)=∫e^(ity)η(dy). For t≥0, its real part is e^(-t). The bulk profile f(x,t) is the spectral transform of e^(ity), distributionally, or pointwise via the following Fourier integrals away from the front x=t. The cosine transform ∫cos(ay)η(dy)=e^(-|a|) and its derivative show exactly, almost everywhere,
    Re f(x,t)=e^(-(t−x)) for 0<x<t, and 0 for x>t.
The positive-frequency evolution contains a different imaginary part. Set G(a)=(2/π)∫₀∞sin(ay)/(1+y²)dy, an odd continuous function; for a≠0 its derivative is the convergent oscillatory cosine integral of 2y/[π(1+y²)]. For x>t>0,
    Im f(x,t)=[G(x+t)+G'(x+t)−G(x−t)−G'(x−t)]/2.
This expression follows directly from the product-to-sum identities in Φ_y(x)e^(ity). For justification, truncate the spectral band and use the Hilbert spectral inverse; outside the front the improper integrals converge by Dirichlet estimates and agree almost everywhere with the L² limit. No pointwise assertion at x=t is needed.

By repeated integration by parts on the actual rational integrands, whose necessary derivatives are integrable on [0,∞), one has for a→+∞
    G(a)=(2/π)(a^-1+O(a^-3)),
    G'(a)=(2/π)(−a^-2+O(a^-3)).
Thus the true positive-frequency bulk profile has for fixed t>0,
    f(x,t)=−(2it/π)x^-2+O_t(x^-3), x→∞.
The sign is conjugated for negative t. Its limiting geometric distribution therefore has tail density |f|²=(4t²/π²)x^-4+O_t(x^-5). In particular there is nonzero probability beyond any finite scaled physical volume at each nonzero t. This is not a classical causal-violation claim: the state was projected onto a one-sign, square-root clock Hamiltonian and it is a highly quantum minimum-site preparation. The real cosine-propagated part itself has the finite front just shown.

The limiting expectation of [α_V(4x/3)³]^p is finite for 0<p<1 and infinite for p≥1 at every fixed t≠0, by the proven tail and local L² norm. For t=0 the limiting measure is the atom. Weak convergence of the actual scaled volume laws and application to bounded continuous truncations of the nonnegative volume power gives rigorously
    liminf_(ε→0⁺) <ψ_ε(t),(V/Λ³)^p ψ_ε(t)> = +∞ when p≥1 and t≠0.
The expression is an extended expectation, so this statement does not require each individual ε volume moment to be finite. Conversely weak convergence alone does not prove convergence of the finite p<1 moments; no such claim is made. It also does not show every standard-offset physical wave packet has divergent moments or spoil established semiclassical radiation bounce phenomenology. This is an exact nonuniform limit for a concrete original physical quantum state family, with the volume itself measured and not merely a kinematic coefficient.

## Status

The accompanying Lean leaf RadiationLQCClockVolumeScaling verifies finite exact algebra from the actual rescaled transfer, determinant and dynamic boundary resolvent identities; it is not a Lean proof of the closed-form spectral theorem, norm limit, or tails. Those are analytic results above, based on the already established true original operator and Weyl measure. No full build or numerical fit is required. No source paper refutation asserted.
