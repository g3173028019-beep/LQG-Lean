[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Soft physical clock packets and the original volume lattice: a Robin scaling limit

This is a simultaneous threshold, large-volume and (for finite nonzero Robin parameter) extension limit of **the original densitized mLQC-I operator** Hβ=Θβ/(12πG), on the positive 4n volume tape, γ>0 fixed. It is not replacing the microscopic operator by a half-line ansatz. Standard self-adjoint convention on the emergent half-line is ψ′(0+)=qψ(0+). The finite positive soft-energy states resolve all finite q, the Neumann and Dirichlet cases, and, on the side q<0, the physical shape of the newborn *negative gravitational*, not positive-frequency, mode.

## Original-to-half-line embeddings; the exact sign and scale
Let w=π/2, p=1/γ, Lₙ=log(4pn), K↓0. Take xₙ=K Lₙ, dₙ=K log(1+1/n). Isometrically embed each tape amplitude aₙ as the constant aₙ/√dₙ on [xₙ,xₙ₊₁), zero on the rest of the real line; call the embedding I_K. x₁ can approach zero from either side. On positive spectrum define D_Kh(k)=K⁻¹ᐟ²h(k/K), h∈L²(dξ) on (0,∞), and Jβ the true inverse Stone transform from [the original tape calibration](tr-laguerre-liouville.md). For β_K approaching vertical choose its representative with sinβ_K→+1, and require
```
                   cot β_K/(wK) → q ∈ ℝ.
```
Exactly vertical gives q=0. For any fixed nonvertical β the limit is Dirichlet, with harmless channel sign sgn(cosβ), including sinβ=0. More generally |cotβ_K|/K→∞ gives Dirichlet if the representatives have eventually stable sign of cosβ_K (or remove that overall sign).

For fixed s∈ℝ evolve the original soft positive states to dimensionless scalar clock τ=s/K. In the physical spectral variable this just replaces h(ξ) by h_s(ξ)=e^(isξ)h(ξ). The result, **strongly in L²(ℝ,dX)**, is
```
 I_K Jβ_K D_K h_s → 1_{X>0} V_q h_s,      where
 V_q h(X) = √(2/π) ∫₀∞ h(ξ) [ξ cos(ξX)+q sin(ξX)]/√(ξ²+q²) dξ .
```
The limits at q=0 and at either Dirichlet sign are cosine and signed sine, respectively. The integral for general h means the L² extension. In particular the limit law of a bounded **actual volume measurement**, on the original labels X=K log(|ν|/γ), is |V_q h_s|²dX for normalized h. Thus, for example, probabilities between any two fixed rescaled endpoints converge. This does not imply control of unbounded powers of the original volume.

## Why the actual rows give this transform
On real k>0 the calibrated mode is √(2k/sinhπk) Re[(T/|T|)bₙ(ik)]. Writing t=tanh(wk), D=(sin²β t²+cos²β)¹ᐟ² gives T/|T|=−(sinβ t+i cosβ)/D. The generating function for bₙ has one GR singularity and two square-root wall singularities; see [the sign, branch and exponent audit](tr-volume-domain-escape.md). On compact order sets ν=ik, 0≤k≤k₀, **including the origin**, or 0≤ν≤δ<1/2, it gives
```
 bₙ(ν)=− (4p)^(−ν) Γ(n−ν)/[√n Γ(1−ν) Γ(n)] + O(n⁻¹),
 Γ(n−ν)/Γ(n)=n^(−ν)(1+O(n⁻¹)) .
```
Indeed after subtracting the explicit GR term the two square-root wall cuts produce O(n⁻¹) in bₙ uniformly in these order sets. At z=1 one gains a full power over the primary singularity, so the subtracted remainder there is smaller. The continuation uses Re P>0, principal real-positive root and real arsinh there. There is no division by T at a complex order: T/|T| is used on k>0 only, has modulus 1 independent of β, and leaves the remainder bound uniform even for β_K→π/2.

Take h smooth, compactly supported away from ξ=0. For X∈[a,b]⊂(0,∞), n with X∈[xₙ,xₙ₊₁) tends to infinity exponentially uniformly in K, n log(1+1/n)→1 and |KξLₙ−ξX|≤|ξ|K/n. At k=Kξ, t/(wK)→ξ, 1/Γ(1−ik)→1 and √(2k/sinhπk)→√(2/π), uniformly on that band. The normalized real quadratures tend to ξ/√(ξ²+q²) and q/√(ξ²+q²). The negative sign in T cancels the negative GR coefficient; Re[(a+ib)e^(−iξX)]=a cos(ξX)+b sin(ξX). The normalized wall remainder in the cell amplitude is O(n⁻¹ᐟ²) after dk, D_K and √dₙ are accounted for. These estimates give local uniform convergence, hence local L², on X>0.

For the global norm and range, let g be the inverse unitary Dirichlet sine transform of h/√(ξ²+q²). Then V_qh=g′+qg. Since g(0)=0 one has ∥g′+qg∥²=∥g′∥²+q²∥g∥²=∥h∥². If v is perpendicular to all these outputs it obeys −v′+qv=0 on (0,∞) in distributions: the admissible g are dense in H¹₀ there by smooth compact spectral cutoff away from zero, and include approximations to every compactly supported spatial test. Conversely an L² solution is perpendicular by integration by parts. Thus the only orthogonal direction, present iff q<0, is
```
                   B_q(X)=√(−2q)e^(qX),  X>0 .
```
For the Dirichlet endpoint use ordinary sine Plancherel directly. Local convergence on fixed positive intervals, the original isometry, and ∥V_qh∥=∥h∥ imply global strong convergence, including absence of norm leaking into a shrinking boundary layer. Extend by density to every h. The continuum cells become small even at the first cell (d₁=K log 2); the pushforward of the measured site and the step-function position laws therefore have the same weak limit. L² amplitude convergence in particular makes the embedded densities converge in L¹.

## The negative threshold channel and the full gravitational resolvent
For q<0 and K small there is a true newborn negative level −κ_K², with β_K=π/2+wκ_K mod π, −tan(wκ_K)=cotβ_K; hence κ_K/K→−q. Its **unit** original amplitude is √(2κ_K)bₙ(κ_K). The displayed real-order Γ asymptotic gives local convergence after embedding to −√(−2q)e^(qX), and exact norm one of both states promotes this to global strong convergence (the minus sign is phase convention). The other negative levels do not represent an extra half-line channel. For q=0 the positive range is already all of L², even along a path with a newborn κ_K=o(K); this is **not** a claim that each microscopic spectrum then lacks such a level.

Precisely, for each nonreal z, identify L²(0,∞) with its zero-extension inside L²(ℝ). On all of L²(ℝ)
```
 I_K (Hβ_K/K²−z)⁻¹ I_K*   →   E₊ (H_q−z)⁻¹ E₊*       strongly,
 H_q=−d²/dX²,    ψ′(0)=qψ(0)    (Dirichlet at the endpoint).
```
Here E₊ is zero extension. To identify H_q, each continuum wave solves −u″=ξ²u with the indicated boundary derivative; compact spectral packets are in its operator domain. The map V_q plus B_q for q<0 is unitary onto the half-line by the range proof; B_q has energy −q². Compact spectral truncations give an operator core for this diagonal multiplication model, which therefore agrees with the usual self-adjoint separated Robin Laplacian.

Write V_K=I_KJβ_KD_K. Exactly, the embedded resolvent acts on V_Kh by V_K[(ξ²−z)⁻¹h]. Its norm is bounded by |Im z|⁻¹. Together with V_Kh→V_qh this gives strong resolvent convergence on the limiting positive range. The actual bound tape just proved supplies the remaining direction iff q<0, since −κ_K²/K²→−q². Against a function supported in the negative half-line, ∥I_K*φ∥→0 since x₁→0. These subspaces span L²(ℝ), proving the full assertion without assuming norm-small projections onto the deep negative modes. This is a generalized **strong** resolvent limit on changing embedded spaces, not norm resolvent and not an additional physical zero/negative state of the scalar clock.

A sign check is the negative-energy Green function at −μ², μ>|q|. Its image coefficient is (μ−q)/(μ+q): ∂_XG(0,Y)=qG(0,Y), the derivative jump across X=Y is −1, and a bound pole at μ=−q occurs only for q<0. Moreover ∫e^(−bX)[ξ cos(ξX)+q sin(ξX)]dX=ξ(b+q)/(b²+ξ²), so the exact attractive bound mode b=−q is orthogonal to every continuum energy. With K=√ε/√(12πG), q=−λ is exactly the newborn side of the independently derived [regulated full-constraint crossover](tr-threshold-resolved-rigging.md), now fixed by the physical volume-coordinate eigenvectors rather than the smeared scalar observable.

## Verification boundary
The threshold row and boundary computations are derived using the original Laguerre/Stone calibration, not assumed Robin spectral data. The transfer estimates, closed operator and strong-convergence arguments above are analytic and **not a full kernel-checked limit theorem**. No all-k approximation, hard UV volume-moment result, or general LQG claim follows.

Stock Lean 4.37.1: ThiemannSoftVolumeRobin, SHA256 e5807be16c0547a386b79a751137dd2a27c86bce64f4480cb5922ebe842a2589 checks the continuum quadratures, the Robin derivative, the exact Green image coefficient, delta-source strength, normalized bound pole residue and full positive-continuum orthogonality.

A separate stock module proves the actual operator-theoretic transfer step over real-distance spaces, with full epsilon quantifiers on every K-sequence: exact physical spectral intertwining and a common resolvent bound imply convergence on fixed limiting channel vectors despite the moving embeddings; the uniform bound upgrades convergence on the total positive/bound/null span to all tests. ThiemannStrongResolventTransfer, SHA256 bc44887df79e22573bc313ce75f107e998642bf34aad77b2745edcdea8cc5991 (only standard axioms). This is not a proof of the analytic Bessel transfer/range premises.
