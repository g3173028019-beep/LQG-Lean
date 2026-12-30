[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A genuine local curvature detector needs time resolution: true spin-two Bel–Robinson superenergy

To compare with the signed Barbero-coordinate readout, consider an observable with a fixed metric meaning: the electric and magnetic parts E_ij,B_ij of the *linearized spacetime Weyl tensor*. They are gauge invariant about flat spacetime, not coordinate components of an open SU(2) connection. The classical quantity E²+B² is the observer's Bel–Robinson superenergy density, **not** the stress-energy or Hamiltonian density of full gravity; see [Mashhoon, McClune and Quevedo](https://www.sciencedirect.com/science/article/abs/pii/S0375960197002570). In the genuine TT Fock vacuum a global integral is harmless, but every nonconstant smooth spatial aperture taken at a single instant has divergent vacuum fluctuations even after Wick ordering. We give the exact divergence and the effect of finite time exposure.

## What the detector and coordinates actually are

Use a cubic flat torus of side 2π, V=(2π)³, integer momenta k≠0, ω=|k|, oriented symmetric curl C, and canonical metric amplitude h with Hamiltonian ½∫(p²+|∂h|²)dx. Set common gravitational normalization and ℏ to one. The two complex TT polarizations have tensor norm one; equivalently e_σ(k)=m_σ(k)⊗m_σ(k) for unit circular vectors. The metric mode expansion uses (2ωV)^(-1/2)[a_σ(k)e_σ(k)e^(ikx)+h.c.]. The vacuum constraints/evolution give E=−h_tt/2=|D|²h/2 and B=Cp/2 up to a conventional overall sign on B which drops from the superenergy. These are honest second derivatives of the metric and its time derivative. In the real linear Barbero pair A_lin=Cq+g p, Π=−q/g, one recovers 2E=−g|D|²Π and 2B=C A_lin/g+|D|²Π, hence the final readout below has no g dependence when defined from the same metric.

Let χ_Λ truncate each mode to 0<|k|≤Λ. For a real spatial aperture f, with fhat_q=V⁻¹∫f(x)e^(−iqx) dx, define

    R_Λ(f)=½ ∫ f(x) :[E_Λ,ij E_Λ,ij + B_Λ,ij B_Λ,ij]: dx.

For f=1 the two-creation and two-annihilation pieces cancel and the mixed piece is precisely (1/4)dΓ(|k|³ 1_{|k|≤Λ}). Its vacuum variance is zero, and the full normal-ordered global superenergy is a positive unbounded operator. For every f in H⁴ the localized variance obeys

    lim_(Λ→∞) ||R_Λ(f) Ω||² / Λ = (π/2520) Σ_q |q|⁸ |fhat_q|².

In particular it is strictly positive for any nonconstant f. Removing a cutoff-dependent multiple of the identity cannot cure this divergence: the displayed norm is entirely in the *two*-graviton sector, orthogonal to the vacuum. This excludes a sharp-time Wick observable on the usual vacuum-containing finite-particle core by this prescription, not every possible form or detector definition.

## Why four angular powers survive the actual helicity cancellation

For momenta k,l with ω=|k|, η=|l| and μ=khat·lhat, the symmetric two-creation coefficient in R is

    (1/16)(ωη)^(3/2) fhat_(k+l) (1−στ) overline[e_σ(k):e_τ(l)].

The helicity factor comes from adding, not dropping, the two true Weyl tensors: each magnetic creation amplitude gains iσ relative to its electric amplitude. For equal helicities the result is zero. With k aligned along z and l in the xz plane, take the two unnormalized circular vectors (1,iσ,0) and (μ,iτ,−sqrt(1−μ²)). Their bilinear contraction is μ−στ. After restoring unit vectors and taking their symmetric squares, the squared tensor contraction is (μ−στ)^4/16. Thus the helicity sum including (1−στ)^2 is (1+μ)^4/2, not the scalar-field angular weight. The additional factor 2 in the norm is the exact bosonic norm of a symmetric two-creation kernel. Putting q=k+l gives the useful manifestly stable identity

    ||R_Λ(f)Ω||² =
       (1/4096) Σ_(q,k permitted) |fhat_q|² [|q|²−(ω−η)²]^4/(ωη).

For q=0 this is identically zero. For fixed q≠0 and large k, ω−η=khat·q+O_q(1/ω). The summand to leading order in 1/ω equals |q|⁸[1−(khat·qhat)²]^4/ω². The intersected double cutoff may be replaced at leading order by the single cutoff: their difference is contained in a boundary shell of width |q| and yields O_q(1). Alternatively the rescaled lattice Riemann sum has the same unit-ball indicator away from its measure-zero sphere. Omission of a ball |k|<η₀Λ costs O_q(η₀Λ) by the inverse-square sum; outside it the angular convergence is uniform. The angular integral is 4π∫₀¹(1−u²)^4du=512π/315, giving π/2520 after division by 4096. To sum over q, the triangle inequality bounds the fourth-power numerator by |q|⁸. Also Σ_(k permitted) 1/(ωη)≤½Σ(1/ω²+1/η²)≤CΛ uniformly in q. Dominated convergence applies to all H⁴ apertures. Independent one-mode diagnostic on the actual integer lattice at Λ=50: q=(1,0,0) contributes 0.00122063465038 per Λ, versus the limiting 0.00124666375142; the normalization follows from the analytic angular integral, not this numerical check.

## A smooth temporal gate is quantitatively different from spatial resolution alone

Take a real Schwartz profile w with ∫w=1 and wδ(t)=δ⁻¹w(t/δ). Smearing the Heisenberg curvature product in time multiplies its two-creation coefficient by what(δ(ω+η)), where what(s)=∫w(t)e^(ist)dt. For every fixed δ>0 its action on Ω has finite norm after removal of the ultraviolet cutoff, whereas

    lim_(δ↓0) δ ||R_(wδ)(f) Ω||²
      = (π/2520) [∫₀∞ |what(2r)|² dr] Σ_q |q|⁸ |fhat_q|².

In the Riemann sum set r=δ|k|; at fixed q the pair's scaled energy tends to 2r. Rapid decay supplies the tail bound with the same inverse-square split: Σ (ωη)^(-1)|what(δ(ω+η))|²≤C_w/δ, uniformly in q. This proves both finite exposure and the claimed limit. It is a curvature-squared quantum-field readout in physical free time, not evidence for a failure of the nonlinear quantum hypersurface-deformation algebra.

**Kernel vs analysis.** ALTTBelRobinsonTimeWindow computes the actual circular spin-two matrices/dyad contractions and helicity filter, exact double-momentum polynomial, reconstruction of both Weyl components from real Barbero coordinates and the angular primitive. Infinite-mode Wick expansion, Riemann-sum asymptotics and operator-domain qualifications are analytic.
