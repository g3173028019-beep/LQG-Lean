[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual free linearized GR in real Barbero variables: representation criterion, sharp triad flux and the line divergence

This is the two-helicity transverse–traceless sector of vacuum GR on a flat three-torus, **not** nine scalar copies of the connection. We omit the homogeneous moduli/zero modes and take one real oscillator for each independent Fourier polarization. Set ℏ=1, absorb the common linearized gravitational normalization into the canonical metric amplitude q and momentum p=dot q, choose K_ab=dot h_ab/2 and a symmetric co-triad. The linear torsion equation gives Γ_ai=ε_ijk ∂_j h_ak/2; the traceless densitized-triad perturbation is −h_ai/2. Thus at spatial frequency ω=|k|, curl helicity σ=±1, and real γ≠0, a conveniently normalized actual connection and conjugate triad are

    B = σ ω q + γ p,        Π = −q/γ,       [B,Π]=i.

B is twice the connection in metric-amplitude units. Reversing the convention for extrinsic curvature or helicity changes corresponding signs together. For the established loop/Fock issue see [Varadarajan, Gravitons from a loop representation of linearised gravity](https://arxiv.org/abs/gr-qc/0204067); the following torus, covariance and detector calculations specify which readouts are compared.

## Not every regular kinematic connection representation implements free gravitons

With Q=Var(B) and C=Cov_sym(B,Π), the vacuum produced by H=(p²+ω²q²)/2 is

    Q₀=(1+γ²)ω/2,       C₀=−σ/(2γ),       Var₀(Π)=1/(2γ²ω).

Its determinant is 1/4. In particular a real connection Gaussian with the *right marginal Q₀ but zero B–Π phase correlation* generally has the wrong ultraviolet dynamics. The true dynamics in these variables, writing c=cos(ωt), s=sin(ωt), has matrix

    [ c+(σ/γ)s          (1+γ²)ω s     ]
    [ −s/(γ²ω)          c−(σ/γ)s      ].

This follows directly by evolving q,p and converting back, not by postulating a harmonic equation for B alone.

Consider a mode-diagonal centered pure Gaussian representation with parameters (Q_j>0,C_j) on each independent *real* helicity oscillator, with Var Π=(1/4+C_j²)/Q_j. Set r_j=√(Q_j/Q₀,j) and

    b_j = (r_j−r_j⁻¹)²/4 + (C_j/r_j−C₀,j r_j)².

Then free GR evolution is unitarily implementable at **all times** iff Σ_j b_j<∞; if this diverges it is unimplementable at almost every individual time. This is an application of [Shale's free-boson implementation theorem](https://doi.org/10.2307/1993745), not a uniqueness assertion outside this Gaussian class. Indeed the annihilator in (Q,C) variables is (1/2−iC)B/√Q+i√Q Π. Expressing the vacuum annihilator in those coordinates gives its squared creation mixing b_j, and the conjugated free rotation has squared mixing 4b_j(1+b_j) sin²(ω_j t). At any one time Shale requires its sum over actual modes to be finite. If this holds on a set of positive time measure, restrict to a bounded measurable positive-measure subset on which the sums are uniformly bounded. By Riemann–Lebesgue the integrals of sin²(ω_j t) over this set tend to half its measure. Tonelli then forces Σ b_j(1+b_j)<∞ since only finitely many modes have bounded ω. The reverse follows either directly or by conjugation to the Fock vacuum. In particular Q=Q₀,C=0 gives b_j=1/(4γ²) for **every** mode, not a harmless overall phase correction.

For the earlier H⁶ smooth-background choice the recovered TT Q_j is proportional to (1+ω²)^(-6), versus Q₀∼ω. No choice of C_j can fix the divergent real squeeze. More generally a mean-square spatial L² background (ΣQ_j<∞) has this obstruction. Adding the previously identified independent rough tensor factors does not fix it **if the same reconstructed canonical TT Weyls are to be evolved**: they generate B(H_TT)⊗I, and a normal unitary on the enlargement that implements an onto automorphism of these observables would give a normal automorphism of B(H_TT), hence a spatial one on H_TT already. This does not rule out a different nonperturbative dynamics or different observables.

## A sharp normal surface flux survives even though a sharp connection line does not

Use a cubic torus of period L=2π, k∈Z³, with field convention B_ab(x)=L^(−3/2)Σ_k B_ab,k e^(ik·x) and analogous Π. Independent TT polarization tensors give the equal-time projector

    T_ab,cd(k)=[P_ac P_bd+P_ad P_bc−P_ab P_cd]/2,   P=I−kkᵀ/ω².

The B covariance is Q₀ T; the Π covariance is [1/(2γ²ω)]T. For a closed straight z-directed line, measure the linear real connection component X_ε(x⊥)=L⁻¹∫ dz ∫dy η_ε(x⊥−y) B_zz(y,z), with ∫η_ε=1 and transverse Fourier multiplier exp(−ε²|k⊥|²/2). The z average enforces k_z=0; **T_zz,zz=1/2**, not zero. Therefore

    Var X_ε = (1+γ²)/(4L³) Σ_(w∈Z², w≠0) |w| e^(−ε²|w|²)
            ∼ (1+γ²)/(64 π^(3/2)) ε^(−3).

The constant follows from the two-dimensional Riemann sum ∫|x|e^(−|x|²)d²x=π^(3/2)/2. For each fixed t≠0 the vacuum expectation of exp(itX_ε) tends to zero exponentially in ε⁻³, and the Weyls tend weakly to zero on Fock by testing finite-mode polynomial/coherent vectors. This rules out a normal sharp single-component Weyl as their unitary limit, not every possible renormalized nonlinear SU(2) Wilson prescription.

Now take a genuine triad flux on z=0, normal color component F_φ=∫_T² φ(y) Π_zz(y,0)d²y. It is well-defined even with **no thickness in z**. With φhat(w)=∫φ(y)e^(−iw·y)d²y,

    Var F_φ = (4γ²L³)⁻¹ Σ_(w≠0) |φhat(w)|² G(|w|),
    G(r) = Σ_(m∈Z) r⁴/(r²+m²)^(5/2),     0<inf_(r≥1)G(r)≤sup_(r≥1)G(r)<∞,
    G(r) → 4/3.

These bounds and limit follow by the one-dimensional Riemann sum for (1+x²)^(-5/2). The longitudinal suppression comes from T_zz,zz=(|w|²/ω²)²/2; a scalar-field estimate would incorrectly predict a divergent normal integral. Thus the exact tangential domain, up to the unobservable constant mode, is L²(T²), including a sharp bounded disk aperture. The whole periodic plane with constant φ has **zero** radiative TT flux once homogeneous moduli are removed. For fixed-shape disks of small area |D| one has Var F_(1_D)∼|D|/(3γ²L) in the specified units: by Parseval the large-|w| limiting weight dominates, while finitely many low Fourier coefficients contribute O(|D|²). For other fixed internal colors i one has T_zi,zi=P_zz P_ii/2 and the same upper-domain estimate, not necessarily the same weight.

The equal-time canonical commutator in this selected channel is

    [X_ε(x),F_φ] = i/(2L)[(η_ε*φ)(x)−mean(φ)].

Indeed only k_z=0 remains and its projector is 1/2; removing k=0 subtracts the mean. This is not the naive intersection number of the unreduced full canonical algebra. At a continuity/Lebesgue point it has a finite sharp limit despite the line's divergent Fock variance.

**Separated observable survives.** For distinct transverse positions r=x−y the connected line covariance converges to the strictly negative, periodic half-Laplacian kernel

    C(r)=−(1+γ²)/(8πL) Σ_(n∈Z²) |r+Ln|⁻³.

One derivation: the planar inverse Fourier transform of e^(−t|w|) is the normalized Poisson kernel t/[2π(t²+|r|²)^(3/2)]. Differentiate with −∂_t and periodize; away from the lattice the resulting limit converges absolutely. The Gaussian transverse smearing is a heat approximate identity applied to this distribution and gives the same smooth off-diagonal values (the diagonal singular part decays exponentially at a separated point). Therefore the ratio of the two-line commuting Gaussian Weyl expectation to the product of the individual expectations tends to exp[−ts C(r)], even though each unnormalized single-line expectation goes to zero. This is a finite separated correlation, not a claim that either individual sharp holonomy exists as a normal Fock operator. All these readouts are for actual **linearized, TT-projected** real Barbero variables; no graviton Fock claim is inferred for the full nonlinear theory.

Native LQG.Kinematics.ALTrueTTBarberoCovariance, SHA 27ddba3271b00ca5fb0abacf82c18be3c989085855b48f701165e1dbe5055cc4, checks both helicity-dependent physical symplectic-flow rows, vacuum purity, propagated Bogoliubov magnitude and the actual tensor transverse line/surface polarization filters. Infinite-mode Shale application, estimator variances, small-aperture and off-diagonal kernels are analytical arguments.
