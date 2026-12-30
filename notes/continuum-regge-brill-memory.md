[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Which waveforms can the constrained gravitational pulse produce? Which energy is left as permanent shear?

The preceding compact Brill seed was not an isolated exactly integrable example. For every smooth compact f(t), t≥0, use Q=ρ² f(r²) in the same nonlinear data/mesh existence proof (small λ depending on the chosen profile). All free Regge vertex scalar constraints vanish, extrinsic curvature is zero and no end mass is imposed. There is an explicit inverse map from an outgoing plus waveform to this genuine initial-data branch; not every reflection-odd pulse is attainable. The ADM energy from the initial constraints exactly specifies the leading *nonlinear null displacement memory* without knowledge of the detailed pulse history. Statements about radiation below are first variation, about energy and null memory their quadratic coefficients.

## Invert the gravitational initial-to-radiative map

Write q(r)=f(r²), J(r)=∫_{r²}^∞f(t)dt, G(u)=u²J(|u|), with J'=-2rq. The screen Radon/Kirchhoff argument of continuum-regge-brill-radiation.md now gives (r h₊)^(1)=sin²θ H(u), H=G'/4, and zero cross component. This relation is for a fixed inertial centre and retarded-time origin; gravitational TT projection has removed the noncompact pure-trace linear constraint field, not angular content of the physical wave.

The range on smooth compact functions is exactly the odd profiles H satisfying ∫₀^∞H(u)du=0. Necessity follows from G being even, G(0)=0 and compact support. Conversely set G(u)=4∫₀ᵘ H(s)ds. It is even and compact; G(0)=G'(0)=0, and G(u)/u² extends as a smooth even function at zero. Any smooth even function of u is smooth as a function of t=u² on the half-line (Taylor expansion with its differentiated remainders). Then f(t)=−d[G(√t)/t]/dt is smooth and compact, gives the requested H, and is unique. For example H(u)=u exp(−1/(1−u²)) for |u|<1 and zero otherwise is smooth and odd, yet not realizable in this radial Brill, moment-of-time-symmetry construction. No obstruction to other gravitational initial-data families is asserted.

## One positive norm, from two independent sides for arbitrary profile

Normalize M₂ to the coefficient of λ² (no factorial). Writing ψ=1+λU+O(λ²), set B(r)=∫₀^{r²}t^{3/2}f(t)dt. The regular monopole and quadrupole coefficients of U=U₀+U₂P₂ obey
  U₀=−r²q/6−J/12,     U₂=r²q/6−B/(12r³).
They are obtained either by directly substituting into the radial Poisson equations, or integrating the finite-power solutions of the preceding note. At r=0 the apparently singular term is regular; at infinity the generally nonzero quadrupolar r⁻³ tail is retained. Write A=q+r q'. Then U₀'=−rA/6 and U₂'=rA/6+B/(4r⁴), B'=2r⁴q. The exact identity
  r²(U₂')²+6U₂²−r⁴A²/36 = [Bq/12−B²/(48r⁵)]'
has zero boundary primitive at both ends. Combined with the logarithmic Brill mass formula this gives
  M₂=2∫₀^∞[r²(U₀')²+(r²(U₂')²+6U₂²)/5]dr
     =(1/15)∫₀^∞ r⁴[(r q)']²dr .
It is strictly positive except for the smooth zero seed; the monopole of linear radiation is absent but the gravitational constraint energy is not.

Independently the radiated gravitational energy is E₂=(1/120)∫_ℝ(G'')²du. Since G''/2=J−4r²q−r²A on r≥0, the second exact identity
  (G''/2)²−r⁴A² = [rJ²−2Jr³q+4r⁵q²]'
has zero boundary terms. Thus E₂=M₂ for *all* smooth compact profiles, not just a finite list of shapes. In waveform variables M₂=(2/15)∫_ℝ|H'|²du. The finite mesh initial mass is obtained by the independent original exterior edge-flux readout with unit outer data and the box then expanded. This proof does not substitute a radiated energy into a boundary condition.

## A nonlinear memory coefficient the mass alone fixes

In Bondi normalization g_AB=r²s_AB+r C_AB+..., N_AB=∂u C_AB, the flux energy per solid angle at quadratic order is F(θ)=15M₂ sin⁴θ/(32π). The first-order strain has zero permanent displacement because H has compact support. At the next order, the *flux-generated* electric memory ΔC_null=(D_A D_B−s_AB Δ/2)Φ solves
  D^A D^B(ΔC_null)_AB =16π[F−M₂/(4π)] .
This is the angle-dependent part of the integrated vacuum Bondi constraint ∂u m=(D^A D^B N_AB)/4−N_AB N^AB/8. The change in endpoint mass aspect is a separate ordinary-memory source and is not silently set to zero. Reflection symmetry precludes an l=1 energy/momentum component here.

For z=cos θ, the right side is M₂[−40P₂(z)/7+12P₄(z)/7]. Acting on the potential, the operator is Δ(Δ+2)/2; its l=2,4 eigenvalues are 12,180. With translation modes fixed to zero the potential is Φ/M₂=−10P₂/21+P₄/105. In the orthonormal polar/azimuthal basis
  ΔC₊^null/M₂ = (1−z²)Φ''(z)/(2M₂) = −(1−z²)(3−z²)/4,     ΔC×^null=0.
At the equator a polar arm of freely falling masses has relative separation change −3λ²M₂/(8r) to this order from the null contribution; the azimuthal arm has the opposite sign. At the poles the strain vanishes. Reversing the pulse changes the first-order waveform but not this permanent null contribution. With no higher-multipole change in endpoint mass aspect this is also the total electric displacement memory at this order; without such endpoint information one may claim the null contribution only, not total memory or a nonlinear scattering result for arbitrary data.

Sources: [Christodoulou's original nonlinear memory](https://doi.org/10.1103/PhysRevLett.67.1486); [Strominger and Zhiboedov, integrated Bondi constraint/memory](https://arxiv.org/abs/1411.5745); [ordinary versus null components](https://arxiv.org/abs/2402.02594). The physical input is the nonflat constrained Brill branch and vacuum TT evolution obtained in the preceding note. The stock module checks both different energy primitives, the angular projection, eigenvalue inversions and measured strain normalization. The elliptic data construction, Radon inversion, Bondi asymptotics and interpretation are analytic. No finite-box null infinity, end-to-end Lean PDE theorem or 4D spin-foam dynamics is asserted.
