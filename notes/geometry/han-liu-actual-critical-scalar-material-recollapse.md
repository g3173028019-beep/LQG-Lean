[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A true initially marginal expanding material worldline is forced to local recollapse or chart breakdown

The same original finite scalar plus Gaussian-dust Han–Liu continuum principal source used in the true causal and curvature response has an instructive nonperturbative-in-time local comparison consequence. Its initial spatial geometry and extrinsic curvature can be homogeneous expanding, even when the independent inhomogeneous scalar is genuinely nonzero. At a selected critical point of that scalar the actual reference-dust expansion starts exactly marginal in the local dust energy sense; the actual later scalar kinetic energy immediately moves it into a negative-energy local comparison sector. This forces finite future proper-time turnaround and vanishing local material volume if the chart and solution could remain regular long enough. Otherwise regular material evolution fails earlier. The result is for the original actual smooth continuum background, not a finite-graph quantum singularity claim.

## Genuine initial configuration and exact normal source

Use the same regular initial family, now with H0>0:
    q(t0)=a0²δ, K(t0)=H0q(t0),
    φ(t0,x,y,z)=ε(sin x+sin y), ∂tφ(t0)=0,
with fixed nonzero sufficiently small ε. The actual zero reference current J is conserved, and the actual normal residual density ρ is initially positive. At the selected material worldline x=y=π/2, z fixed, the spatial scalar gradient and scalar kinetic term both vanish at the initial event, though the scalar is not spatially constant. The Gauss/Hamiltonian residual of the original homogeneous flat initial geometry is exactly
    κ_E ρ0=3 H0²,
κ_E=8πG. This equality is valid at that worldline, not a claim that the density is everywhere homogeneous; away from the critical point the genuine scalar gradient energy subtracts from the local reference dust residual.

The true material clock U is geodesic hypersurface-normal, unit lapse and zero shift. The original zero-background-current density transport is exactly Uρ+θρ=0 for θ=∇·U. Let
    u(t)=[sqrt(det q(t))/sqrt(det q(t0))]^(1/3)
at this fixed material label, as long as the chart remains smooth and nondegenerate. Then u(t0)=1, u'(t0)=H0, θ=3u'/u and ρ(t)=ρ0/u³. The volume ratio is independent of time-independent relabeling Jacobians; this is the actual local material volume expansion.

The genuine reference-dust and independent massless scalar stress imply
    Ric(U,U)=κ_E[ρ/2+(Uφ)^2].
The timelike Raychaudhuri identity, since the hypersurface-normal congruence has zero twist, is
    θ'=−θ²/3−σ_ab σ^ab−κ_E[ρ/2+(Uφ)^2].
Its shear norm is positive spatial and retains all nonspherical actual geometry; it is not dropped as an equation of motion. Hence along this actual worldline, before loss of the material chart, the exact scalar local comparison equation is
    u''=−C/u²−u F/3,
    C=κ_Eρ0/6>0,  F=σ_abσ^ab+κ_E(Uφ)^2≥0.
The initial constraint equality gives u'(t0)^2=2C. Define the local comparison energy e=u'^2−2C/u. It need not be conserved for the original coupled source. Direct differentiation instead gives its exact equation
    e'=−(2/3)u' u F.
Thus on any expanding interval e is nonincreasing.

## Why the genuine independent scalar forces strict negative energy

At this initial critical point the actual scalar wave equation is
    φ_ddot+θ φ_dot−D^i D_i φ=0
in the regular original synchronous material chart. The true initial data give φ_dot=0 but
    φ_ddot(t0,x=y=π/2)=−2ε/a0²≠0.
Therefore φ_dot is nonzero for all sufficiently small strictly positive proper durations at the selected genuine material label. Together with u>0,u'>0 initially, it forces F>0 on that interval, regardless of the shear. Since e(t0)=0, choose any sufficiently small s1>0 in the genuine regular interval: e(t1)=−η<0, η>0, t1=t0+s1. In fact the local leading strict change is
    e(t0+s) ≤ −[2 H0 κ_E (2ε/a0²)^2 /9] s³ + o(s³),
because the nonnegative squared-shear contribution only strengthens the decrease, φ_dot=−2ε s/a0²+o(s), and u'u→H0. This estimate is obtained by integrating the one-sided scalar term; it does not assume a shear expansion truncation.

## Finite upper bound for remaining regular material expansion

If regular expansion continues at t≥t1, e≤−η. Since u'^2≥0 this yields
    u≤M=2C/η,
    u''≤−C/M²<0.
The actual velocity therefore reaches zero by t1+u'(t1) M²/C if the worldline remains within a regular positive-volume chart. At and immediately after that forced turnaround, u''<0. Hence at any slightly later regular event t2 one has u'(t2)<0, and thereafter u''<0 as long as u>0. The actual volume scale must reach zero by t2+u(t2)/|u'(t2)| if the regular evolution could persist up to that time. If a regular material chart ends before either comparison time, the earlier breakdown is already the alternative in the statement. This proof needs no comparison beyond the actual regular time interval, and does not assert that the smooth solution persists to a focal event.

Thus the original genuine inhomogeneous scalar triggers inevitable finite-proper-time limitation of initially marginal expansion at this selected actual material worldline, even with arbitrarily small fixed nonzero ε. The time upper bound may be very large as ε→0 and is not claimed to be sharp. The positive density, true zero-current transport and original massless scalar equation are essential. This phenomenon does not contradict the preceding causal null-sector proof: that theorem only used regular noncaustic actual material intervals. It instead identifies a concrete genuine obstruction to extending those original physical clock/rod observables indefinitely, while leaving the full quantum theory's treatment of such chart failures and possible metric continuation open.

**Verification.** HanLiuActualScalarDustRecollapse.lean checks the original initial marginal constraint normalization, exact material density scaling, Raychaudhuri cubic-root volume acceleration, local energy derivative identities, negative-energy expansion bound, and true scalar critical-point nonzero acceleration. The actual timelike focusing comparison, strict scalar-induced energy loss and finite proper-time alternatives are analytic above.
