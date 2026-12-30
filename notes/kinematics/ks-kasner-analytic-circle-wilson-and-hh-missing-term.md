[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A contractible analytic Wilson circle that exact background-character matching cannot capture uniformly

The [mixed true-graph construction](ks-mixed-actual-graph-background-scalar-and-kasner-readouts.md) worked for axial straight edges whose phase is linear in the background connection modes. Here even a *single* smooth circular loop on a fixed nondegenerate metric, with only **one** varying connection parameter and exact vacuum Einstein data for every value, lies at uniform distance **one** from the entire background-character algebra. Every normalized straight-polygon Wilson approximation to it has worst error **two**, despite converging uniformly over any bounded extrinsic-curvature budget. The discarded bounded-holonomy correction actually contributes an order-one term to the true scalar-constraint deformation at arbitrarily large parameter. This gives both a scope limit and a controlled compact-window repair.

## Genuine four-dimensional vacuum and Gauss-invariant readout

On the torus fix E=I, flat spatial q=I and γ=1. Vary A_i^i=k_i=s(2,2,−1) with real s. For each s this is Gauss- and momentum-constraint-satisfying vacuum data since 4−2−2=0; s≠0 has the usual Kasner local development and s=0 is the static flat solution. No triad, graph or internal-frame change is hidden in the parameter variation. Place a nonwrapping analytic circle of radius R>0 smaller than the chart injectivity radius in the xy plane. Write its tangent R(cos θ,sin θ,0) and τ_i=−iσ_i/2. The ordinary path-ordered fundamental holonomy solves
  h′=q (cos θ τ₁+sin θ τ₂)h,        q=2Rs .
The exact solution starting at identity is e^{θτ₃}e^{θ(qτ₁−τ₃)}. The first factor after one turn is −I, not +I. The true normalized closed Wilson trace is consequently
  W_R(s)=−cos(π√(1+q²)).
This is an actual smooth-contractible Wilson, not an arbitrary function put into a holonomy algebra. Nonalmost-periodicity of general curved holonomies on homogeneous connection lines is an established phenomenon: [Brunnemann–Fleischhack, arXiv:0709.1621](https://arxiv.org/abs/0709.1621). The point here is the exact vacuum family, uniform operational bounds, and constraint derivative; no priority claim for the underlying phenomenon.

## A sharp norm result, and a real finite-regulator approximation

On this line each extended smooth background exponential is exp(i c s) for some real c, and the background metric is **fixed**. Any norm limit of their finite scalar combinations is Bohr almost periodic (AP). Write W_R(s)=−cos(πq)+g_R(s). Then g_R→0 as |s|→∞ since √(1+q²)−|q|→0, but g_R(0)=2. For any AP approximant f with uniform error ε, a=f+cos(πq) is AP. There are arbitrarily large common almost-periods t_j with a(t_j)→a(0), so |a(0)|≤ε because g_R(t_j)→0. At zero, |2−a(0)|≤ε, implying ε≥1. The zero approximant attains 1. More sharply, if f(0)=1, common almost-periods of f and cos(πq) force f(t_j)→1 while W_R(t_j)→−1: the worst error is at least 2. Thus a normalized Wilson-valued AP candidate cannot beat the maximal binary trace separation in a uniform all-s test.

Inscribe an m-sided regular polygon. Its straight chord lengths are 2R sin(π/m) and its tangent internal axes rotate by 2π/m at each step. Changing to the rotating frame and taking the mth power gives the *actual* finite polygon trace
  W_m(s)=−T_m(cos(π/m) cos(q sin(π/m))),
where T_m is the Chebyshev polynomial and the − sign is again the full SU(2) turn. It is AP, normalized at s=0, so sup_s|W_m−W_R|=2 for every m≥3. Nonetheless
  |W_m(s)−W_R(s)| ≤ π³ q²/(3m²).
Proof: on an angular interval of width Δ=2π/m the chord exponent is exactly the integral Z of the circular generator X. The logarithmic derivative of exp Z(t) is the average of the unitary conjugates e^{uZ}X(t)e^{-uZ}. Its norm difference from X(t) is at most ½∫||[X(v),X(t)]||dv. Here ||[X(v),X(t)]||=q²|sin(t−v)|/2≤q²|t−v|/2. Unitary Duhamel comparison costs at most q²Δ³/24 per side, hence the stated total. This gives an explicit genuine-graph approximation whenever |s|=o(m), and in particular uniformly for fixed finite experimental ranges. The all-s worst error does not assert that bounded-curvature experiments suffer a fixed error.

## The actual H–H shift sees the missing part

Choose N=1 and a smooth periodic lapse M equal to (x−x_center)²/2 on a chart containing the loop's x range. On the flat slice S=q^{xx}M′∂_x=(x−x_center)∂_x there, so the loop deforms into an ellipse expanded along x only. Because k_x=k_y, the normalized trace for an oval with axes R_x,R_y is symmetric under exchange of axes (the internal rotation conjugates the holonomy, and reversal of the unoriented SU(2) trace does not change it). Its derivative in a single log-axis at the circle is therefore half the simultaneous radial derivative. In the earlier active-push double-bracket convention,
  {{H_N,H_M},W_R}=−(R/2)∂_R W_R
    =−(π/2) q²/(√(1+q²)) sin(π√(1+q²)).
The A diffeomorphism is genuine here: the full Einstein initial constraints vanish; no field-dependent-smearing extra term survives, and an induced Gauss rotation cannot change the trace.

Dropping g_R in favor of the AP part would predict −(π/2)q sin(πq). At q=2n→∞, that prediction is identically zero, whereas the true answer tends to **−π²/4**. This follows by expanding √(1+q²)=q+1/(2q)+O(q⁻³) and is a statement about an unbounded extrinsic-curvature vacuum family, not a surprise violation in a fixed low-curvature experiment. At finite q=2 the true response already differs strictly from zero. Thus even the apparently small C₀ discrepancy in the high-|s| Wilson *value* cannot be discarded when differentiating a physical geometric deformation.

**Boundary.** Restriction of ordinary analytic-curve holonomy to this line contains data outside the uniform algebra of background exponentials. A mixed representation retaining real graph degrees of freedom, or a representation of the enlarged AP+C₀ configuration algebra with an explicit state, is not ruled out. Compact-window polygon approximation remains available. The stock leaf verifies the true SU(2) generator norm, one-step product and all-power Chebyshev recurrence. The ODE, Duhamel/AP bounds, vacuum reduction and deformation computation are analytical.