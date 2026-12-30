[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Controlled spatial/time smearing errors for actual finite-background physical causal response

The preceding original Han–Liu finite-background signed material response has exact exterior support after the genuine ordered normalized quantum-to-continuum operation, for arbitrary actual metric/scalar local configuration smears and zero BACKGROUND reference current. Its compatible initial-data family and strict exterior stability are now explicit. Here we quantify the unavoidable continuum residual at finite Fourier resolution and finite clock-bin evaluation while recording honestly what remains a separate graph/Planck approximation. This is a quantitative error statement about the original actual physical response, not a claim that a finite globally bandlimited graph observable has compact support.

## 1. Uniform finite-time smooth response bound

Fix the same actual smooth regular material tube on a compact slice, with true proper clock t, zero background current J, and bounded smooth coefficients and uniformly nondegenerate metric and material map on a compact subinterval. Let C(t,s;F,G) denote the resolved tangent canonical response of an actual material metric (any selected local components) or independent scalar configuration smear F at t to the corresponding original compact configuration canonical impulse G at s, t≥s. The full actual linear current perturbation, where induced, is retained as in the established causal Leray system. The actual reduced canonical impulse conversion to the harmonic comparison system uses finitely many spatial derivatives and smooth bounded background factors; its linear evolution satisfies the finite weighted Sobolev energy bound from that proof. The timelike material-label return and local detector contraction use only finitely many additional derivatives. Therefore for some sufficiently large finite integer r, and a finite K on this fixed compact regular tube, one has uniformly in these source and detector times
    |C(t,s;F,G)| ≤ K ||F||_{H^r} ||G||_{H^r}.
One way to obtain the same r for source and detector is to use a weighted Sobolev estimate sufficient for the material metric readout in coordinate L², absorb all finite initial impulse derivatives into a larger r for G, then increase the detector order to that same r. This does not mean that the original operators themselves at finite h have uniform norms independent of their band; it is the actual continuum tangent response estimate after the earlier ordered limits. Fixed smooth background compactness supplies a common energy constant, not a uniform-through-caustic estimate.

Take smooth spacetime material smears F(t,x), G(s,x), with compact (disjoint ordered) time windows I_F later than I_G, and compact spacetime support sets K_F, K_G. Suppose every point of K_F lies outside the true causal future of K_G in the actual regular material tube. By the original finite-background causal theorem every instantaneous smear response vanishes. Thus the time-integrated resolved physical response
    C(F,G)=∫_{I_F}∫_{I_G} C(t,s;F(t),G(s)) ds dt
is exactly zero. The displayed bilinear bound gives absolute integrability and justifies the integrated canonical response, including metric/scalar mixed entries.

The strict exterior relation on these compact sets has an actual support buffer: the causal relation is closed in the common compact regular time tube, by the uniform causal-speed/compactness argument of the preceding compatible-data proof. Hence a compact local mollification in material space and proper time whose source/detector support enlargements stay within a sufficiently small neighborhood of the original sets retains exact exterior separation. For such truly local finite-width smearing the resolved continuum response is STILL exactly zero. The condition is a margin in the true evolved geometry, not a coordinate flat-space distance assumption. In contrast, a Fourier projection has nonlocal spatial tails.

## 2. Explicit finite Fourier-band exterior error

Use the original material torus smooth Fourier resolution P_L with real even multiplier m_L(k), 0≤m_L≤1, and m_L(k)=1 for |k|≤L; for finite resolved bands it vanishes outside a finite multiple of L. Coordinates and Sobolev norms refer to the fixed material torus reference, not replacement of the physical evolving metric. P_L is a contraction in every H^r. For any integer N≥0 the exact Fourier norm definition gives
    ||(1−P_L)f||_{H^r}²
       ≤ (1+L²)^−N ||f||_{H^{r+N}}²,
because every contributing Fourier index has |k|>L. Thus
    ||(1−P_L)f||_{H^r}
       ≤ (1+L²)^−N/2 ||f||_{H^{r+N}}.
The constants here are algebraic, from the Fourier multiplier; the true physical metric appears only in the actual response energy bound.

For fixed F,G the exact resolved local response vanishes as above. By bilinearity, the finite-resolution spatial response differs from that exact zero by
    C(P_L F,P_L G)−C(F,G)
       = C((P_L−1)F,P_L G)+C(F,(P_L−1)G).
The uniform actual response bound and Fourier estimate therefore yield
    |C(P_L F,P_L G)| ≤ K(1+L²)^−N/2 [
      ||F||_{L¹_t H^{r+N}} ||G||_{L¹_s H^r}
      + ||F||_{L¹_t H^r} ||G||_{L¹_s H^{r+N}} ].
This is a quantitative superalgebraic decay in L for fixed smooth spacetime source/detector profiles, not an exponential localisation claim or uniform decay if the probes sharpen with L. With nonsmooth profiles only the available Sobolev power is justified. The same estimate holds separately at any selected pair of physical times with the corresponding Sobolev norms. This is the specific physical continuum cutoff leakage of the original actual causal response, not a correction to the underlying metric cone.

## 3. Finite material clock bins and fixed-band quantum transfer

For time-discrete evaluation set positive quadrature bins on I_F,I_G, with centers t_i,s_j and widths Δ_i,δ_j, maximum width Δ. Smooth time-dependent profiles and fixed compact regular coefficients allow a uniform finite-order Sobolev bound on the time derivatives of the instantaneous scalar/metric response kernel C(t,s;P_L F(t),P_L G(s)). Indeed the local original impulse and detector maps have finitely differentiable smooth coefficients in t,s; the reduced causal linear propagator is differentiable in both endpoints on smooth data, with endpoint derivatives the actual first-order-in-time generator of its weighted Cauchy-data reduction (or its negative at the input endpoint), and the material transport reconstruction also uses finitely many derivatives. Increasing r by a fixed finite amount absorbs these derivatives. Since P_L commutes with ∂t and is a contraction in all these fixed Sobolev orders, the resulting bound M on either ordinary time derivative is independent of L for these fixed smooth profiles on the ordered regular time rectangle.

Ordinary cellwise comparison with the value at its center then bounds the difference between the continuum spatial-band integral and its clock-bin quadrature by
    |C_L − ∑_{ij} Δ_i δ_j C(t_i,s_j;P_L F_i,P_L G_j)|
       ≤ M |I_F| |I_G| Δ
(up to replacing M by the sum of the two derivative bounds). This follows by integrating the pointwise mean-value inequality M(|t−t_i|+|s−s_j|) over each cell. It needs no second temporal derivative or delicate higher-order quadrature estimate. At truly local exterior instantaneous compact sample profiles the response was zero pointwise before Fourier cutoff; therefore one can alternatively bound the bandlimited discrete sum directly by the Fourier leakage bound with positive weights and sampled Sobolev norms, without a temporal error for that zero test. The quadrature error is relevant when comparing it to the continuum spatial-band integral itself.

At finite h and finite graph mesh μ let Q_{h,μ,L}(t_i,s_j) be the original normalized physical commutator of these explicitly resolved actual source/detector readouts, using its true signed unitary and bounded regular configuration detectors as in the established source-specific transfer. Define the separately controlled fixed-band transfer discrepancy at these finitely many physical times by
    E_{h,μ,L,Δ}=max_{ij}|Q_{h,μ,L}(t_i,s_j)−C(t_i,s_j;P_L F_i,P_L G_j)|.
At fixed L,Δ the earlier established nested semiclassical and graph-continuum transfer makes this tend to zero in its warranted order, because the set of compared readouts is finite. In particular the total computed time-bin response satisfies
    |∑_{ij} Δ_i δ_j Q_{h,μ,L}(t_i,s_j)|
      ≤ C_N(1+L²)^−N/2
           + M |I_F||I_G| Δ
           + |I_F||I_G| E_{h,μ,L,Δ}.
The three terms represent physical continuum spatial leakage, regular clock-bin approximation, and genuine original fixed-resolution graph/Planck transfer respectively. This explicitly separates a checkable detector resolution effect from the still separate finite-graph and quantum error. At a desired tolerance the first two can be made small with finite L,Δ under the stated smoothness/support conditions; only then invoke the existing source-specific fixed-resolution transfer operation. We do not claim a uniform-in-L,Δ h/μ bound or an arbitrary simultaneous limit without additional proved estimates. The mathematical geometry and tube regularity requirements are the previously established true zero-background-current conditions, not merely convenient flat-space assumptions.

**Verification.** HanLiuActualCausalResolutionError.lean checks the signed bilinear cutoff decomposition bounds, independent three-part error sum, positive quadrature weights and strict support-buffer arithmetic. The actual uniform finite Sobolev/endpoint dependence, exact Fourier-tail norm estimate, clock-cell bound and conditional original graph/Planck error separation are derived analytically above.
