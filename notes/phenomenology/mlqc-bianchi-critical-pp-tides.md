[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Physical finite-affine singularity on the actual critical mLQC-I Bianchi I trajectory

Primary source [Gan, Graef, Ramos, Vicente and Wang, arXiv:2604.08912v2](https://arxiv.org/html/2604.08912v2), revised **9 Dec 2026**. We use its actual mLQC-I effective Bianchi I Hamiltonian, Eq. (5)–(8), proper-time directional dynamics Eq. (12)–(13), and its analytical Theorem III.2 and Appendix E classifying remote-classical contracting massless-scalar data at ψ=π/6. The source finds one fine-tuned critical trajectory with finite-volume asymptote P1; it explicitly notes the individual directions need not be static. Here derive the physical directional metric, incomplete causal geodesics, invariant parallel-propagated tidal divergence and near-critical energy amplification. This does **not** dispute its classification, its generic de Sitter basin, or any quantum singularity-resolution result beyond this selected effective model. The paper does not explicitly establish geodesic completeness of P1. The following demonstrates why finite positive mean volume, bounded densities and infinite cosmic time do not by themselves establish causal geodesic completeness of this branch.

## 1. Actual Hamiltonian and physical directional motion

Use source notation q=1+γ², C0=4γ²q/3, K=q²/3, ρ_c^I=3/(32πGγ²Δq), α0=3/(8γ√Δ q), and proper time t (N=1). The three holonomy angles x_i=B+δ_i have Σδ_i=0. The dimensionless Hamiltonian constraint function is
    W(x)=−C0 Σ_cyc sin x_i sin x_j [1−q/(4γ²)(cos x_i+cos x_k)(cos x_j+cos x_k)].
The actual constraint is ρ=ρ_c^I W; scalar momentum πφ=v φdot≠0 is conserved, ρ=πφ²/(2v²). The source's canonical equations in the positive-triad sector give, writing W_i=∂W/∂x_i, S=ΣW_i,
    vdot=α0 S v, δdot_i=−α0 S δ_i,
    θdot_i=−2α0(W_i−S/3), Bdot=−α0(2W−δ·∇W).
The scale factors are a_i=v^(1/3) exp θ_i, so H_i=H−2α0(W_i−S/3), H=α0S/3. The conserved anisotropy direction is ψ=π/6. Up to permutation δ=(ζ,−ζ,0), χ=|δ|=√2 ζ. Source Appendix E Eq. (121) represents W as a polynomial in z=cos ζ and y=cos² B:
    W=−C0[z²+2z−(2z+1)y]+K[z⁴−z²+(z+1)²(2z+1)y−2(z+1)(2z+1)y²].
This exactly equals the original trigonometric W on that plane. It has the P1 saddle at B_s=−π/2, χ_s≈2.4558974794, W_s≈0.01420416835>0, χ_s/√W_s=A_s≈20.6064095889. At this saddle y=0 and R(ζ)=−C0(z²+2z)+K(z⁴−z²). Its radial condition is ζ R'(ζ)=2R(ζ), equivalent to δ·∇W=2W. The companion exact rational Taylor-bound script independently encloses the root in ζ∈(1.7365,1.7367), R>0, and R''<0 there, for physical γ=19/80. The original source independently supplies the uniqueness and accessibility from remote-classical contraction (Theorem III.2). Its critical remote GR shear fraction is Ωσ_i,cl=0.996667226351921... and on its finite initial density slice ρ/ρ_c^I=10^-12 the distinct exact fraction is approximately 0.996667226311533; no rounded decimal is used as the exact separatrix.

Critical reduced stationarity does not make the metric stationary. Observe that W is invariant under common reflection x→−π−x componentwise (all sines unchanged, each cosine changes sign, products in the Hamiltonian unchanged) and under permutations (cyclic sum represents all three unordered pairs). At the P1 vector x_s=(−π/2+ζ_s,−π/2−ζ_s,−π/2), combine this reflection and swapping directions 1,2. Their linear action on gradients enforces W_1=−W_2,W_3=0, hence S=0. The stationarity equation becomes
    ζ_s(W_1−W_2)=2W_s, W_1=W_s/ζ_s>0.
Therefore the exact physical directional Hubble rates on the limiting saddle are
    (H_1,H_2,H_3)=(-h,+h,0), h=2α0 W_s/ζ_s>0.
A positive mean volume is consistent with an exponentially shrinking first direction and a growing second direction. Independent high-precision substitution of the original polynomial gives
    ζ_s=1.73658176158292765160..., h/α0=0.01635876715945443977... .
The reduced hyperbolic exponent follows from source Eq. (120): with F=W/χ², ν²=−α0² χ_s^6 det Hess F. Since at B_s the cross derivative vanishes and the two diagonal Hessian entries are of opposite signs, ν>0. Independently F_BB≈0.07526495194988956, F_χχ≈−0.06401500093915443, ν/α0≈1.0281772082546769. The signs also follow exactly from W_y=(2z+1)[C0+K(z+1)²]>0 and F_χχ=R''/(2χ²)−2W/χ⁴<0 at the independently bracketed root. These reproduce source Eq. (131). All decimals here describe the exact root, not a numerically perturbed critical orbit.

Theorem III.2 gives the actual classical contracting critical trajectory which undergoes a finite-time volume bounce then approaches P1 on its stable separatrix as t→+∞. The smooth autonomous system and nondegenerate saddle imply exponential convergence, e.g. O(e^(-ν' t)) for any fixed 0<ν'<ν by the local stable-manifold theorem. Directional rates and their time derivatives follow smoothly. Hence
    H_1=−h+O(e^(-ν't)), H_2=+h+O(e^(-ν't)), H_3=O(e^(-ν't)),
    a_1=A_1 e^(-ht)[1+O(e^(-ν't))],
    a_2=A_2 e^(+ht)[1+O(e^(-ν't))],
    a_3=A_3[1+O(e^(-ν't))],
with A_i>0 and A_1A_2A_3=v_s>0; Hdot_i→0 with the same control. This is the physical metric of the exact critical branch, not merely the fixed point of a reduced phase portrait. The full positive-triad metric is smooth and nondegenerate at every finite t.

## 2. Geodesic incompleteness and parallel-propagated curvature

Use the physical Bianchi I metric in proper time, ds²=−dt²+Σ a_i²(dx^i)². The spatial translation symmetry gives conserved covariant momenta P_i=a_i² dx^i/dλ for affine null geodesics (or proper τ for timelike). Choose P_1>0,P_2=P_3=0. Null:
    E=dt/dλ=P_1/a_1,
    λ_*−λ(t)=P_1^(-1)∫_t^∞ a_1(s) ds
         = A_1/(P_1 h) e^(-ht)[1+o(1)]<∞,
    E(λ_*−λ)→1/h.
Timelike:
    dt/dτ=√(1+P_1²/a_1²),
and (τ_*−τ) dt/dτ→1/h by the same asymptotics. Thus both types reach infinite cosmic coordinate time after only a finite future affine or proper duration. The coordinate t is proper time for comoving observers, not all causal geodesics. This is not just a removed coordinate horizon: show curvature in a parallel frame diverges.

Let e0=∂t and e_i=a_i^-1 ∂_i be the comoving orthonormal frame, with curvature convention R^a_bcd=∂_c Γ^a_db−∂_d Γ^a_cb+.... Its independent sectional components are
    R(e0,e_i,e0,e_i)=−(Hdot_i+H_i²),
    R(e_i,e_j,e_i,e_j)=H_i H_j (i≠j),
and components with three distinct frame directions vanish. For the exact null geodesic k=E(e0+e1), the transverse unit screen e2,e3 is parallel along k: ∇_{e0}e_j=0 and ∇_{e1}e_j=0 for j=2,3 by the diagonal Bianchi I connection. Thus its physical transverse tidal component is genuinely parallel-propagated:
    R(e2,k,e2,k)=E²[−(Hdot_2+H_2²)+H_1 H_2].
At late t the bracket tends to −2h². Consequently
    lim_(λ→λ_*) (λ_*−λ)² R(e2,k,e2,k) = −2.
This is independent of arbitrary affine normalization and diverges in magnitude as (remaining affine time)^-2. The second screen has limiting scaled coefficient 0, not a cancellation of the first. For timelike u=√(1+E²)e0+E e1 with E=P_1/a_1, the same parallel screen e2 has tide
    R(e2,u,e2,u)=−(1+E²)(Hdot_2+H_2²)+E²H_1H_2,
with identical scaled limit −2 as τ→τ_*. A C² Lorentzian extension in which either geodesic continues with its finite affine/proper parameter has continuous Riemann tensor and a continuously parallel-transported tangent and screen at the endpoint; the derived divergence is incompatible with that. No claim is made excluding arbitrary weaker extensions not continuing this geodesic as a differentiable affine curve. The sign corresponds to transverse stretching; we do not infer the Tipler volume-crushing criterion from its magnitude.

Comoving scalar curvature invariants remain finite, since H_i,Hdot_i have finite limits. Explicitly
    R→2h², R_ab R^ab→4h⁴,
    R_abcd R^abcd→12h⁴,
    C_abcd C^abcd→16h⁴/3.
The physical comoving scalar density remains ρ_c^I W_s, with φdot→πφ/v_s≠0. Yet a freely propagating null observer has k·∂φ=E φdot and
    (λ_*−λ)² T_ab k^a k^b → (πφ/(h v_s))²>0
for the original minimally coupled homogeneous massless scalar stress. Time as measured by the classical scalar clock itself tends to infinity while this geodesic affine time stays finite. Hence a bounded matter density and bounded scalar polynomial invariants do not diagnose the pp singularity. This is an exact consequence of the actual effective saddle and not an added high-frequency matter perturbation.

## 3. Quantitative non-uniformity around the exact critical branch

Even leaving the measure-zero exact saddle aside, nearby genuine classical contracting solutions provide arbitrarily large physical finite-time amplification for suitably normalized geodesics. At fixed ψ=π/6, the source's invariant F=W/χ²=1/A² is smooth near the nondegenerate saddle, and the flow has the conserved-level representation
    Bdot=α0 χ³ F_χ, χdot=−α0 χ³ F_B .
(The sign of the first equation depends on canonical pair order; these are obtained from the original equations: Bdot=α0(χW_χ−2W)=α0χ³F_χ and χdot=−α0χ W_B=−α0χ³F_B.) Straighten the local stable and unstable manifolds into v-axis and u-axis, respectively. Then u'=u(ν+O(|u|+|v|)), v'=v(−ν+O(|u|+|v|)). Because F is constant Fs on both axes and Hess F is nondegenerate, F−Fs=u v c(u,v), with c(0,0)≠0 (two applications of the smooth factorization lemma). Entry through a fixed small stable-side transverse section |v|=v0 has |u_entry| comparable to |F−Fs|, and exit through a fixed small unstable-side section |u|=u0 has |v_exit| comparable to |F−Fs|. The classical incoming branches in the source's Theorem III.2 approach the incoming separatrix continuously as A→A_s; at a sufficiently early fixed section this is smooth ordinary ODE continuation, and these near-critical branches thus transit the local saddle neighborhood along one of the two exit branches.

The integrals of |u|+|v| during transit are bounded independently of nonzero small |F−Fs|, since |u| grows and |v| decays at rates uniformly at least ν/2 in the chosen small box. Integrating log |u| therefore yields a physical cosmic time delay
    T=(1/ν) log(1/|A−A_s|)+O(1)
using dF/dA=-2/A³≠0. Also H_1=−h+O(|u|+|v|), so
    a_1,out/a_1,in = Θ(|A−A_s|^(h/ν)).
For a null geodesic in direction 1 normalized to the same physical energy at entry, its outgoing energy relative to the comoving orthonormal observers is
    E_out/E_in = Θ(|A−A_s|^(-h/ν)).
Since the exit section can be fixed sufficiently close to P1 that −(Hdot_2+H_2²)+H_1H_2 stays bounded away from zero, its parallel screen curvature magnitude at exit is
    |R(e2,k,e2,k)|_out=Θ(|A−A_s|^(-2h/ν)).
The independent constant h/ν≈0.01591045495671249545 is small but strictly positive. This is a controlled local near-separatrix scaling, not an extrapolation of a finite scan or a claim that every neighbor of the saddle is geodesically incomplete. It proves there is no uniform pp tidal bound over these classical initial states with a prescribed finite observer energy at entry. Fine tuning the initial shear fraction rather than the source's conserved amplitude yields the same exponent on the remote-classical slice, since its exact benchmark s=(2q/3) A²/(1+(2q/3)A²) has nonzero derivative at A_s.

## Proof status

MLQCBianchiCriticalTides.lean contains exact finite rational algebra for the directional-gradient relation, curvature coefficients, and affine normalization. The companion Python script uses exact fractions and alternating Taylor enclosures to certify the local positive saddle bracket/Hessian signs, and prints optional high-precision decimal descriptions. The source's analytical accessible-separatrix theorem, stable manifold estimates, causal first integrals, parallel screen curvature and near-critical estimates are analytical proof components; a full Lean differential-geometric/geodesic theorem has not been claimed. The source's generic de Sitter basin and isolated critical classification remain intact. This result instead identifies a physical pp curvature singularity on its exact allowed critical trajectory and an unbounded near-critical tidal family within a specified effective Hamiltonian, not an assertion about full LQG.
