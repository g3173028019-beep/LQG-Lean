[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A finite true Hamilton principal functional for the expanding original HLL continuum, including its conserved material-mass phase

The future canonical map of the regular nonuniform Einstein–Gaussian sector is exact symplectic, not merely symplectic up to an unknown closed one-form. Starting with the ACTUAL reduced physical Hamiltonian, its on-shell action has a finite future limit after the same locally determined metric-volume and intrinsic-curvature exact counterterms used to extract the canonical boundary momentum. The apparently secular conserved dust-mass term cancels automatically against the ADM trace constraint; no extra linear-in-time arbitrary phase subtraction is necessary. The renormalized principal action itself converges from the original finite graph principal dynamics at the controlled increasing-time epoch. This is a statement about real semiclassical action and generating calculus, not a claim of a globally constructed quantum path integral or of absolute phase convergence modulo h without controlling subprincipal terms.

## Fix the physical Hamiltonian and canonical orientation consistently

Take the ordinary positive-density Gaussian history q=a²γ, a=e^(ht), h=√(Λ/3), Θ=hI+S, ordinary ADM momentum `π_std^(ij)=√q/(2g)(Θ^(ij)−trΘ q^(ij))`, g=8πG. Write σ∈{+1,−1} for the common sign of the physical canonical one-form relative to π_std. With ordinary ADM orientation σ=+1 and forward normal expansion, the gravitational scalar generator is the negative ordinary matter charge C[1]=−M, while HLL's positive Gaussian generator M is used with the reversed reduced symplectic orientation σ=−1. In both consistent conventions
    p^(ij)=σ π_std^(ij),              H=−σ M,
    M=∫√q E=∫m>0 conserved .
Use a single orientation throughout, not positive-H combined with an inconsistent canonical sign. The positive HLL convention is σ=−1. This accounts for the physical dust-time reversal convention in [Han–Li–Liu Eqs. (11)–(18)](https://arxiv.org/html/2005.00883v3#S2.SS1).

Define the true classical proper-time principal functional along one ordinary physical solution:
    I(t)=∫₀ᵗ ds [ ∫p^(ij) q̇_ij − H ] .
No regularizer or independently assigned matter source is included. At fixed time set P=a²p and γ=a^-2 q, so
    ∫p q̇ = ∫P γ̇ + 2h Tr(Pγ).
Here Tr denotes the integral of the mixed tensor density trace. The preceding true canonical-boundary proof gives the exact field-space differentials
    F_t(γ)=σ [ −(2h a³/g) Vol(γ)+(a/(2g h)) Rtot(γ) ],
    Vol=∫√detγ,        Rtot=∫√detγ R(γ).
The actual renormalized momentum is Π^ren=P−δF_t/δγ. This is a genuine canonical change of variables at each t. Along a history, the chain rule gives
    I(t)−F_t(γ(t))+F_0(γ(0)) =
      ∫₀ᵗ ds [∫Π^ren γ̇−H_ren],
    H_ren = H−2h Tr(Pγ)+∂_s F_s|_(fixed γ) .
The partial derivative is at fixed configuration, not the total derivative along a trajectory. These terms are required by the exact time-dependent canonical transformation and are not optional phase adjustments.

## The physical scalar constraint cancels the conserved matter phase

Using θ=3h+tr S, direct substitution of the actual momentum gives
    Tr(Pγ)=σ a³/(2g) ∫√γ[−6h−2 tr S].
The cubic volume term in −2hTr(Pγ) cancels the explicit partial time derivative of the volume counterterm. What remains is
    H_ren = H+σ[(2h a³/g)∫√γ tr S +(a/(2g)) Rtot(γ)].
Next use the actual normal Einstein scalar constraint on the same history,
    b² R(γ)+4h tr S = 2g E + tr(S²)−(tr S)²,        b=a^-1 .
After multiplying by a³√γ/(2g) and integrating it gives
    (2h a³/g)∫√γ tr S +(a/(2g))Rtot =
        M + (a³/(2g))∫√γ [tr(S²)−(tr S)²] .
Therefore H=−σM cancels the entire putative secular mass term exactly, and
    H_ren = σ a³/(2g) ∫√γ [tr(S²)−(tr S)²] .
This equality holds throughout the actual regular solution, not just by replacing its mass with a leading de Sitter estimate. It relies on the unmodified physical Einstein constraints with their actual matter density; replacing the canonical clock by an arbitrary geometric generator would not yield this cancellation.

On the general small analytic positive-Λ family S=O(a^-2), Π^ren→Π_∞ and γ̇=O(a^-2) with the preceding fixed derivatives and parameter estimates. Thus H_ren=O(a^-1) and ∫Π^ren γ̇=O(a^-2); both have absolutely convergent proper-time integrals. The genuine renormalized Hamilton principal functional
    I_ren,∞ = lim_(t→∞) [ I(t)−F_t(γ(t))+F_0(γ(0)) ]
exists with tail O(a^-1). Its sign is not generally positive (trace and tracefree contributions differ), and this is not the spectral energy of a new Hamiltonian. Uniform analytic parameter estimates on the small physical family give convergence of its finite parameter derivatives on a smaller parameter chart as well.

Hamilton's variational formula at fixed endpoints in proper time, for tangent variations of actual solutions, is δI(t)=θ_t[δ]−θ_0[δ]. There is no bulk term since the histories solve the actual physical Hamilton equations. Applying the same endpoint counterterm and passing to the uniformly differentiable limit gives
    δI_ren,∞ = θ_∞−θ_0^ren ,
where θ_∞=∫Π_∞δγ∞ with the same σ convention. This proves exactness of the reached future canonical map's symplectic relation on the controlled analytic parameter charts. It is a true on-shell principal generating functional, although it is not a global single-valued generating function in arbitrary independent pairs of endpoints without a choice of local branch. The boundary existence and uniqueness theorem identifies the admissible small physical endpoint family for this generating relation.

## Recover this same principal functional from the original once-evolved graph

At a fixed regular finite graph choose the actual HLL Darboux logarithmic connection A and normalized canonical cell momentum J (the exact regular dexp conversion of source flux) with continuum physical Poisson convention {E,A}=gβ. The local canonical potential may be chosen as
    θ_μ=(μ³/(gβ)) Σ_(v,i) A_i(v)·δJ^i(v) ,
which has the true finite canonical symplectic form, in the regular chart after the gauge choice. It differs from the opposite canonical potential by an exact differential. A gauge-related common choice along the true trajectory changes such potentials only by the corresponding endpoint terms; the physical constraints vanish in the gauge directions. For smooth nondegenerate Gauss data its continuum transformation to the positive-H ADM convention is
    (1/(gβ))∫ A_i^a δE^i_a
       = −∫π_std^(ij)δq_ij + δG,
    G=(1/(gβ))∫ Γ_i^a E^i_a .
Indeed K_i^a δE^i_a=−g π_std^(ij)δq_ij for the compatible symmetric K/Θ orientation, because δE includes the metric determinant trace and the inverse triad variation. The integrated E·δΓ is an exact spatial boundary term zero on the closed regular Gauss torus; the remaining Γ·δE is δG. This is a transformation of the actual canonical potential, not a replacement of the physical Hamiltonian. Spin-connection reconstruction is evaluated in the same smooth triad gauge on both graph and continuum; G may depend on that chart, but its endpoint subtraction leaves the invariant ADM principal functional just proved.

Take the actual exact-Gauss initial geometry produced by the general local lift and one TRUE positive Gaussian graph trajectory, propagated through T_μ=c log(1/μ) from the same launch. Its classical finite-graph principal action is
    I_μ^AB(t)=∫₀ᵗ [θ_μ(ż_μ(s))−H_μ(z_μ(s))] ds ,
using the ORIGINAL physical positive symbol H_μ=Σ h_v on the full regular unfiltered orbit, not a separately fitted graph metric action. At t=T_μ reconstruct the actual normalized metric γ_μ, coframe connection Γ_μ from the regular geometric stencils, and G_μ=μ³/(gβ) Σ Γ_μ·E_μ. Define the graph renormalization by its actual endpoints
    I_μ^ren(T_μ)= I_μ^AB(T_μ)−G_μ(T_μ)+G_μ(0)
                             −F_(T_μ)(γ_μ(T_μ))+F_0(γ_μ(0)).
In F use the ordinary bounded regular spatial Riemann-sum/stencil estimators of Vol and intrinsic curvature. The counterterms are evaluated from the true graph geometry at those actual times, not from an unavailable intermediate exact continuum metric.

The prior original graph stability gives uniform comparison of normalized A/a and J/a² and their needed fixed derivatives to the true smooth continuum; their actual time derivatives obey the same consistency estimate by evaluating the complete normalized vector field, on a spare strip. Rewriting the canonical action density,
    A·J̇ = a³ (A/a)·[d(J/a²)/dt+2h (J/a²)],
shows that an error in these normalized comparisons is amplified by at most a³. The true original physical H density has the same physical a³ factor in the exact expanding-variable derivation; alternatively its conserved mass values agree at launch up to resolving error. At the previous selected T_μ the integrated action error is bounded by constants times
    ∫₀^(T_μ) a³(s)[ μ exp(Ks) + μ a(s) ] ds →0,
using the already reserved μ exp(KT_μ) a(T_μ)^4→0 and μa(T_μ)^4→0 (enlarge the finite K before choosing c if additional probes require it). Smooth Riemann-sum errors are of the same or smaller order. The same comparison controls F endpoint errors after their at-most a³ factors, and G endpoints have at most the a² normalized factor and the regular compatible-connection derivatives. Canonical/geometry parameter derivatives obey the analogous estimates on a smaller complex parameter neighborhood. Therefore the genuine original graph renormalized real principal action I_μ^ren(T_μ) converges to the finite continuum I_ren,∞, and the canonical generating-functional variation has the same limit. Initial total size/density and matter masses are fixed in these regular histories; no increasing artificial physical box is used, only the actual expanding continuum evolution.

The fixed-graph regular physical semiclassical propagator has this original classical Hamilton principal phase, in the specified canonical chart, as its principal action along localized packets. Thus the above comparison identifies the normalized principal-phase functional relevant to the true quantum propagation. It does NOT assert convergence of exp(i I_μ^ren/h_μ) as an absolute complex number for arbitrary h_μ: a resolving classical action error divided by h_μ can be large, and actual FIO subprincipal/Maslov phases must be accounted for in a full phase comparison. An exact canonical endpoint differential changes the principal generating-function representation in the usual way, not the physical unitary. Bounded relative-phase tests of genuine original metric/constraint pulses are those separately established in the previous Weyl results. This packet supplies the finite real generating action and its complete first variation without pretending that an uncontrolled c-number cancellation proves a full quantum scattering matrix.

**Verification scope:** Stock Lean checks the true canonical scale-algebra cancellation, exact scalar-constraint removal of the material-mass phase, triad/metric one-form trace identity, and the integrable expansion/canonical-mesh power budgets. The Hamilton variational identity, analytic future convergence, compatible Γ boundary term and original graph physical principal action comparison are analytical as detailed above.
