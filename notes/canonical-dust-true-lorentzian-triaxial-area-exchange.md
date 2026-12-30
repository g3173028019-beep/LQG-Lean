[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The genuine nested Lorentzian term transports directed face area in a triaxial, strictly timelike HLL gravitating clock

The signed curvature on an orthogonal, homogeneous, genuinely anisotropic graph contains a resonance absent from its Euclidean clover. At 1/p₁+1/p₂=2/p₃, with no two normalized face areas equal, the unmodified quantum dynamics transfers mean spatial area in the physical ratio (1,1,−2). It leaves both the sum of the three areas and the leading volume cost unchanged in its secular part. Unlike the half-period angular-code experiment, this is a measurable change of directional face *areas*, without using volume-only evolution as the observable. A separately derived bounded unitary amplitude sees it even though each individual high-spin packet has much larger area noise.

Fix one finite periodic cubic graph, N=n³, physical ħ₀, β>0 and Λ<0. Set h=1/j; normalized axis flux p_i>0 corresponds to physical face area jp_i. Use the Gauss-averaged coherent phase packets peaked on the full homogeneous diagonal initial data, taking the three connection angles θ_i genuinely independent, and evolve with either original [Han–Li–Liu](https://arxiv.org/html/2005.00883v3#S2.SS2) positive dust Hamiltonian including its full Lorentzian brackets. Throughout the principal orbit D_v=0 by the proper spatial half-turns, V_v>0 and C_v+(2Λ/κ)V_v<0 at large j; both dust choices are on the ordinary massive timelike branch. No external source changes Λ. The conclusions below distinguish the physical proper time τ=s/√j from the internal long variable s.

## Obtain a physical current from actual unitary evolution

Let v=√(p₁p₂p₃), B=β². The leading volume flow keeps p_i fixed and advances θ_i by Ω_i s, with Ω_i=−β|Λ|v/(2p_i). The actual subleading *positive-clock* scalar per cell in e=κH/(6N) units is, on this Λ<0 branch,
    e₀ = (1/(3Bv)) Σ_{i<j} p_i p_j sin θ_i sin θ_j
              [(1+B)(cos θ_j+cos θ_k)(cos θ_i+cos θ_k)/4−B] .
Here {i,j,k}={1,2,3}. This is the previously derived full diagonal restriction of the true Euclidean and nested Lorentzian words, not an independently chosen triaxial LQC prescription. The volume flow and full energy maintain diagonal symmetry; the relevant derivatives of the TOTAL scalar agree with derivatives of this reduction by the symmetry and summation argument in canonical-dust-positive-lambda-shape-floquet.md.

Write A_i for the physical mean of all standard original-link areas in direction i (sum divided by N). To avoid making an unproved global tail estimate for the unbounded A_i after evolution, use A_i^cap=h^(−1)f(hA_i), where f is a fixed smooth bounded cap exactly the identity near p_i. This is the usual directional area reading on the entire experiment tube; it has finite operator norm at each j. Every A_i commutes EXACTLY with all quantum vertex volumes. At fixed s,
    lim_(j→∞) [〈A_i^cap(s/√j)〉−〈A_i^cap(0)〉]
         = 3β ∫₀ˢ ∂_{θ_i} e₀(p,θ+Ωu)du .                              (1)
No leading Einstein-like center motion of p_i is being mislabeled as an O(1) physical current. The leading O(j) area does not move. This is the next, absolute O(1) response for fixed s.

For details consider E_h=U_V(s)*U_H(s), with both evolutions and their clock normalization defined in the preceding phase-revival packet. At fixed s its localized interaction-picture generator is a smooth semiclassical symbol, with scalar principal phase
    E_h=Op_h(exp(−i χ_s))+lower symbol orders,
    χ_s=[6N/(κħ₀)]∫₀ˢ e₀(p,θ+Ωu)du .
This is a genuine order-zero symbol expansion, not merely a norm limit on one ray: conjugate the smooth localized h-order Hamiltonian difference by the exact leading volume evolution, use bounded-time Egorov on a slightly larger Gauss tube, and solve the interaction-picture equation symbol by symbol. Every coefficient after the leading one is smooth there; the positive-root replacement is O(h^M) on the tube for arbitrary fixed M. The three independent source fluxes keep the Gauss PHASE orbit free modulo the ineffective center even if the connection base alone becomes reducible. Hence one may first propagate invariant symbols on the original graph before projection onto Gauss packets. No continuum propagation theorem is used.

Since U_V commutes with all A_i, the desired physical difference equals h^(−1) E_h* [f(hA_i),E_h]. Its leading finite symbol is ħ₀{p_i,χ_s} on this tube. The directional total-area flow preserves the diagonal data and translates its own θ_i. Here {p_i,θ_j}=κβ δ_ij/(2N), fixing both the factor and sign in (1). Higher-order symbols and cap derivatives outside the tube do not contribute. This calculation is why a leading coherent-state phase alone would not have justified an unbounded mean-area claim.

## A triad of frequencies and a nonvanishing ORIGINAL Lorentzian coefficient

Choose inverse areas proportional to 1,√2,(1+√2)/2. Then all frequencies are distinct; the only integer relation is proportional to m=(1,1,−2). An explicit Fourier expansion of the true three-pair expression gives the complex coefficient of exp(i m·θ) as
    (1+B)[−p₁p₂+p₁p₃+p₂p₃]/(192 B v) .
Indeed the (1,2) pair contributes from sin θ₁ sin θ₂ cos²θ₃; the other two come from sin θ₁ sin θ₃ cos θ₃ cos θ₂ and its x↔y counterpart, with the opposite signs. The Euclidean −B sin θ_i sin θ_j terms have zero coefficient at this mode. The full Laurent convolution of all three unoriented pair contributions, including both signs in each sine and each clover cosine, is directly evaluated by the finite kernel. On the actual resonance p₃(p₁+p₂)=2p₁p₂, so the possible cancellation does NOT occur. No higher multiple of m is supported because no single angle has frequency above two. Constant Fourier terms have no angle derivative. Thus the phase-dependent time average of e₀ is
    A_res cos φ,       A_res=(1+B)p₁p₂/(96 B v)>0,   φ=θ₁+θ₂−2θ₃ .
All other finite Fourier terms have nonzero beating frequency and their time integrals, along with all angular derivatives, are bounded independently of s on this fixed torus.

It follows for the actual unitary that the iterated secular current is
    lim_(s→∞) (1/s) lim_(j→∞) [〈A^cap(s/√j)〉−〈A^cap(0)〉]
          = −3β A_res sin φ · (1,1,−2) .                               (2)
The two same-metric launches with φ=π/2 and φ=−π/2 have opposite area currents. Both the sum of its entries and Σ_i Ω_i times the entries vanish. Thus a total-area readout and the first variation of the leading cosmological volume charge would miss it. Replacing the full original scalar by just the Euclidean clover eliminates it. Off all resonances of the finite Fourier support, (1) stays bounded for all s and the current divided by s tends to zero. If the metric is slightly detuned by δ=Ω₁+Ω₂−2Ω₃ while staying away from all the other finite resonances, its resonant contribution at fixed s is exactly
    −3β A(p) m_i s sin(φ+δs/2) sinc(δs/2),
where A(p)=(1+B)[p₃(p₁+p₂)−p₁p₂]/(96 B v) and sinc(x)=sin(x)/x. The rest is bounded uniformly on a small such neighborhood. The signal therefore distinguishes the physical inverse-area resonance inside a window of order 1/s rather than treating every slightly anisotropic configuration as exactly resonant.

## A bounded measurement avoids the large area sampling variance

Define G_i=−2N A_i/(κβ), and apply the bona fide unitary geometric pulse T_i(d)=exp(−i d G_i/ħ₀). At principal order it increases θ_i by exactly d while preserving all p; this follows from the above reduced Poisson bracket, not from an assumed external angle generator. Compare two ordered sequences U(s)T_i(d) and T_i(d)U(s) applied to the same physical Gauss packet. Their relative unitary is
    W_i(s,d)=U(s)* T_i(d)* U(s) T_i(d)
            =E_h(s)* T_i(d)* E_h(s) T_i(d)
since T_i commutes with the exact volume unitary. Each physical arm contains only forward true proper propagation and one physical area pulse. At fixed s and d its complex amplitude on the initial packet tends in norm to the scalar
    exp{−i [6N/(κħ₀)]∫₀ˢ [e₀(θ+d e_i+Ωu)−e₀(θ+Ωu)]du}.
This compares two neighboring regular original phase trajectories. One can read the relative phase against a controlled two-arm reference; it is not an assertion that an isolated global phase is observable.

Set d=u/s. With j→∞ first and then s→∞ the full bounded echo tends to
    exp{ i [6N/(κħ₀)] u A_res m_i sin φ }
on the resonance, and to 1 off it. All the nonresonant integrals AND their derivatives were bounded, so the infinitesimal pulse removes their residual, rather than retaining an unspecified bounded beat. The constant u can be chosen for a minus-sign Ramsey output at one regular resonance preparation and a plus sign for a detuned one. This bounded experiment requires no ability to distinguish a single O(1) area increment inside an O(√j) packet variance and does not require an auxiliary volume-only universe.

These are ordered limits. They imply arbitrarily many finite cycles of the secular effect for sufficiently large physical spins at that duration, and a slowly growing diagonal with s/√j→0 if desired. They do NOT establish permanent area drift, trapping for arbitrary fixed Planck spin, or the true nonlinear resonant pendulum on s∼√j. The latter needs uniform propagation through parametrically longer times and was not assumed here. This is a full constrained finite-graph measurement, not a new continuum Einstein three-wave instability.

**Verification boundary.** Std enumerates the resonant Laurent mode of the entire cubical Lorentzian expression from its signed factors, separately checks that it is absent in the Euclidean clover, and verifies its survival and area/energy balance on resonance. The interaction-picture symbol, proper-time quantum area transport and bounded full-graph echo are analytical.