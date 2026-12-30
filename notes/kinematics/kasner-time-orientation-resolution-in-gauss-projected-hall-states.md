[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Quantum resolution of expanding versus contracting Kasner holonomies

In a genuine finite-graph Ashtekar–Lewandowski Hilbert space, classical identifiability by small contractible loops does not by itself imply that one quantum preparation can reveal the branch. The two time-reversed nonflat Kasner data have the same leading curvature. On the explicit three-loop state below the sharp separation scale of the heat *variance time* is the sixth rather than the fourth power of the loop's spatial size. There is an intermediate window in which curvature is well resolved but the two physical alternatives have trace distance tending to zero, even for an optimal collective measurement on this state.

## Actual graph and Gauss-invariant preparations

Use the same marked equal-size loops as the preceding classical readout. Let f be the 12 plaquette, g_+,g_- the 31 plaquettes displaced respectively ±ε e1 and carried back by straight tree connectors. As joint based group words these have independent Haar coordinates: each rectangular cycle contains an open subedge appearing in it exactly once and in neither other word, so condition on all other subedges and integrate these three distinct Haar variables. Thus pullback is an isometry from L²(SU(2)³,Haar³) to the ordinary AL graph. All three transform by a *common* conjugation at the basepoint. This graph's actual centered matrices for B=±γK are denoted G_i^±; the two signs now label the two gravity data, not the two positions.

For group metric |τ_v|=|v| take the heat kernel k_t of (1/2)Δ with normalized Haar measure. Use the positive real-center packet ψ_G(Y) proportional to ∫dk ∏_{i=1}³ k_t(Y_i⁻¹ kG_i k⁻¹), normalized in the preceding space. It is a pure gauge-invariant vector prepared directly on the three independent cycle variables. This is not a claim that an independently chosen heat Hamiltonian on every original sharing edge gives the same state, nor is it a projectively consistent continuum preparation. The real centers encode the classical holonomy, not a joint nonzero classical flux selection. For the general compact-group heat packet see [B. Hall, JFA 1994](https://www.sciencedirect.com/science/article/pii/S0022123684710640). Convolution and invariance of Haar give the **exact normalized overlap**

    ⟨ψ_G,ψ_H⟩ = I(G,H)/√[I(G,G)I(H,H)],
    I(G,H)=∫_(SO(3)) ∏_i k_(2t)(G_i⁻¹ R(H_i)) dR,

where R denotes inner conjugation and the SO(3) Haar is normalized. Positivity permits estimates without cancellations. No independent rotation of different loops is allowed.

## Asymptotic quantum distance and its coefficient

Write a=γK e1,b=γK e2,c=γK e3, F=a×b, G=c×a, and suppose det K≠0. In logarithmic coordinates at identity the centers are ε² U_i ± ε³ V_i+O(ε⁴). The common leading triple and the odd coefficients are

    U=(F,G,G),     2V_1=(a+b)×F,
    2V_2=(c+a)×G + 2a×G,     2V_3=(c+a)×G − 2a×G.

The commutator series log(e^Ae^Be^-Ae^-B)=[A,B]+[A+B,[A,B]]/2+O(ε⁴) gives the first terms; conjugation at ±εe1 accounts for the opposite shifts. Define the actual orbit-normal squared sign separation

    D²=min_w Σ_i |2V_i−w×U_i|²
      =8|a×G|² + [2|F|²|G|²/(|F|²+2|G|²)] [a·(b−c)]²/|a|² >0.

Indeed subtracting the two G residuals isolates 8|a×G|², independent of any w. The remaining minimization is a weighted least-squares distance to the two straight lines a+b+R F and a+c+R G in w-space, with weights |F|² and 2|G|². The closest displacement is along F×G=−a det(a,b,c); a weighted point between the feet attains the stated excess. For the vacuum principal values represented by a=(2,0,0), b=(0,2,0), c=(0,0,−1), D²=128.

As ε→0,t=t_ε→0 with t≪ε⁴ (leading curvature resolved), the actual normal pure-state overlap has the three regimes

    t/ε⁶→0: overlap→0.
    t/ε⁶→c₀ in (0,∞): overlap→exp[−D²/(4c₀)].
    t/ε⁶→∞: overlap→1.

Hence optimal one-copy trace distance at the threshold is sqrt(1−exp[−D²/(2c₀)]); it goes to 1 or 0 in the separated or unresolved regimes. With the convention t=s_ε ε these scales are s_ε~ε⁵ for sign and s_ε~ε³ for curvature. In the interval ε⁵≪s_ε≪ε³ all measurements on the two stated pure AL vectors become unable to tell expansion from contraction, even while both curvature axes are well determined. This is a limit of one family of preparations, not a fundamental lower bound for every conceivable squeezed state or repeated sampling.

## Why the orbit integration really gives those three limits

All group arguments tend uniformly to the identity before optimizing R. For |X|,|Y|=O(ε²), the relative logarithm differs from Y−X by O(ε²|Y−X|); this follows by smoothness of BCH and its exact vanishing at X=Y. The small-time heat kernel there is the local Gaussian exp(−dist²/(4t)) at time 2t with smooth nonzero prefactor tending to a common constant and exponentially suppressed nonprincipal images. This can also be seen from the periodized SU(2) radial heat kernel. Crude two-sided Gaussian bounds on a fixed identity neighborhood suffice outside the threshold.

The joint leading triple (F,G,G) has trivial stabilizer in SO(3) because F and G are independent. On the compact rotation group Σ|U_i−RU_i|² is bounded below by c dist(R,I)², from injectivity of its infinitesimal orbit map at I and compactness away from I. For either self-overlap, effective rotations therefore have width b_ε=√t/ε²; its integral after the three universal heat prefactors is asymptotic to a common positive constant times b_ε³. At finite t/ε⁶, use R=exp(b_ε w×) in the Haar integral. The scaled discrepancies at each i tend to 2V_i/√c₀−w×U_i. A Gaussian in w provides domination (bounded centers shifts); the self-pairs have no shift. Completing the nonsingular three-dimensional Gaussian and dividing by the self-normalizations gives exp[−D²/(4c₀)]. When t/ε⁶→∞ but t≪ε⁴, the same rescaling has zero shift since ε³/√t→0 and yields one.

For t/ε⁶→0, uniformly in R the joint discrepancy is ≥c ε³ in norm: otherwise the orbit coercivity puts R within O(ε) of I; take a convergent subsequence of (log R)/ε and obtain a zero residual, contrary to D>0. On the ball dist(R,I)≤C ε, the cross integral is bounded by a constant times ε³ exp(−c ε⁶/t), apart from the universal heat prefactors. Outside this ball, choose C large so the discrepancy is bounded below by c' ε² dist(R,I); a Gaussian tail there is O(b_ε³ exp(−c'' ε⁶/t)). Dividing by the self-overlap bounds, the first term loses only the polynomial (ε³/√t)³ and still tends to zero. This argument does not assume an unjustified uniform relative Taylor expansion of exponentially tiny off-center kernels.

There is an actual simple readout in the well-separated regime: use W=tr(Y_1Y_2)/2−tr(Y_1Y_3)/2. Its two centered values are opposite at order ε⁵, with leading magnitude |a|²|det(a,b,c)|/2. On the projected state its position coordinates are within O_probability(√t) of the common gauge orbit. One proof expands |ψ|² as a positive mixture indexed by two conjugations; their relative displacement is O_probability(b_ε) by the self-overlap estimates. Conditional on them, each position is a heat-bridge midpoint with endpoints O_probability(√t) apart and lies within O_probability(√t), by the same near-identity Gaussian and convolution denominator. Near these centers the derivative of each normalized trace of a product is O(ε²), since the two factors are both within O(ε²) of identity. The fluctuation is therefore O_probability(ε²√t+t)=o_probability(ε⁵). Thus the sign of a **single gauge-invariant closed Wilson difference** separates the two options when t≪ε⁶; this is not merely an existence statement about the optimal POVM. On the vacuum rank-one branch all the contractible centers coincide with identity and the two finite-graph states are identically equal at every t.

**Native boundary.** ALTTKasnerHallDistinguish reuses the previously checked actual quaternion source, verifies the adjoint rotation, orbit-normal residual and line-normal polynomials, completes the weighted square, and evaluates the explicit physical D²=128 example. Group heat-kernel asymptotics, pure-state fidelity and the single-shot asymptotic readout are analytic, not a kernel-verified infinite family of probabilities.
