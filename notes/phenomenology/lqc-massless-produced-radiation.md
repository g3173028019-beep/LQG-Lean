[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine produced scalar radiation on the actual kinetic LQC bounce: exact asymptotic stress difference and failure of eternal spectator consistency

The earlier mode analyses hybrid-massless-tensor-legendre-ir.md and massless-tensor-ultraviolet-stokes.md established nontrivial in/out tensor scattering for the original dressed and hybrid prescriptions on the effective pure kinetic LQC background. Here we consider an ordinary *minimally coupled massless scalar spectator*, not a gravitational-wave stress tensor. Its exact canonical mode equation on the same physical metric coincides with the dressed-metric tensor equation μ″+(k²−a″/a)μ=0. This allows us to turn the actual nonzero mode production into a rigorous scheme-independent renormalized matter stress difference. In the pure kinetic universe this difference cannot stay a small fraction of the driving matter density indefinitely, even if it starts very small. We do not insert it into an unverified backreacted LQC Friedmann equation or assume the exact asymptotic kinetic solution persists once radiation becomes significant.

## 1. Actual metric, normalized modes and fixed-state comparison

The exact standard LQC massless bounce is
    a=a_B(1+x²)^(1/6), x=t/t_B,
    t_B=(24πGρ_c)^(-1/2), ρ_φ=ρ_c/(1+x²),
with conformal time dη=dt/a chosen odd about the bounce. Thus at either tail a²=A∞|η|+O(1), a′/a=1/(2η)+O(|η|^-2), and −a″/a=1/(4η²)+O(|η|^-3) with differentiated estimates. For real minimally coupled massless scalar φ, canonical μ=aφ has actual mode equation
    μ_k″+[k²−a″/a] μ_k=0,
with normalization μ_k μ̄_k′−μ_k′ μ̄_k=i. The in/out modes are the exact positive Jost waves μ_k^{in/out}∼e^(−ikη)/√(2k) at past/future infinity respectively. Because the geometry is time symmetric and real, these states are related by time reflection combined with complex conjugation. They are the whole-trajectory asymptotic Jost states on spatial ℝ³, not imposed instantaneous vacuum prescriptions. The previous exact analysis gives
    μ_k^in=α_k μ_k^out+β_k μ̄_k^out, |α|²−|β|²=1,
with β=O(1+|log k|) in the infrared for this same dressed canonical mass, and in dimensionless K=k t_B/a_B,
    β ∼ −2i cos(3π/10) e^(−2DK), D=∫₀^(π/2) cos^(2/3)v dv
in the ultraviolet from the actual inverse-square complex-bounce scattering. The needed consequences are uniform exponential ultraviolet suppression and a nonzero open set of mode production. The latter is already guaranteed by the nonzero sharp ultraviolet coefficient (independent infrared analysis gives nonzero production as well). In particular all polynomial ultraviolet differences of two-point functions converge, so under the usual vacuum regularity of the asymptotic Jost modes the stress difference is an unambiguous smooth state-dependent quantity. Even without choosing a convention for finite curvature counterterms, this difference has no such ambiguity.

For any two admissible Hadamard states of the same free field the difference of renormalized stress tensors is obtained by applying the ordinary classical quadratic stress differential operator to their smooth two-point-function difference; state-independent local subtractions cancel. In this case the usual FLRW mode formula can be derived directly from the minimally coupled action: write ℋ=a′/a. For a normalized mode μ, the unrenormalized density/pressure integrands (with state difference understood) in the comoving frame are
    ρ = (4π² a⁴)^(-1)∫ dk k² [|μ′−ℋμ|²+k²|μ|²],
    p = (4π² a⁴)^(-1)∫ dk k² [|μ′−ℋμ|²−k²|μ|²/3].
These are merely the standard scalar T_ab evaluated on the true effective metric; see also the general Hadamard framework and FLRW mode expressions in [Meda–Pinamonti–Siemssen, arXiv:2007.14665](https://arxiv.org/html/2007.14665). No renormalized stress for metric tensor perturbations is inferred from this scalar expression.

## 2. Uniform future modes and dominated state-difference integrals

For the out modes write U_k=μ_k^out, D_k=U_k′−ℋ U_k,
    E_k=|D_k|²+k²|U_k|², Z_k=D_k²+k²U_k²,
    P_k=|D_k|²−k²|U_k|²/3, Y_k=D_k²−k²U_k²/3.
The actual modewise difference in the square bracket of energy is exactly
    2|β|² E_k + 2 Re(α β̄ Z_k),
and the pressure difference similarly with P_k,Y_k. This is algebraic from |α|²−|β|²=1, including the anomalous pair-coherence term, not a prescription to count particles and omit interference. We show that the actual future limit of the integrated differences is radiation even though finite-time interference is present.

For k≥1, on any sufficiently late η≥S, the ordinary oscillatory Volterra equation for the out wave and ∫_S∞|a″/a|<∞ give
    |U_k|≤C k^-1/2, |U_k′|≤C k^1/2 .
This follows by the unweighted exponential-normalized sine kernel bounded by 1/k, its differentiated cosine kernel and the common factorial bound. Since ℋ bounded there, the four quadratic expressions are O(k) uniformly in η≥S. The actual β UV bound makes k²(|β|²+|αβ|) times this uniform bound integrable.

The infrared near a fixed future half-line needs slightly more care since a″/a has a critical inverse-square conformal tail; a simple k^-1 Volterra estimate here would not be uniform. For k≤1 use the true asymptotic differential equation
    U″+[k²+1/(4η²)+Q(η)]U=0, Q(η)=O(η^-3).
Its reference normalized out mode is a constant phase times √(πη)/2 H₀^(2)(kη). Use weight w_k(η)=√η(1+|log(kη)|) for kη≤1, k^-1/2 for kη≥1. The two independent Bessel reference waves give the Green kernel bound, for S≤s≤t≤1/k,
    |G_k(s,t)|≤C √(st)(1+log(t/s)).
This follows either from the J₀,Y₀ representation, where the difference of the logarithmic terms cancels the common log k, or their convergent small-argument expansions: Y₀(z)=(2/π)J₀(z)log z plus an analytic bounded series, and J₀ bounded. The exact derivative version in s has √(t/s) in place of √(st), with the same log factor (differentiate the analytic series and the √s factor). Therefore the weighted Green ratio |G_k(s,t)| w_k(t)/w_k(s) is ≤C t(1+log(t/s)) in this region, since |log kt|≤|log ks|. Its product integral with |Q(t)|≤C t^-3 is O(1/s).

When s≤1/k≤t, large-argument bounded-reference estimates give Green bound C w_k(s)k^-1/2, hence weighted ratio C/k and error integral O(k)=O(1/s). When 1/k≤s≤t the usual oscillatory ratio is again C/k, yielding O(1/(ks²))=O(1/s). The derivative versions use w'_bound(s)=s^-1/2(1+|log ks|) for ks≤1 and k^1/2 otherwise, giving the same integral operator bounds. Thus on a sufficiently large fixed S the weighted Volterra operator for Q has uniform norm less than one; the out solution defined by the reference Jost wave and this Volterra equation has the exact bounded estimates
    |U_k(η)|≤ C w_k(η), 
    |U_k′(η)|≤ C [η^-1/2(1+|log kη|)] if kη≤1,
                 C k^1/2 otherwise,
for all η≥S and 0<k≤1. Its asymptotic normalization agrees with the actual out mode. Since ℋ=O(1/η), when kη≥1 all four energy/pressure expressions above are O(k). When kη≤1 they are bounded by C η^-1(1+|log kη|)^2, hence by C_S(1+|log k|)^2 for η≥S≥1. The actual |β|=O(1+|log k|) and |α|=√(1+|β|²) give a single integrable infrared majorant k² times a fixed power of (1+|log k|). This provides convergence and a uniform integrable majorant of the *state-difference* energy and pressure integrals without applying an infrared expansion at arbitrarily late mode time.

## 3. Exact late produced stress from both diagonal and coherence terms

For each fixed positive k, the Jost asymptotic and its derivative give
    E_k→k, Z_k→0,
    P_k→k/3, Y_k=−(2k/3)e^(−2ikη)+o(1)
as η→+∞; the last remainder is pointwise for each k. The first two facts use exact cancellation of the leading plane-wave terms in the energy anomalous correlator. The pressure anomalous correlator does have a leading oscillatory term; it cannot simply be dropped mode by mode. But its weighted amplitude k³α β̄ is integrable by the established IR/UV scattering bounds, and its continuum integral tends to zero by the Riemann–Lebesgue lemma. The remaining difference between Y_k and the displayed oscillatory leading term is handled by the common integrable majorant. Dominated convergence therefore proves the exact late limits
    a⁴(ρ_in−ρ_out) → C_prod,
    a⁴(p_in−p_out) → C_prod/3,
    C_prod=(1/(2π²))∫₀∞ k³ |β_k|² dk ∈(0,∞).
This result establishes that the actual state-dependent produced stress tends to ordinary radiation at the level of the renormalized stress difference, including the exact pair-coherence contribution. It is not just a positive occupation number statement. The constant is strictly positive by actual nonzero β and its continuous mode scattering; its finiteness follows from both ends. Green estimates and the exponentially small UV β also show the two-state difference remains finite at any fixed finite time (smooth compact-time transfer of modes adds only polynomial wave-number factors). The equality for the renormalized difference holds identically regardless of finite local curvature-squared choices.

In dimensionless K=k t_B/a_B this constant scales as
    C_prod=(a_B/t_B)^4 (1/(2π²))∫₀∞ K³ |β(K)|² dK,
with a universal positive dimensionless integral in the exact specified bounce. No numerical evaluation is required for the following physical conclusion.

## 4. Consequence for physical eternal kinetic-bounce consistency

Because the actual massless driving scalar density is stiff matter, ρ_φ∝a^-6, the produced in/out difference is asymptotically slower,
    (ρ_in−ρ_out)/ρ_φ
      ∼ [C_prod/(ρ_c a_B⁴)] (1+x²)^(1/3) → +∞
on the expanding branch. This is a renormalization-independent result even if the source is initially extremely small. In particular no prescription for finite local vacuum stress can make *both* of these physically distinct in/out states uniformly negligible compared with ρ_φ at late time. More specifically, use the exact time-reflection symmetry: if the actual chosen in-vacuum is a negligible stress spectator compared with the kinetic background on the remote contracting branch (the condition needed to justify its prescribed incoming pure-kinetic geometry), then the exact reflected out-vacuum is negligible in the same sense on the remote expanding branch under the same covariant renormalization. The positive difference limit then forces the physical evolved in-vacuum itself to cease being negligible on that expanding branch, with leading radiation relative dominance proportional to x^(2/3). This conditional statement avoids assigning the full out vacuum an unverified absolute stress asymptotic but shows the two-ended matter-consistency obstruction sharply for a common physically motivated vacuum normalization.

In regimes where the produced fraction is initially tiny, the large-time extrapolated crossover scale from this exact test-field calculation is |x| of order (ρ_c a_B⁴/C_prod)^(3/2); this is a diagnostic for the need to change the background treatment, not a predicted event time of the self-consistent geometry. For independent identical spectator species the state-difference constant adds linearly. Even if all finite curvature terms were adjusted, this late radiation difference cannot be subtracted away because it is state-dependent (and the identical local counterterms cancel between the two states). If backreaction is eventually included, the asymptotic background generally cannot remain the same eternal pure stiff matter solution in both temporal directions with this actual incoming vacuum. This does not prove that the local quantum bounce fails, nor derive a corrected modified Friedmann equation, nor replace the exact mathematical scattering problem which remains well-defined on the prescribed background. The result concerns ordinary minimally coupled matter and cannot automatically be transferred to an effective gravitational tensor stress definition.

Proof status: LQCMasslessProducedRadiation.lean checks finite normalization/coherence, positivity and dilution exponent algebra. The full stress-state difference, weighted Bessel/Volterra estimates and late radiation limit are analytic in this note plus the prior exact IR/UV scattering notes.
