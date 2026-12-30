[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The calibrated zero-rigging does not depend on which finite scalar clock window performs it

A genuine potential ambiguity in the [positive-band rigging](lqc-calibrated-positive-whole-band-rigging.md) is the energy-dependent **unitary** relating the positive square-root spectral frames of different finite-clock preparations. A frame could in principle rotate without any limit when its measurable spectral density becomes ill-conditioned near zero. Here the original one-dimensional countable volume operator rules that out: two normalized true-clock frames differ from the identity in Hilbert–Schmidt norm by O(E). The operator-norm conditioning of the unknown positive spectral density is not used.

Fix U and use the physically defined raw mismatch b(z;F) in the [whole-band reduction](lqc-entire-band-one-clock-anchor.md). For two possibly disjoint bounded scalar intervals and any bounded local preparation maps L_a,L_b with b(0;L_i ξ)=ξ, write J_i(z)ξ=b(z;L_i ξ), and let

    B(z)=J_a(z)⁻¹ J_b(z),         B(0)=I.

All constants below can depend on the chosen fixed finite clock intervals, the maps and the physical parameters; no minimum eigenvalue of a volume cutoff is available.

## Why this chart change is Hilbert–Schmidt in the actual lattice

At every scalar time t in a fixed compact interval the fixed-trace variation of the homogeneous position has

    ∥D [P_{t,bar z}−P_{t,0}]∥_{Z₀→K} ≤ C_I |z|.

Indeed the actual scattering derivative is driven by an integrable τ⁻² K-valued source and hence gains one **strong** volume degree (the [weak Volterra theorem](lqc-weak-right-observability-and-spectral-variation.md)); the same analytic bound holds in operator norm on small complex disks. All original clock transformations are bounded on I. In the actual normalized basis of the countable physical lattice D⁻¹ has singular values 1/(dn), so ∥D⁻¹∥_HS²=d⁻²Σ n⁻²<∞. At each time factor the difference through D⁻¹. Integrating the squared Hilbert–Schmidt norms over I, or interchanging the positive integral with an orthonormal basis sum, proves that P_{I,bar z}−P_{I,0}:Z₀→H_I is Hilbert–Schmidt of norm ≤C_I|z|. Analyticity as an ideal-valued map follows from the analytic strong-gain Volterra series and the same uniform factorization. Since b(z;F)=C P_{I,bar z}*F, multiplication by bounded preparation maps and inversion near I give

    ∥J_i(z)−I∥_HS ≤ C_i |z|,            ∥B(z)−I∥_HS ≤ C_{ab}|z|.

This gain is not automatic for an arbitrary fiber dimension/degeneracy distribution. It used the physical volume ladder, with both sign traces but no additional falsely replicated volume degeneracy.

## The polar frame, without a condition-number assumption

On the positive energy band the two true anchor densities satisfy S_b(E)=B(E)*S_a(E)B(E) a.e.; this is the exact spectral projection formula tested on the anchor b. The unitary W(E) in the polar decomposition S_a(E)^{1/2}B(E)=W(E)S_b(E)^{1/2} maps the b spectral coordinates into the a ones on every state, by cyclicity. The factors are injective with dense range. It is **not** justified simply to apply a Lipschitz inverse bound to S_b⁻¹ᐟ².

Here is a uniform relative polar bound. For bounded positive injective P with dense range, and B=I+H with ∥H∥<1/2 and H Hilbert–Schmidt, the polar unitary of PB satisfies ∥polar(PB)−I∥_HS≤4∥H∥_HS. First replace P by P+δI and vary Y_s=(P+δI)(I+sH)=V_s Q_s over 0≤s≤1. This is an invertible path. With F_s=(I+sH)⁻¹H, Y_s'=Y_s F_s. The differentiable polar decomposition gives the skew K_s=V_s*V_s' solving

    K_s Q_s+Q_s K_s= Q_s F_s−F_s* Q_s.

Differentiability here follows by analytic functional calculus at each invertible positive Gram, or differentiate the positive square root using its convergent resolvent integral. On the Hilbert space of Hilbert–Schmidt operators, left and right multiplication by Q_s are commuting positive operators. Their respective joint-spectral multipliers p/(p+q) and q/(p+q) are contractions. Thus the solution has ∥K_s∥_HS≤2∥F_s∥_HS≤4∥H∥_HS independent of δ and of any conditioning. Integrate V_s'=V_s K_s, starting from I. As δ↓0 the regularized final unitaries converge strongly to polar(PB): the moduli converge in norm, and the convergence follows first on the dense range |PB| and then everywhere by boundedness. Lower semicontinuity of Hilbert–Schmidt norm under strong convergence (Fatou on a basis) finishes the proof.

Taking P=S_a(E)^{1/2}, H=B(E)−I proves ∥W(E)−I∥_HS≤C_{ab} E for a.e. sufficiently small E>0. Consequently requiring an **essential right norm-limit** f(0+) in the calibrated positive-band representation defines the *same near-threshold test class* in every normalized finite-clock frame; the right endpoint vector itself is identical. Away from zero require bounded energy support, allowing arbitrary states separated from the threshold as before. The resulting ordinary half-mass positive physical inner product and the calibrated channel actions are independent of where the scalar reference observation was made. The statement fixes the same U and the same raw volume-channel normalizations; it does not claim independence of physically different self-adjoint boundary reflections or equality to the uncalibrated two-sided density.

## Unprocessed anchor measurements compare even on the signed threshold band

For E>0, (1) in the positive-band density proof gives ∥S_a(E)∥≤C E⁻¹ᐟ², hence ∥S_b(E)−S_a(E)∥_HS≤C_{ab}√E despite the density itself being potentially unbounded. For the signed projection measure, even where a negative-energy density is unknown, there is a stronger-than-pointwise consistency. For every Borel S⊂[−r,r],

    ∥Σ_b(S)−Σ_a(S)∥_HS ≤ C_{ab} r^{3/2}.

Indeed insert B(z)=I+Σ_{k≥1} B_k z^k into the exact anchor projection expression. Each nonconstant coefficient is Hilbert–Schmidt with the Cauchy bound ∥B_k∥_HS≤Cρ^(−k) for fixed ρ>r. The norm of ∫_S E^j dΣ_a(E) is ≤r^j ∥Σ_a([−r,r])∥≤C r^{j+1/2}, by the [true displaced-resolvent estimate](lqc-two-sided-threshold-and-fractional-rigging.md). Every term left after subtracting the constant term contains at least one nonconstant coefficient. Bound that one in Hilbert–Schmidt norm, all others in operator norm, and sum the geometric majorants. Thus even if the bare normalized signed densities themselves have no limits, their **difference** on the symmetric threshold window is O(√r) in Hilbert–Schmidt norm after dividing by 2r. In particular a finite weak, strong or norm limit for one normalized clock anchor gives exactly the same limit for the other.

Targeted Lean 4.37.1 `LQCExponentialClockAnchorIndependence.lean` checks the original inverse-volume summability majorant, relative polar Sylvester weights and contractions, and signed-window comparison exponent. Analyticity in the Hilbert–Schmidt ideal, operator spectral measures and the polar functional calculus are analytic.
