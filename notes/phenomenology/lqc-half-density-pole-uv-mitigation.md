[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# LQC maximum-Hubble density: holonomy-specific cancellation of a pressure-pole UV obstruction

Primary source and model are exactly the preceding packet: Singh arXiv:0901.2750, Eqs.(7),(9),(10),(21),(22), https://arxiv.org/pdf/0901.2750. This investigates a *different physical mechanism*, not a scan over regular parameters: at ρ_s=ρ_c/2, the actual LQC holonomy factor in the Raychaudhuri equation has a simple zero exactly where matter pressure has a simple pole. The curvature and test-field UV behavior qualitatively change. We derive the precise cancellation and the finite-energy criterion in this otherwise singular source matter branch.

## 1. Exact holonomy cancellation while matter remains inextendible

Use the actual source pressure model with fixed B>0, 0<α<1, A=−Bρ_s^(1−α), now ρ_s=ρ_c/2. As before let ξ=ρ−ρ_s and

    H_s=√[(8πG/3)ρ_s(1−ρ_s/ρ_c)]>0,
    ρ+P=C/ξ+D0+O(ξ),    C=Bρ_s^(α+1)/(1−α)>0.

Expand the analytic positive-density numerator and simple denominator of the actual source rational power expression at ρ_s. The finite part relative to the residue is the logarithmic derivative of the numerator minus D''/(2D') for the denominator. Explicitly

    D0/C=(2α−1)/ρ_s−(α−2)/(2ρ_s)=3α/(2ρ_s)>0.

The conservation equation gives the same finite future endpoint t=0, ξ=√(6H_sC)√(-t)+O(-t) on the expanding branch. As in the preceding generic pole packet the same matter cannot continue through ξ=0 with continuous positive H, because d(ξ²)/dt→−6H_sC. But here the actual LQC Raychaudhuri correction is *exactly* 1−2ρ/ρ_c=−2ξ/ρ_c. It cancels the pressure singularity:

    H_dot = (8πG/ρ_c)[C+D0 ξ+O(ξ²)].

Thus H_dot has the finite one-sided limit (8πG/ρ_c)C; curvature is finite, and its derivative has a genuine square-root cusp. The geometric continuation can now be C² with a and its first two derivatives matched. This is a real holonomy-specific mechanism, absent from the usual classical flat Friedmann Raychaudhuri equation on the same barotropic pressure-pole branch.

In conformal time η at the cusp the ordinary minimal scalar potential is

    V(η)=a''/a=a²(2H²+H_dot)
         = V_s + J_- √(-η) + O(|η|),   η<0,
    J_- = (8πG/ρ_c) a_s^(5/2) D0 √(6H_sC)>0.

Here Friedmann has stationary H at ρ_s and H² differs from H_s² only by O(ξ²)=O(|t|), so its analytic term cannot modify J_-. The expansion is analytic in √(-η) as before. Choose a positive C² metric continuation whose right potential matches V_s and has V=V_s+J_+√η+O(η), with sufficiently regular remainder derivative (e.g. another convergent Puiseux expansion or smooth right side with J_+=0). Smoothly join outside the local experiment to constant scale factors, as in the prior packet; no claim of global same-matter dynamics.

## 2. Exact high-frequency evolution beyond the rough Born remainder

The potential is bounded and continuous with V'∈L¹. Ordinary minimal scalar u''+[k²−V(η)]u=0 again has unique mode evolution through the point, but the previous generic L¹ Volterra remainder O(k^-2) alone is insufficient for the improved UV energy convergence. Use instead the *exact* instantaneous oscillator basis for k²>sup V, with

    ω(η)=√(k²−V(η)),     θ'=ω,
    u=(α e^-iθ+β e^iθ)/√(2ω),
    u'=−i√(ω/2)(α e^-iθ−β e^iθ).

This is a change of variables on the original second-order equation, not an adiabatic approximation. It yields almost everywhere

    α'=(ω'/2ω)e^(2iθ)β,
    β'=(ω'/2ω)e^(-2iθ)α,
    ω'/2ω = −V'/[4(k²−V)].

It remains valid across the cusp by absolutely continuous variables, because ω>0 and ω'∈L¹. The in-state α=1,β=0 has |α|²−|β|²=1; in the static out region these are the exact Bogoliubov coefficients up to constant phases. Let Q=||ω'/(2ω)||₁=O(k^-2). Grönwall or direct iteration gives β=O(k^-2) uniformly and α−1=O(k^-4). Also θ−kη differs by O(k^-1) on the compact interaction region, up to an irrelevant constant phase, since V is bounded and integrable. Hence

    β_k=−(1/(4k²))∫ V'(η) e^-2ikη dη + O(k^-3).

The stationary phase at the cusp is determined by

    V'(η)=−J_-/2 (-η)^(-1/2)+O(1) on the left,
    V'(η)= J_+/2 η^(-1/2)+O(1) on the right,

with bounded remainder of integrable derivative in the stated class. Applying the half-sided square-root Fourier transform from the preceding packet,

    β_k=√π/(8√2)[J_-e^iπ/4−J_+e^-iπ/4] k^-5/2+O(k^-3),

modulo the harmless overall phase. Thus the exact production satisfies

    |β_k|²=π(J_-²+J_+²)/(128 k^5)+O(k^-11/2).

There is no real right cusp coefficient that cancels the given left contribution, but the improved power makes both ultraviolet particle number ∫k²|β|² and ultraviolet produced energy ∫k³|β|² finite. In a finite spatial torus the nonzero ultraviolet modes obey the same conclusion (with the homogeneous infrared mode treated separately). Finite-volume Fock unitary implementability follows after handling finitely many small modes. This contrasts sharply with the generic interior density pole in the preceding packet, where number and energy both diverge. The difference is the *actual LQC Raychaudhuri zero*, not arbitrary smoothing of the left cusp.

## 3. Why the geometric matching regularity matters

If at this critical density one merely chooses an arbitrary C¹ metric continuation with a finite but different V(0+)−V(0-)=ΔV ≠0, the oscillator frequency has a jump at η=0. Continuity of u,u' across it gives the exact jump Bogoliubov coefficient

    β_jump = (√(ω_+/ω_−)−√(ω_−/ω_+))/2
           = (ω_+−ω_−)/(2√(ω_+ω_−))
           = −ΔV/(4k²)+O(k^-4),

up to phases. The continuous left/right variations have the O(k^-5/2) cusp asymptotic above, after separating the jump, so cannot cancel this slower leading term. Then number still has convergent UV tail, but energy diverges logarithmically. Matching a,a' and a'' (equivalently V) is thus necessary for the demonstrated ultraviolet finite-energy continuation within this finite-V, piecewise square-root/regular class. It is stronger than geodesic continuation and physically meaningful even though the original singular prescribed matter cannot itself continue.

No Hadamard regularity, infrared finite energy in all states, full quantum dynamics, or universal perturbation backreaction conclusion is asserted. The exact calculation identifies the special LQC holonomy cancellation and the relevant metric regularity for ultraviolet transfer of the specified ordinary test field.

Lean boundary: LQCHalfDensityPoleUVMitigation.lean consists of finite exact half-density cancellation and coefficient identity. The physical cusp expansion and exact mode/Fock analysis are analytic proofs.
