[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual midpoint-lapse vacuum response: curvature-log term rather than a spurious quadratic divergence

Having constructed a shape-dependent leading vacuum energy counterterm for the actual full AL scalar coupling, the next issue is the effect of a spatially varying lapse. Here hold the true homogeneous flat spatial triad fixed and vary positive lapse, with its value at the physical face midpoint in each link gradient square. The exact scalar vacuum Hessian at constant lapse has a universal logarithmic ultraviolet divergence proportional to ∫(Δf)², with no Λ²|∇f|² term. This is a real response of the explicit finite geometry-coupled scalar Hamiltonian, and illustrates why its coherent vacuum energy cannot in general be represented by merely smearing a lapse-independent local volume counterterm. It does not say that the unaveraged constraint bracket fails or that ground-state minimization must remain linear in lapse.

## Exact finite physical lapse Hamiltonian

Use the previous true full AL geometry-controlled scalar Hamiltonian evaluated at homogeneous unit spatial scale a_i=1 (constant nonzero background triad, compatible weak-Kasner connection if desired). Normalize q_v,p_v as before. For a fixed real smooth mean-zero trigonometric polynomial f on the period-L torus let N_v=1+σ f(v) and N_(v+hi/2)=1+σ f(v+hi/2), σ small enough that lapse positive. In the true spectral geometry Hamiltonian these factors multiply kinetic/mass terms at v, and the physical area²/volume gradient term at its face midpoint. At homogeneous calibrated geometry this is exactly
 H_h(σ)= (1/2) Σ_v N_v(p_v²+m² q_v²)
          +(1/2h²) Σ_(v,i) N_(v+hi/2)(q_(v+hi)−q_v)² .
Every finite-lattice Hamiltonian has positive mass m>0 and a nondegenerate Gaussian vacuum. The unmodulated frequencies are ω_k=sqrt(m²+|hat k|²), hat k_i=2 sin(k_i h/2)/h, with k in the principal Brillouin band. Let E_h(σ) be its actual ground energy. For fixed h the positive quadratic forms vary smoothly and analytically near σ=0, so the ordinary second-order nondegenerate vacuum perturbation formula applies; equivalently one can differentiate the exact oscillator frequency trace. E'_h(0)=0 by translation invariance and mean-zero f.

## Pair channel identity with actual midpoint factor

Write f(v)=Σ_q f_q e^(iq·v), with physical torus momenta q and f_q normalized by torus average. In H'_h(0) the coefficient multiplying the ordered pair a_k† a_(k')† with k+k'=q modulo reciprocal lattice is
     B_h(k,k') = f_q [m²−hat k·hat k'−ω_kω_(k')]/[4 sqrt(ω_kω_(k'))].
Indeed a discrete gradient yields (e^(−ik_i h)−1)/h=−i e^(−ik_i h/2) hat k_i; the midpoint lapse phase cancels the combined half-edge phase. In this formula use the extended representative k'=q−k; if it lies across a Brillouin boundary, its frequency is periodic and the precise midpoint phase supplies the required sine sign. The creation index remains reduced modulo the Brillouin band. This identity would not hold unchanged for an arbitrarily one-sided lapse factor.

For any real lattice momenta a=hat k, b=hat k', exact finite algebra gives
    (m²+|a|²)(m²+|b|²)−(m²−a·b)²
      = m² |a+b|²+|a×b|² .
This is verified in Lean with the actual three-dimensional colorless gradient vectors. Consequently D=ω_kω_(k')−m²+a·b satisfies, wherever the denominator is positive,
 D = [m² |a+b|²+|a×b|²]/[ω_kω_(k')+m²−a·b].
For constant lapse q=0 the momenta are exactly opposite, so D=0 and there is no pair channel at any lattice wave number (also kernel-checked). For a fixed nonzero q, the exact centered sine sum gives a+b bounded by C|q| even across the cutoff: a_i+b_i=4cos[(k_i−q_i/2)h/2] sin(q_i h/4)/h. For |k| large in the principal band, b=−a+O(q), and |a| comparable to |k|. The denominator is then ≥c|k|²; |a×b|²≤C |k|² |q|². Thus D=O(|q|²), not O(|q| |k|) or O(|k|²). The exact midpoint geometry suppresses the possibly quadratic ultraviolet divergence.

## Ground-energy Hessian with correct counting and log coefficient

Only two-particle states contribute to the perturbative vacuum second derivative. Because B is a symmetric ordered-pair coefficient, its pair-vector norm squared has the factor 2 from the two possible contractions. The extra factor 2 in the second derivative gives the exact finite-lattice formula
    E''_h(0)=−(1/4) Σ_q |f_q|² Σ_k
           D_h(k,q−k)²/[ω_kω_(q−k)(ω_k+ω_(q−k))] .
The q sum is finite for h sufficiently small. For large |k| but |kh| small, put n=k/|k|. Expansion of the exact numerator identity and denominator gives
    D_h = (|q|²−(n·q)²)/2 + O_q,m(|k|⁻¹+h²|k|²).
Indeed a+b=q+O(h²|k|² |q|), a=k+O(h²|k|³), and all denominators are comparable to the appropriate powers of |k|. This gives the summand
   |q|⁴(1−(n·qhat)²)²/(8 |k|³)
       + O_q,m(|k|⁻⁴+h² |k|⁻¹).
The error is summable uniformly over the entire principal band: Σ|k|⁻⁴ converges in three dimensions, and h²Σ_(|k|≲h⁻¹) |k|⁻¹ is O(1). The displayed estimates can be extended uniformly to the outer band using comparability of hat k and k and the same O((h|k|)²) relative sine/cosine bounds; alternatively use a fixed small inner-band fraction and observe that the remaining outer shell contributes only O(1) to the log coefficient. Finite low modes are bounded.

The true angular average is ∫S²(1−(n·qhat)²)² dΩ=32π/15. Lattice sum of the homogeneous degree−3 function has log coefficient equal to its radial-angular integral times density L³/(2π)³, with O(1) error by comparing each cell (derivative of the homogeneous angular integrand is O(|k|⁻⁴), summable; cube versus sphere cutoff changes only a bounded shell). Therefore
       E''_h(0)=−[L³/(120π²)] Σ_q |q|⁴ |f_q|² log(1/h)+O(1)
               =−[1/(120π²)] ∫_(T³) |Δ f|² dx log(1/h)+O(1).
For the claimed bounded remainder one may use the full-band estimates just described; its leading coefficient also follows directly by the fixed inner-band fraction method without any high-cutoff replacement. In particular there is no power-law |∇f|² divergence in this exact unit-normalized Hessian. The coefficient of σ² in E_h is E''/2, namely −(1/(240π²))∫|Δf|² log(1/h). It is independent of m for fixed nonzero m. The sign and coefficient come from the actual non-Abelian-geometry-conditioned lattice matter regulator (scalar pair representation), not from assuming a continuum heat-kernel value.

## Physical interpretation and limits

This is a distinct subleading local curvature-type logarithm induced by an inhomogeneous lapse, while the leading homogeneous shape energy and volume logs were already computed. Since the unit-lapse spatial geometry is held fixed, every counterterm of the form ∫N(x) U(geometry(x)) linear in lapse and independent of lapse derivatives has zero Hessian in this comparison; it cannot remove the displayed nonzero vacuum response. The effective ground energy is a nonlinear functional of lapse even though the original finite scalar Hamiltonian is linear in its values. That observation by itself is not a failure of linearity of the microscopic gravitational constraints; integrating out matter can yield derivative/static-spacetime curvature terms, and the proper treatment of lapse in a fully constrained Lorentzian dynamics is further work.

The whole calculation is the actual conditional massive scalar oscillator on the selected homogeneous AL geometry, not the distribution of its ground energy for all quantum geometries. On the previously constructed global packets the exact homogeneous coefficients can be approached as closely as desired, but a uniform subleading response transfer to every perturbed geometric sample requires separate derivative control. No claim about the nonconstant-lapse coupled Hamiltonian bracket or anomaly cancellation follows.

**Grade:** Lean checks the exact actual lattice pair numerator, midpoint opposite-momentum cancellation and the vanishing constant-lapse pair channel; oscillator perturbation counting, growing Fourier sum and logarithmic coefficient are analytical.
