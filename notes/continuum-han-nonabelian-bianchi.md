[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A measured nonlinear SU(2) Bianchi fluctuation on the actual physical Han boxes

The projectively corrected, linearly scaled magnetic fields look like three independent Abelian Maxwell tangents. They are **not** three Abelian link fields to the next measured order. On a specified unit cube, the small additive boundary flux which three truly Abelian curls would sum to exactly zero has a nondegenerate isotropic, non-Gaussian limiting distribution. The exact *ordered, non-Abelian* Bianchi identity still holds on every configuration. The signal is determined without assuming any unproved 1-loop correction to the measure.

Use the original compact links after the previously established local Haar-preserving dressing by the real boosts, on all physical even roundings, at the established nonbalanced fugacity or at the balanced limit of continuum-han-balanced-rare-surface.md. The observable is made from actual group elements in this integral. Do not equate one of these compact holonomies with a compressed Lorentzian spin row after simply discarding its boosts.

## An explicit shelling, not an unspecified sum of axes in different frames

Label each square boundary of a cube bottom/top cyclically i=0..3. Let p_i, q_i be its bottom and top boundary edge transports, v_i the upward verticals, and u_i=v_i q_i v_(i+1)^(-1). Let P=product p_i, T=product q_i, U_i=u_0 ... u_(i-1). The four side faces based at the common bottom root are
    g_i=U_i(p_i u_i^-1)U_i^-1 .
Use the top g_4=v_0 T v_0^-1 and reversed bottom g_5=P^-1. Direct cancellation gives g_0 ... g_5=I *exactly*: substitute p_i=(p_i u_i^-1)u_i. All whiskers are chains of the cube's original edges. This fixes the nontrivial next-order transport convention; other shellings need not have the same additive residual.

For the sign of tr(g_i) take sigma_i. On the small-projective-gap event put
    g_i=sigma_i exp(i X_i·Pauli/(2sqrt(m))),   Y_m=sqrt(m) sum_i X_i .
Define by any bounded fixed-angle convention at cuts. The small-gap event has exponentially good fixed-threshold local variation and all positive moments of the scaled angles are bounded by the true physical angular estimates. On it product sigma=+1. With this choice of Pauli generators the Lie bracket is minus cross product. The exact ordered Bianchi identity and the finite product BCH formula give
    Y_m = (1/2) sum_(i<j) X_i cross X_j + O(m^(-1/2)(sum |X_i|)^3).
Truncation and the same Gaussian local tails justify joint convergence and all fixed moments in the original signed normalized measure. Changing tree paths affects the leading X_i only by o(1); by contrast it matters in measuring the left side, and the actual shelling was specified for that reason. Under gauge transformation Y rotates at the root; its norm is gauge invariant. The norm readout can be reconstructed by the six corrected fundamental *compact Wilson traces* and their 15 pair concatenations: cosines give the angles, and dot products follow from cos(theta_i/2)cos(theta_j/2) minus the normalized trace of g_i g_j (with both sign tags), divided by the two sines, extended continuously at zero angles.

## Exact law from the actual curl projector

The physically measured limit of each color of these six face vectors is a centered real Gaussian with covariance Sigma. Its diagonal is 2. Opposite face pairs in this order are (0,2),(1,3),(4,5), with entry -2+4I; all other off-diagonals are -I. Here
    I=integral_BZ |d1|² |d2|²/(sum |di|²) d^4k/(2pi)^4 ~ 0.43112525,
    di=e^(iki)-1 .
Indeed oppose the orientation of parallel faces separated along an axis perpendicular to them. The off-diagonal integral is -4 integral cos(k_perp)(|di|²+|dj|²)/sum|dk|² = -2+4I. Cubical symmetries and the zero boundary-sum of the exact Maxwell two-form fix the other entry. Eigenvalues are 0 on constants, 4(1-I) on three within-pair antisymmetric directions and 6I on the two remaining symmetric directions. The three colors are independent. Thus Sigma is genuinely nonsingular on its five-dimensional support; 0<I<1 follows also from the integral (strictly positive and |d1|²|d2|²/sum ≤ |d1|²|d2|²/(|d1|²+|d2|²) ≤ (|d1|²+|d2|²)/4 with strict inequality almost everywhere and mean of their sum four).

Let A_ij=sign(j-i). A component of Y is (X^2)^T A X^3/2. Gaussian integration and common color rotational invariance give its entire vector characteristic function
    E exp(i k·Y) = 1/(1+U |k|² + V |k|⁴),
    U=-5 I²+4 I+4,   V=4 I(4-I)(1-I)².
Indeed the real skew matrix Sigma^(1/2) A Sigma^(1/2)/2 has two nonzero singular-value pairs. Its determinant polynomial is det(I_6+t Sigma A/2)=1+U t²+V t⁴, calculated directly in the companion; since V>0 neither pair vanishes. Write s1²,s2² for the roots with sum U and product V. In each color projection this is a sum of two independent centered Laplace variables of scales s1,s2; equivalently its 3D radial density for r>0 is
    r [exp(-r/s1)-exp(-r/s2)]/(s1²-s2²)
with the continuous limit for equal scales. In particular E|Y|²=6U~28.77 and the one-component fourth cumulant 12(U²-2V) is strictly positive. The original additive defect is therefore visible even though all three linear Maxwell curls satisfy the exact *additive* Bianchi relation at their first scaling.

This finite local, gauge-covariant measurement is kinematical noncommutativity of the true compact holonomies, not a violation of Bianchi, an independently extracted Yang--Mills coupling, or a recovered propagating graviton at finite physical separation. Conditional algebraic/Gaussian calculations are distinct from the previously established physical-box distributional limit.
