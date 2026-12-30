[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Measuring the whole, unknown zero-constraint volume profile from signed energy windows

The [two-sided finite-channel Gram construction](lqc-signed-finite-channel-physical-rigging.md) did not reconstruct a state whose channel support was unknown without first adjoining that state to a finite test family. This restriction can be removed on the **entire dense physical preparation domain**, using the original two-sided spectral measures and an explicit bounded inverse for each resolution r. It is not an unconditional statement that the raw group average exists at E=0.

Let A=A_U be the full original coupled constraint for any compatible regular reality-preserving reflection; slope a>0 arbitrary. On the previously identified dense domain D=Ran A ⊕ L K write F=Av+Lx. L is a bounded normalized compact-scalar-window source with b(0;L)=I. The coordinate x is the true zero-current mismatch b(0;F) for compact-clock or causal preparations. It may have arbitrary infinite volume support. No new boundary value, discretization of energy, or volume truncation is imposed. Use quantities determined by the actual full-line spectral resolution:

    Π_r = 1_[−r,r](A),          X_r=Π_r L,        G_r=X_r*X_r,
    x̂_r(F)=(G_r+r² I)⁻¹ X_r* Π_r F.

Then x̂_r(F)→x **strongly in the whole physical volume space K**, for every F∈D with no volume-profile prior or state-dependent reference subspace. The common limit is independent of the normalized clock anchor. In particular the entire calibrated positive physical inner product follows as lim <x̂_r(F),x̂_r(H)> using the same detector for all original preparations. The matrix-valued reference Gram and the number-space norm are still a coordination/calibration choice, not imposed by a bare scalar normalization or a claim of uniqueness among all rigging prescriptions.

## A uniform spectral floor before choosing any channels

Use the [whole positive-band density of the actual clock constraint](lqc-actual-positive-band-density-and-threshold.md). For almost every small E>0 the true anchor density satisfies

    <ξ,S_U(E)ξ> ≥ c√E ||W J(E)ξ||²,
    W=D_v⁻¹ᐟ² U* D_v⁻¹ᐟ²,             D_v=dN,
    J(0)=I,                           ||J(E)−I||≤C E.

W is bounded and injective, but in the infinite volume space generally has no uniform positive lower singular value. At this point it would be wrong to replace the right side with c√E||ξ||². Instead use the triangle inequality and (b+h)²≤2b²+2h² to obtain

    ||W J(E)ξ||² ≥ ½||Wξ||²−C E²||ξ||².

The positive interval (0,r) is inside the true signed window. Integrating through it therefore yields the **operator form inequality**

    G_r ≥ c₁ r^{3/2} W*W − C₁ r^{7/2} I .

The presence of an unknown negative-energy component can only improve this lower bound. The r^{7/2} remainder is strictly smaller than the r² regularizer. Hence for sufficiently small r,

    G_r+r² I ≥ c₁ r^{3/2} W*W + ½ r² I.

For B_r=r²(G_r+r² I)⁻¹ one has 0≤B_r≤I. Operator-monotonicity of inversion, used only on strictly positive operators, gives

    B_r ≤ √r (c₁ W*W + ½ √r I)⁻¹.

The upper bound tends strongly to zero by spectral calculus, since ker W=0; the integrand is bounded by 2 and tends to zero at every strictly positive spectral value. No commutation of G_r and W*W is presumed. In particular ||B_r x||² ≤ <x,B_r x>→0 for each x. If x=|W|y, the same inequalities give the explicit bias bound ||B_r x||≤C r^{1/4}||y||. Uniform convergence on the whole unit sphere, which an ill-conditioned high-volume channel would not justify, is not needed.

## Why finite energy resolution still reads a dense set of physical states

For x̂_r only the measured vector Π_r F is used. The bound

    ||(X_r*X_r+r² I)⁻¹X_r*|| ≤ 1/(2r)

comes from maximizing s/(s²+r²) over singular values. For F=Av+Lx its error separates exactly into the bias −B_r x and a data error of norm at most (2r)⁻¹||Π_r A v||≤½||Π_r v||. The latter tends to zero since 0 is not an atom of the actual constraint. It also works if the measured projected data have additional norm error o(r). For compact-clock sources, the vanishing analytic mismatch of F−Lx and the signed upper interval estimate sharpen ||Π_r(F−Lx)|| to O_F(r^{5/4}), so their reconstruction error is O_F(r^{1/4}) + ||B_r x||. For compact-clock preparations satisfying x∈Ran |W| both terms are thus O(r^{1/4}). No pointwise scalar density at exactly zero is evaluated.

There is a genuine finite-apparatus interpretation. For each fixed r, reconstruct by minimizing ||X_r y−Π_r F||²+r²||y||² in the first M actual volume channels, with M increasing in a fixed order independent of F. Its minimizer is the orthogonal Galerkin projection of x̂_r(F) in the graph inner product <·,(G_r+r²I)·>, equivalent to K at fixed r. Density of finite volume support gives strong convergence M→∞; then take r↓0. This is a prescribed iterated limit which does not assume knowledge of x. It does not assert a uniform simultaneous cutoff for all unknown states or that a finite apparatus can identify every arbitrarily weak channel at nonzero noise.

Lean 4.37.1 LQCExponentialAllChannelRiggingInversion.lean checks the analytic matching square remainder, regularized singular-value estimate, absorption powers, source-condition multiplier and measured least-squares normal identity. The true anchor density estimates used as input, operator order, strong spectral convergence and the Galerkin limit are analytic statements, not formal operator proofs in this leaf.
