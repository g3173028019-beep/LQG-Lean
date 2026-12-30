[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Positive-frequency ordinary QSD evolution compared with self-consistently driven independent actual stars

The previous true-path bound asked for strong magnetic regularity on the already evolved unknown raw state. There is another route: derive a quantitative Duhamel comparison against a reference trajectory built from separately evolving actual local angular/radial stars, with two common c-number control functions determined by their measured total expectation values. The reference is not fixed metric data or a fitted Einstein time derivative. Its scalar shell is preserved exactly by the control equations. All sufficient errors are evaluated on this much easier reference trajectory, not on the unknown true physical history. This gives a true finite-time locality criterion that does not require proving the previous full-joint actual guard, and identifies what local moment concentration would be enough to realize it. Original ordinary symmetrized QSD I E/T and actual AL volumes are kept; only the explicitly selected homogeneous free scalar is added.

## Self-consistent actual local reference, not an independent chosen source

On the genuine fixed-old-middle-spin radial chart each star is a tensor factor and distinct-star H_i,V_i commute. Include all true angular words and intertwiners of every retained history. Use genuine finite local history cutoffs first (not a mode projection of H_i). Let H=sum H_i, V=sum V_i>=0, W=sqrt(V), Theta=−2 W H W. The finite physical root is the extended operator K=sqrt(Theta_+), zero on the nonpositive spectral subspace; on the genuine strictly positive physical Hilbert this is exactly the selected clock generator.

Take a true Gauss-invariant product wave χ(0)=tensor_i χ_i(0), with total measured means h(0)=<H>, v(0)=<V>>0 and −2 h(0)v(0)=p²>0; p denotes the positive magnitude of the scalar momentum. Such products can be prepared by local actual nonzero positive and negative spectral windows and mean balance. The reference controls at each s are

    v(s)=sum_i <χ_i(s),V_i χ_i(s)>,
    h(s)=sum_i <χ_i(s),H_i χ_i(s)>,
    G_i(s)=−v(s)/p H_i + p/(2v(s)) V_i,
    (i eta) χ_i'(s)=G_i(s) χ_i(s).

This is a finite nonlinear system of ordinary Schrödinger ODEs (smooth wherever v>0); all constituent individual matrices are the actual raw original local generators and volumes. It has a unique normalized local solution until the common v approaches zero. Assume a fixed interval on which v stays above a positive constant; this can be measured in the reference subsystem computations, not presumed for the true physical path. The exact reference total derivative uses the real current

    J(s)=(i/eta)<χ(s),[H,V]χ(s)>,
    v'=−(v/p)J,
    h'=−p/(2v) J.

Consequently (−2vh)'=(2v h/p + p)J = [p²−(−2vh)] J/p. The initial shell value p² is its exact unique solution of this scalar linear ODE. Equivalently while h=−p²/(2v), h'=+(h/p)J, so vh is constant. The controls are precisely the affine tangent of the positive square-root frequency to these evolving expectation values:

    G=sum_i G_i = p − (v(H−h)+h(V−v))/p.

There is NO arbitrary scalar phase discrepancy: the affine constant cancels by p²=−2vh. A time-dependent common overall phase is not used to conceal a mismatch. The same actual permutation of equivalent stars acts covariantly on the equations. Choosing identical inputs within each actual symmetry type preserves its stabilizer under the unique reference ODE, so this construction can be applied in the prior symmetric physical chart (or after common finite orbit projection where applicable).

## Exact raw operator remainder and global square-root Taylor bound

Write δH=H−h, δV=V−v, L=−vδH−hδV. Without assuming a nonzero individual volume or ordering commutation,

    Theta = −{V,H} + [W,[W,H]],
    Theta−p² = 2 L + E,
    E=−{δV,δH} + [W,[W,H]].

The last term contains the full original AL square root. It is an actual double commutator, not an error attributed to an artificially bounded volume. The scalar global estimate valid for EVERY real x, including negative x, is

    |sqrt(max(x,0))−p−(x−p²)/(2p)| <= |x−p²|²/(2p³).

For x>=0 the left side is exactly (sqrt(x)−p)²/(2p). For negative x its absolute numerator is |x+p²|/(2p), bounded by |x−p²|/(2p) and |x−p²|>=p². The functional calculus makes this true on any state in D(Theta²), with no assumption that its spectral weight is already positive. Consequently

    ||(K−G)χ|| <= (1/(2p³)) ||(Theta−p²)² χ|| + (1/(2p)) ||Eχ||.

All norms are evaluated on the reference PRODUCT wave. The exact same bound works for any actual self-adjoint raw infinite extension provided the reference is on the common finite-history minimal closure for the required powers (or has the already established sufficiently high depth moments); no arbitrary equivalence of unbounded domains is assumed. The finite raw result needs none of those infinite qualifications.

## No full unknown path or total Hilbert simulation needed for the principal errors

Centered one-factor vectors a_i=(V_i−v_i)χ_i and b_i=(H_i−h_i)χ_i have zero inner product with χ_i. Set σ_V²=sum_i ||a_i||² and σ_H²=sum_i ||b_i||². When applying δV δH to χ, the distinct-site terms decompose into orthogonal two-excitation sets. The two possible assignments within a set give

    ||sum_(i!=j) δV_i δH_j χ||²
        <= 2 sum_(i!=j) ||a_i||² ||b_j||² <= 2 σ_V² σ_H².

The same site terms split into a common product component and orthogonal single-site excitations. With μ_i=<χ_i,δV_iδH_i χ_i> this yields

    ||δV δH χ|| <= sqrt(2) σ_V σ_H + |sum_i μ_i|
                         + (sum_i ||(δV_iδH_i−μ_i)χ_i||²)^1/2.

There is an identical bound for the reversed product δHδV, with the reversed local ordered insertions. No state-independent small norm assumption on H or V is required, and each mixed norm is an actual local-star quantity.

The L=sum_i l_i term is a centered sum of independent genuine one-star Hermitian operators l_i=−v δH_i−h δV_i. Thus its squared norm and fourth moment are computed exactly without global wave construction:

    ||Lχ||²=sum_i <l_i²>,
    ||L²χ||²=sum_i <l_i⁴>+6 sum_(i<j)<l_i²><l_j²>.

The isolated-factor terms vanish because <l_i>=0. Notice the possibility of suppressing the tangent combination l_i itself rather than both H_i and V_i variances separately. This is why narrowly preparing the appropriate combined matter/gravity spectral direction may be more useful than demanding that each independently remain sharply peaked.

The D=[W,[W,H]] term also has a local-block representation without approximating the genuine sqrt: since H_i commutes with V_-i=sum_(l!=i) V_l, condition on the measured spectator total volume s. In the actual local volume spectral blocks x,x',

    (D_i(s))_(x',x)=(sqrt(s+x')−sqrt(s+x))² (H_i)_(x',x).

The other factors yield the convolution probability law of their volumes on the current reference product. The exact norm² of D_iχ is therefore the integral of ||D_i(s)χ_i||² against that law. This gives a finite local-block plus classical convolution bound for Dχ=sum_i D_iχ even if some V_i=0. It does not require a uniform inverse local volume, global true-path regularity or continuity of the square root through s=0. Norm bounds for Eχ follow using these actual local quantities. For the remaining squared-frequency Taylor norm use

    ||(Theta−p²)²χ|| <= 4||L²χ||+2||LEχ||+2||ELχ||+||E²χ||.

The last three may be bounded using the mixed higher reference moments or directly the displayed finite product/spectator-block insertions. They should not silently be inferred from the single Eχ norm. Sufficient concentration, for example, requires the centered L fourth norm=o(eta), together with control of those actual mixed order terms and Eχ=o(eta). That is a concrete local/reference target, not yet a proven property of every actual initial geometry.

## Genuine physical norm and locality consequence

Let ψ(s) be the actual full scalar-frequency evolution in the finite raw original chart. Choose its initial state by projecting χ(0) into a compact strictly positive energy collar containing p² in its interior. If d is its distance from p² to the exterior, then

    ||(1−P_coll)χ(0)|| <= ||(Theta−p²)χ(0)||/d.

After normalization the initial difference is at most twice the right side (for sufficiently small tail). Both reference product and actual state use eta=ell²/j, and unitary Duhamel with the explicit residual above gives at all 0<=t<=T

    ||ψ(t)−χ(t)|| <= 2 ||(Theta−p²)χ(0)||/d
      + (1/eta) integral_0^t [(1/(2p³)) ||(Theta−p²)²χ(s)||
                              +(1/(2p))||Eχ(s)||] ds.

Thus if the two displayed integrated REFERENCE errors are o(eta), and the initial positive-shell tail tends to zero, this gives actual scalar physical fixed-duration evolution at fixed physical size with no condition on the already evolved unknown true state. The same result is independent of raw self-adjoint choice if the actual reference common-domain conditions hold. It transfers every bounded actual geometric complete observable (and finite products) in operator expectation: differences are at most twice its operator bound times this state norm difference. For two disjoint local effects, the reference product has identically zero connected correlation, so their actual connected correlation is bounded by the same vanishing norm error with at most six times the product of effect norms. This is locality of the actual quantum selected homogeneous-clock evolution against the self-consistent common control; it does not claim that changing remote initial data cannot change v(s), hence does not establish general relativistic no-signalling.

This is also an actionable sufficient condition for removing the previous unknown true-path regularity obstruction: compute or bound independent actual-star centered spectral/mixed moments along the scalar-controlled reference path and apply the quantitative comparison. The controls and geometry may change at finite physical rate; their initial GR matching is not taken as a solution. If this condition can be achieved for a genuinely moving nonuniform fixed-scale family with uniformly positive finite reference volume, the proper-duration readout of the preceding packet supplies a fixed nonzero measured duration, using bounded regular detectors and the same Duhamel norm estimates. A proof of such reference moment concentration over that interval, the independent longitudinal local-constraint dynamics and actual continuum Einstein motion remain open. Lean checks exact density/order, feedback, scalar tangent cancellation, and fourth-power coefficients. Product Hilbert decomposition, analytic Taylor bound, finite nonlinear ODE and Duhamel comparison are analytical.

