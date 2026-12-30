[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True scalar/vector master spectral windows with nonlinear radiative vacuum motion at fixed physical volume

On the direct genuine vacuum sample family (canonical-dust-direct-radiative-vacuum.md), the regulator-sized physical Gaussian total energy was shown to vanish with the mesh while the original unfiltered quantum dynamics reproduced an actual nonzero finite-time vacuum wave. It is now possible to strengthen the constraint side to a genuine joint scalar-plus-vector master spectral approximation, on exactly the same freely propagated state up to arbitrarily small norm. The normalization is essential: a raw sum of squared coordinate-cell constraint integrals vanishes even on an ordinary nonzero dust density merely as the cells shrink. The master normalization here retains the physical comparison scale and is not the independent selected density-half word, the radicand, or a claim about a fixed-Planck vacuum kernel.

## Physically nontrivial normalization of the original combined positive form

Use the actual closed HLL signed primitives C_v,D_{a,v} on the common finite-spin test space of the selected positive Gauss representation, as in canonical-dust-original-master-spectrum.md. Keep the invariant original local frame vector norm, with factor 1/4 from the actual physical Brown normalization. On the unit material-coordinate torus of spacing μ=1/n, let

    L_μ = μ^(-3) Σ_form (C_v* C_v + Σ_a D_{a,v}* D_{a,v}/4).

This is a nonnegative self-adjoint operator of exactly the closed positive form of the original words multiplied by the positive number μ^(-3). Its exact zero sector equals the intersection of the genuine local scalar and vector kernels. On the genuine finite-spin Gauss space, L_μ acts as exactly the corresponding finite sum of two-word adjoint products. No artificial coordinate projection of D is part of its definition. At smooth regular configurations, the original calibration C_a/2=e_a^b D_b identifies its classical center at leading order with the quadrature of C(x)^2+q^{ij}D_i(x)D_j(x), where C and D are the ordinary material-coordinate densities and the volume measure here is d³x. This fixed material normalization retains a nonzero value for ordinary nonzero dust density in the resolved limit and in particular does not obtain smallness by shrinking every cell. It is a coordinate-resolved diagnostic, not a spatial-density-weight-invariant replacement for a general continuum master with inverse physical volume.

Retain the small fixed nonzero polarized Gowdy actual vacuum family about the nonflat Kasner reference and its original direct sampled Gauss-corrected initial data, exactly calibrated physical V. Over its entire common fixed regular proper-time interval [0,T] the actual freely evolved signed Gaussian graph, with the proven actual positive root signs, has

    C_v(z_μ(t)) = -μ⁵ c₂(t,x_v)+O(μ⁷),
    D_{a,v}(z_μ(t))/2 = μ⁵ d₂a(t,x_v)+O(μ⁷).

Here d₂a is the actual local original frame coefficient including that frame's calibration, and c₂(t,x)≥c₀/2>0 uniformly. These are coefficients of the actual nonlinear finite-graph evolution; no continuum constraints have been imposed on the actual graph after launch. The actual principal master center is

    ℓ_μ(t) = μ^(-3) Σ_v ( |C_v(z_μ(t))|² + Σ_a |D_{a,v}(z_μ(t))/2|² )
           = μ⁴ [ m(t) + O(μ²) ],
    m(t) = ∫ [ c₂² + Σ_a |d₂a|² ] d³x.

The quadrature error is of any fixed order for the periodic analytic fields, or just second order suffices. The error and all bounds are uniform in the finite actual interval. The coefficient is ≥c₀²/4 and bounded above (unit coordinate volume). In particular this is not a fixed mesh exact solution: ℓ_μ(t) is strictly positive with genuine μ⁴ magnitude, even though the target continuum constraint densities vanish identically. By contrast C_v∼μ³c at a fixed positive ordinary continuum density yields a nonvanishing order-one normalized master. The distinction from a mere small cell effect is substantive.

## Actual master action, not just a principal-value diagnostic

At fixed mesh, let H_μ be the actual unfiltered original Gaussian root form sum, and project the regular launch onto its actual positive interval I_H=[M_μ/2,2M_μ], where M_μ>0 is the conserved actual classical physical energy of order μ². As in the direct radiative note, this projection can be made norm-small to any requested diagonal accuracy by taking the action quantum small enough at each fixed mesh. Write ψ_μ(t) for its actual FREE quantum propagation, so ψ_μ(t) belongs to I_H exactly for all t. Fixed positive-energy support is not lost by evolution. A simple energy quasimode is sufficient for this first projection's probability, but should not be assumed to give arbitrary-order in h spin-weighted bounds after applying the energy projection. Instead use the unprojected regular launch for the master action comparison, and transfer to the energy-projected free orbit by bounded spectral projectors only. This avoids needing such an additional energy functional-calculus assumption.

Specifically let u_μ(t) denote the actual free original H_μ evolution of the unprojected regular launch; after every fixed μ we may choose h sufficiently small so that its entire trajectory is norm-close to the energy-window orbit ψ_μ(t), uniformly in t (unitarity and the simple original energy quasimode suffice). Let P_h be the exact terminal simultaneous finite spin projection as in the actual Ward core note. For u_μ(t), the smooth actual regular Gaussian propagation comparison provides arbitrary-order in h norm accuracy and polynomial-weighted smooth packet tails, without touching an unbounded operator on the difference. Hence the normalized χ_μ(t)=P_h u_μ(t)/||P_h u_μ(t)|| belongs to the actual master domain with success probability tending to one. On its finite cap, any fixed product of the true signed scalar/vector words and their adjoints has polynomial bound in 1/h (at fixed graph). The finite sum specifying L_μ therefore obeys the true norm approximate-eigenvector estimate

    ||(L_μ−ℓ_μ(t)) χ_μ(t)|| ≤ δ_μ

at arbitrarily small requested fixed-mesh δ_μ, uniformly on the compact interval. Here the positive factor μ^-3 and finite number of summands are paid in choosing the small action at that graph. This uses the ordinary localized two-word principal calculus after cap and the actual arbitrary-order original-root comparison, not an estimate of L_μ acting on an unqualified norm-small difference. The smooth packet satisfies the same two-word principal estimates about ℓ_μ(t) by the actual nonzero volume localizations; exact covariance of D in the positive square sum needs no globally singular inverse volume.

For each μ choose δ_μ≤ μ⁷, and choose the separate positive energy spectral error ||u_μ(t)−ψ_μ(t)|| and cap error ||u_μ(t)−χ_μ(t)||≤μ², using the same adequately small h. Then the actual spectral theorem of the nonnegative self-adjoint L_μ gives the actual terminal master projection

    E_μ(t) = 1_{[ ℓ_μ(t)−μ⁵, ℓ_μ(t)+μ⁵ ]}(L_μ),
    ||(1−E_μ(t))χ_μ(t)||² ≤ μ⁴.

Both endpoints are strictly positive for small mesh, uniformly in t, since ℓ_μ(t)≥μ⁴c₀²/8. This is an actual spectral window of the original unweighted combined master with the nontrivial physical mesh normalization; it excludes the ENTIRE exact common scalar/vector kernel. Since E_μ is a contraction and χ_μ(t) is within O(μ²) of ψ_μ(t) in norm, one obtains

    ||(1−E_μ(t))ψ_μ(t)|| ≤ O(μ²)

even if ψ_μ(t) is not in Dom L_μ. Consequently the freely evolved actual positive energy-band state admits an actual master measurement in the positive shrinking window with probability 1−O(μ⁴). **No terminal spin projection is actually required to perform that master measurement:** the cap was a proof device to control the true unbounded operator, and bounded spectral proximity transferred the probability to the original H_μ orbit. The actual master-projected normalized state differs from ψ_μ(t) by O(μ²), so every bounded resolved geometry measurement and repeated positive-energy band measurement retains the limiting value. Neither exact commuting spectral projectors nor exact simultaneous support in two noncommuting nontrivial bands is asserted. This statement is stronger than small expectations of arbitrary finite meters: it concerns the full actual spectral measure of the genuine squared constraint words, after nonzero original free evolution.

At chosen fixed nonzero T the same underlying genuinely radiative vacuum geometry has a nonzero change of transverse shape at the selected marked point, by the exact nonconstant Gowdy vacuum solution and previous direct finite-time dynamical comparison. The bounded resolved wave meter therefore sees that change with the correct full nonlinear target. The positive physical dust-energy band μ² and the actual normalized combined constraint spectral band μ⁴ both collapse toward zero in this continuum/action hierarchy while the genuine vacuum wave dynamics persists. Initial exact physical V remains fixed across meshes. No claim is made that this limiting sequence is a strong vector of one fixed microscopic Hilbert space, that the limiting observables possess a universal common vacuum kernel, that the exact local Brown physical Hamiltonian is stable on this family, or that fixed Planck at fixed physical volume supports the same refinement. In particular fixed-Planck simultaneous geometry conditions established earlier remain separate necessary obstructions.

**Proof scope:** stock Lean verifies the nontrivial cell/global powers, strict positivity from c₀, and normalized spectral error scaling. The closed form, actual original operator cap domains, true unfiltered positive Gaussian evolution, vector/scalar closure construction and genuine spectral probability sequence are the analytical proof above.
