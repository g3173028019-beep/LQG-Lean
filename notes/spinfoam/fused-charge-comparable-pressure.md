[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# No charge cut at all in the full comparable-exterior EPRL scaling shell

Consider the actual cofinal matching-spin coefficient matrix, now with **every** matched deviation allowed by physical cap Gauss, including O(R) source and target deviations and all inter-charge coherences. With all 24 ordinary unmatched dimensions on each exterior slice in [R,cR], fixed c, and all fourteen radials completely unrestricted, the norm of this block is O(R^-2+δ) for every δ>0. Here and below R^-2+δ denotes R^(-2+δ). Before this result we needed an a priori sub-cubic-root charge restriction for mixed-scale compactness.

We fuse each true shared C tag across its two flags before introducing any direct-sum charge estimate. The pair of true C magnetic isometries is a partial shift on the matching-charge register with orthogonal magnetic ranges; summing that register costs no power. The two incident A caps still compare their line-resonance *sets*. Their physical four-colour gap is strong enough in aggregate to recover a summable shell. This is about a full charged scale component, not an unconditional all-hierarchy pressure proof.

## 1. The shared C charge shift is a contraction

Use the actual parity orientation: at an even flag the C two radial legs are consumed and at its odd mate they are emitted. They are the very same two radial colours r_a,r_b, attached to the extreme singleton and triple of the matched side e=(a,b). The two middle radial vertices of the flags may differ, but the shared C pair does not. Fix temporarily both directions n,n'. With source and target offsets σ,τ on e, ν=τ−σ is the C magnetic charge up to the oriented sign; the true shared C rank s is summed with its original orthonormal tag identity. The resulting operator on the radial pair wire is therefore, up to the true unitary magnetic duals,

    K_ν(n',n) = Σ_{admissible s≥|ν|}
          |s,±ν;n'><s,±ν;n|                                (1)

with any consistent normalized coupling phases. This is because the fixed-charge high-pair attenuation b_s tends to 1 in the actual coefficient matrix and the limiting low basis at C is exactly the rotated magnetic component. Different ν have orthogonal initial spaces AND orthogonal final spaces. Fixed reversals change the signs through a bijection ν↦−ν without changing this statement. Even if a basis phase also depends on σ, each contributing block has the same orthogonal range/source projections and norm at most one.

Carry one copy of the **shared** σ on ℓ² of half-integer offsets from the two external source caps through their matched C wire to the two target caps. The fused middle operator is the charge shift tensor the indicated radial partial isometry, summed over ν. Indeed for any finitely supported vector f on the input charge register with values in the true radial pair,

    Σ_τ ||Σ_ν K_(τ−ν,ν) f_(τ−ν)||²
       = Σ_τ Σ_ν ||K_(τ−ν,ν)f_(τ−ν)||²
       ≤ Σ_σ Σ_ν ||P_ν(n) f_σ||² ≤ Σ_σ ||f_σ||².

At fixed τ the ranges are orthogonal; at fixed σ the magnetic sources P_ν are orthogonal. This holds with any additional Hilbert spectators and all physical parity/shape restrictions, by extension by zero. It is not a convolution norm bounded by the number of possible charge changes. The twelve matched wires are disjoint and can be fused in parallel. The unchanged even D/E pair stacks generate the C radial inputs, the odd D/E stacks consume its outputs; all shared side tags run even→odd. The source charge controls the true A line maps without being discarded, and the target charge controls the adjoint B maps at the end. Consequently no time-order cycle or extra tag trace is introduced.

## 2. The genuine charge-free residual line suppression

For a fixed ordinary source colour list, write S_t={±j_D(t)±j_E(t)} at flag t. The actual source operator is a direct sum over the input charge list σ of the products of its 24 true line maps, retaining that same charge register as a spectator for the middle contraction. Its weighted L² norm is therefore bounded by the supremum over σ of the products of the individual estimates, **not** a sum over σ. The weights and the true group normals factor by cell after bounding the fixed-normal D/E/C intermediate map. Entanglement within a given charge block is allowed by the positive Hilbert-space line norm. At fixed directions the two cells t,t' incident on the same matched edge have the same input shift up to sign (the sets S are symmetric). Since

    dist(S_t,S_t') ≤ dist(σ,S_t) + dist(σ,S_t'),

at least one of the two actual magnetic line factors is ≤C<dist(S_t,S_t')>^(-1/4); the other is at most one. The dominating charge-free factor per matched edge is thus

    H_e(z) = < min_{choices of signs}
                 | ±j_1 ±j_2 ±j_3 ±j_4 | >^(-1/4),       (2)

where the four ordinary colours are (a,c),(c,b),(a,c'),(c',b) for the two genuine middles c,c'. They are four distinct physical colour variables. The target has the identical estimate with its own list and true charge register. Factors from the spectral phase exp(−iγqt) were already retained in the actual line map and do not cost norm. The compact directions are finally integrated with their finite physical measure.

The old per-site switched rank stacks were independent of these charges and the fused middle preserves their product. Thus for fixed real radial labels the block op norm between the *entire* charge/tag spaces at ordinary lists x,y has the same scalar rank-one majorant as (2) of CofinalMixedForestPressure with the 24 site gap factors on each slice replaced by the twelve quartets (2). The incidence factors <z_e−r_v>^(-1/4) remain. Take scalar Euclidean norms on the ordinary lists and Cauchy over real radials as before, never a Hilbert–Schmidt norm of the full charge or shape spaces.

## 3. Joint integration in the selected shell

All ordinary variables in one slice have comparable scales R. The square of (2) is bounded by a fixed sum of signed, shifted four-variable kernels <±z_1±z_2±z_3±z_4+b>^(-1/2); passing from spins to dimensions merely adds a bounded shift. Use the same two primary radial incidence forests on the original fourteen vertices. In forest A each ordinary variable z of primary colour A subdivides its own radial edge; the other (“foreign”) variables have no incidence links in A, and conversely in forest B. Allocate the six quartets whose singleton is 1 or 2 (bit-mask labels) to A and the other six to B. Each quartet has two primary and two foreign variables. Conditional on all primary variables and all radial values in a forest, the assigned quartet forms are two-variable signed difference/sum kernels on its foreign variables with arbitrary fixed translates. The actual six pairs have no cycle in either forest's foreign graph: the companion kernel-checks leaf elimination of every assigned quartet on the real physical flags.

Take the single forest Cauchy as before. Squared quartet kernels now have exponent one. A foreign leaf integral, uniform in all its fixed neighbours and signs, costs C log(2+R)/R since all ordinary bins are comparable. Integrate every foreign path before the primary incidence forest; the bound is independent of the conditioning. The remaining primary incidence links are an ordinary forest and can then be integrated over the original radial and ordinary variables. For unequal radial scales ≤O(R), an incidence with scale ratio ≥4 first yields its pointwise factor; on each remaining forest edge comparable scales give the same normalized harmonic bound. This order does not multiply two incompatible global moments. After the outer square roots each physical quartet contributes R^(-1/4) on each slice and each incidence contributes its original max(T_e,K_v)^(-1/4) per slice. In particular if all radials ≤C_1 R the incidences contribute R^-24 over both slices, the 12 quartets on both slices contribute R^-6, while the full radial count and weight cost R^28. There are at most logarithmically many radial bin assignments to absorb in δ. This part is O(R^(-2+δ)) without any matching-charge bound.

For max radial dimension K≥C_1R, Gauss forces all actual radials comparable to K. The genuine 48 stacked D/E side maps then cost K^-24 while their full matching-charge wiring remains contractive as above. At fixed radial list the remaining ordinary dimension factors pay their scalar Euclidean bin sizes, and the genuine charge-free squared quartet factors are integrated by the same foreign forests (or by the now simpler conditional quartets). Both slices supply R^-6. The connected true radial graph costs O(K R^13) assignments in that shell and their product face weight is ≤C K^14. Its contribution is O(K^-9 R^(7+δ)); summing all such dyadic K leaves O(R^(-2+δ)). This proves the asserted unrestricted radial sum and full-offset comparable shell.

There is also an **original finite-J** consequence, not just a limiting claim: PowerWindowFiniteMatchingComparison compared the true matrix on the whole unpinned low window, so it applies to any further physical input/output ordinary-colour boxes therein without filtering their matched offsets. For R→∞ and cR within its sufficiently small polynomial upper window, the normalized original one-band comparable-to-comparable block has norm ≤ C R^(-2+δ) plus the stated finite-J norm-comparison error, hence tends to zero. This rules out leading one-step pressure from that same-scale block, not mixing through other scales, a whole pressure bound, or a statement about unmeasured intermediate histories.

The remaining cofinal obstacle is hierarchically **unequal** exterior colours with unrestricted large charge. The four-variable line form can involve both small and large bins; the foreign leaf may then be too small to gain the largest required scale. The above comparable estimate has not been extrapolated to those regimes.

## Verification scope

FusedChargeComparablePressure.lean checks all four distinct true ordinary variables and their two foreign indices per physical quartet, the finite leaf eliminations, charge reindexing, the elementary pole-set separation and full-offset shell count. The orthogonal C-wire contraction and group/forest inequalities are the explicit analytic deductions above, not formalized infinite-dimensional integrals.
