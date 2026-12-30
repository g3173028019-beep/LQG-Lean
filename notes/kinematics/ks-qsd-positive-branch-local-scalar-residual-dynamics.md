[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The selected common scalar does not automatically conserve its local residual on an actual positive-frequency ordinary-QSD finite chart

The actual raw zero-volume transition gave a nonzero uncompressed local density residual commutator. The positive-clock collective-star witness separately proved actual positive-frequency nonzero local zero-volume probability current. We can now connect these: on a genuine finite retained ordinary full E/T chart with a sufficiently large positive-volume spectator and sufficiently many of the exact zero-volume B stars, the actual compressed local homogeneous-scalar residual itself has nonzero positive-frequency response. The result is for the additional common scalar model and explicitly selected finite history chart. It neither asserts a failure of the published original pure-gravity constraint algebra nor that a state already solving every independent local constraint must leave that constraint surface.

## Same actual graph chart, same ordinary words

Use the exact physical graph construction in the preceding positive-zero-volume-current packet: actual A star with unique bare zero-volume singlet x0 and a true one-arc Gauss target α with volume a>0 and h_α=<α,H_A x0>≠0; all local A one- and two-arc histories kept. Neighboring B region is the genuine permutation-invariant chart of r zero-volume bare stars with at most one excited B star but ALL one-/two-arc actual magnetic states retained at that excited star. Its original root-to-target vector h≠0 includes the full ordinary E/T source words. Its target-internal matrix H_Bint is unchanged as r varies. A positive-volume spectator has actual fixed eigenvolume L>0, with its own new arc outputs outside the retained spectator sector. We can choose L arbitrarily large among genuine positive eigenvolumes (for example a collection of actual fixed positive-volume spectator stars), not an arbitrary scalar replacement of the active volume. All V_A,V_B spectra in the chosen active finite chart are bounded independently of this choice.

Under the same true B permutation reduction, the exact common squared frequency and actual active operators are

    Theta_r=sqrt(r) Theta(t),  t=r^−1/2,
    Theta(t)=T_B0+t(T_A+T_Bint),
    T_X=−2 W H_X W,   W=sqrt(L+V_A+V_B).

Take the actual lapse selecting region A only, so the smeared gravitational squared frequency is T_A in the unscaled physical chart and the actual volume fraction is f=V_A/(L+V_A+V_B). The common homogeneous scalar local residual is precisely

    C_A,r=sqrt(r) C(t),
    C(t)= t T_A−{Theta(t),f}/2.

This definition is the same local residual used in the raw propagation equations; no independent local scalar field is being substituted.

## Distinct true positive frequency bands at collective limit

At t=0, for each fixed true A volume eigenvalue v the genuine B root-to-target matrix is rank two with positive eigenvalue

    λ_v=2 sqrt(L+v) sqrt(<h,(L+v+V_B)h>),

and normalized positive eigenvector χ_v=(b0+g_v/||g_v||)/sqrt(2), where g_v=−2 sqrt(L+v) sqrt(L+v+V_B) h. The active eigenvalues λ_v are strictly increasing in v because L>0, V_B>=0 and h≠0. In particular λ0 and λa for A volumes 0 and a>0 are both positive, distinct, and separated by positive distances from the other finite spectral groups not coinciding with them (within a same-volume degeneracy keep the entire corresponding band). Let P0(t), Pa(t) be the actual analytic finite-matrix spectral projections continuing these bands for sufficiently small t. At t=0 the chosen normalized vectors e=x0⊗χ_0 and u=α⊗χ_a lie in their respective bands. They are actual positive branch vectors of the limit, not a small angular substituted matrix.

Consider the actual residual block

    M(t)=<u, Pa(t) C(t) P0(t) e>.

At t=0 it is zero: C(0)=−{T_B0,f}/2, and f vanishes identically on the whole A-volume-zero sector so C(0)e=0. At nonzero t this actual block includes perturbations both of C and of the true spectral projections; neglecting the latter would be incorrect physical positive-sector perturbation theory.

## Exact first perturbative matrix element and large genuine spectator limit

The derivative of Pa contributes zero since C(0)e=0. The direct derivative of C contains the A term T_A and −{T_A,f}/2; the B-internal terms preserve the A volume and cannot connect x0 to α. Also f e=0. For the derivative of P0(t)e, on an eigenvalue μ distinct from λ0 the standard finite isolated-projection identity (differentiate [Theta(t),P0(t)]=0) gives projection of T_A e divided by λ0−μ in the A-volume-a sector. In that sector μ belongs to {λa,−λa,0}; write E_(a,μ) for these limit spectral projections, keeping any multiplicities. Since C(0)=−{T_B0,f}/2, its matrix elements from this sector to u acquire the factor −(λa+μ)/2. Combining with the direct volume-fraction derivative gives exactly

    M'(0)=<u,T_A e>
       − (λ0+λa)/2 sum_(μ∈{λa,−λa,0})
           <u,f E_(a,μ) T_A e> /(λ0−μ).

Only A-volume-a components contributing against α enter in this formula; any other degeneracies in the A spectrum are treated by the full spectral projectors. The denominators are nonzero by the actual distinct band values. This is the true first-order positive-band residual, not a raw commutator substituted for the physical one.

Expand at large genuine spectator L. These are ordinary finite-matrix expansions with all active volume matrices held fixed. Let b̄=<h,V_B h>/||h||². Then

    λ_v = 2 ||h|| [ L+v+b̄/2+O(L^−1) ],
    λa−λ0 = 2||h|| a+O(L^−1),
    λa+λ0=4||h|| L+O(1).

Moreover χ_v→χ_∞=(b0−h/||h||)/sqrt(2), with O(L^−1) norm error for each fixed v. The actual A-block transition is −2 h_α sqrt(L+a+V_B) sqrt(L+V_B) on the B factor, so

    H_+=<u,T_A e>=−2 h_α L+O(1).

In the A-volume-a sector,

    f = (a/L) I + O(L^−2)

in operator norm. Therefore the positive μ=λa summand in M'(0), measured against u, has numerator (a/L)H_+ + O(L^−1) and denominator λ0−λa≈−2||h||a. Its contribution after the overall −(λ0+λa)/2 factor is +H_+ + O(1). It ADDS to the direct ordinary A contribution instead of canceling it.

For μ=0 or μ=−λa the corresponding projected vector is orthogonal to u, while f=(a/L)I+O(L^−2). Its numerator is therefore O(L^−1) in the full finite matrix norm (||T_A e||=O(L)), the denominator is order L, and the prefactor order L. Each such term is O(L^−1), negligible. Thus the exact first derivative of the positive-band residual block has the asymptotic nonzero value

    M'(0)=2 H_++O(1)=−4 h_α L+O(1).

The actual original h_α is nonzero by the exact zero-volume to nonzero-volume Euclidean calculation. Select a sufficiently large finite true spectator eigenvolume L so this derivative is nonzero. Fix that L. Analyticity of the finite spectral projections then ensures M(t)≠0 for all sufficiently small nonzero t, in particular for actual finite integer r sufficiently large with t=r^-1/2. The original ordinary E/T internal matrices have been retained and their effect on these first-order formulas was handled by the exact A-block covariance, not discarded.

## Genuine physical consequence and limitations

At this actual finite r, the two bands Pa(t), P0(t) remain disjoint strictly positive spectral intervals of the complete retained raw common squared frequency Θ_r. The corresponding block of C_A,r is nonzero by the above argument. A bounded operator commuting with the actual physical K_r=sqrt(Θ_r) on the positive branch must have zero matrix between such disjoint spectral bands. Hence the genuine compressed physical local residual does not commute with the chosen common positive scalar frequency on this actual finite chart. Its Hermitian Heisenberg derivative is nonzero, and a normalized positive-frequency physical state exists whose local residual expectation changes in a nonzero scalar time interval.

This demonstrates that local residual preservation is a genuinely separate dynamical condition for the selected common homogeneous scalar model: it is not guaranteed by merely being on its exact total positive-frequency shell. The proof does not claim an initially jointly annihilated local-constraint physical state exists in the chosen band, or that its constraints necessarily fail if such a state exists. Nor does it claim an effect that survives the smooth macroscopic refinement or all possible unbounded full graph extensions. All bands and spectral perturbations are from the explicit complete chosen finite original graph-history compression, which keeps the actual angular one-/two-arc channels retained in A and B. The original ordinary E/T gravity was not modified, and the matter distinction is explicitly the same selected homogeneous scalar. Lean verifies the exact spectral-derivative factor algebra and collective scaling, while the actual finite spectral perturbation, volume-function expansion and physical nonzero response are analytical, based on the earlier genuine tensor transition.

