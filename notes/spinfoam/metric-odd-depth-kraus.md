[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True unmeasured multi-band transmission and a common positive spectral bridge to the same regular 36-colour metric cap

The complete one-band nonzero metric result in uniform-middle-star-full-propagation.md is now extended to **the same fixed intrinsic metric coherent cap** at every sufficiently large odd number of original unmeasured bands, together with a genuine common positive spectral mode linking the two ends. No projection onto the 36-colour sector, geometric ray, or fixed internal spin is inserted at *any* intermediate depth. The normalization is the actual full T_h norm. This argument does not require the full pressure to be attained in the reachable geometric sector.

Let u be the original bivalent half-cap vector in its genuine shared-slice block H_s and v be ANY of the regular whole-metric half-cap vectors constructed for the 36-colour target block H_t, such that its one-band actual shared datum ξ already satisfies <v,A_(t,s,ξ)u>≠0. There is such a fixed ξ and v for each sufficiently large J,b and for all 128 reflected branches at the common metric axis length proved in metric-branches-unmeasured-spectrum.md. Put A=A_(t,s,ξ). The genuine full mirror-integer rephased transfer Φ=F T_h F, acting on the whole Hilbert-Schmidt block algebra, is compact self-adjoint and completely positive. Its actual Kraus family A_(t,s,ξ) includes the complete original half-band inner sums; in particular the present A is NOT the f=g=0 component of such a sum. Let X=|u><u|, Y=|v><v|.

## 1. A true Kraus map is compact, including its unreduced colour directions

Regard A as bounded rectangular map H_s→H_t, with no restriction of any state inside those spaces. If u_n is a bounded weakly null sequence in H_s, its rank-one X_n=|u_n><u_n| is weakly null in Hilbert-Schmidt space: the pairing with any Hilbert-Schmidt matrix C is <u_n,C^†u_n>→0 since C is compact. Compactness of the ordinary full Φ gives ||Φ(X_n)||₂→0. The actual single shared Kraus term is positively dominated in its output block:

    0≤ A X_n A^† ≤ Φ(X_n)_t.

The positive-order Hilbert-Schmidt norm is monotone, so ||A u_n||²=||A X_n A^†||₂≤||Φ(X_n)||₂→0. Thus A is a genuine compact operator even without restricting interior colour labels. Its squared operator norm is ≤ρ_h:=||Φ||, by the same inequality applied to unit u.

## 2. Alternating ordinary forward and backward bands

The genuine block Φ_(t,s) dominates Ad_A in complete-positive order (it is the Kraus sum with this one actual shared datum removed from the difference). Self-adjointness of the **original full** Φ gives Φ_(s,t)=Φ_(t,s)^†, hence it dominates Ad_(A^†) in positive order. This follows either by self-duality of the positive Hilbert-Schmidt cone or by taking adjoints of the actual block Kraus sums; no assumption that each forward physical tag basis literally equals the corresponding reverse basis is necessary. Extend these two rectangular Kraus maps by zero on the other actual direct-sum source blocks. Each is dominated by Φ on the positive cone of the whole block algebra.

Composing these positive-order bounds gives, for every k≥0,

    <Y, Φ^(2k+1)(X)>_HS ≥ |<v, A (A^† A)^k u>|².                  (1)

This is a sum-order lower on an ordinary physical positive map, not time evolution within a measured two-dimensional subspace. At every intermediate step the complete positive sum remains; one lower term is the genuine full shared-history composition (equivalently, using the adjoint representation of the whole reversed CP block). The intermediate Hilbert spaces H_s,H_t themselves contain ALL actual interior spin configurations and invariant tags compatible with their real shared seam labels. We did not project onto u or v in the middle.

Set B=A^† A, compact positive on H_s. Decompose its positive eigenvalues λ into distinct spectral subspaces P_λ and write

    c_λ=<v,A P_λ u>,  <v,A B^k u>=Σ_(λ>0) λ^k c_λ.

There is no zero-eigenvalue term because A annihilates ker B. The scalar series is absolutely convergent: the vectors A P_λ u belong to mutually orthogonal range subspaces, and Cauchy against the corresponding orthogonal projections of v gives Σ|c_λ|≤||v||||Au||. At k=0 the sum is nonzero. Hence some positive λ has c_λ≠0; compactness ensures a largest such λ_*>0. The remaining contribution, divided by λ_*^k, tends to zero by dominated convergence of the absolutely summable scalar coefficients and strict smaller positive eigenvalues. Therefore

    lim_(k→∞) λ_*^(-k)<v,A B^k u> = c_(λ_*) ≠0.

As a consequence (1) implies for ALL sufficiently large k (not merely a subsequence)

    <Y, Φ^(2k+1)(X)> ≥ (|c_(λ_*)|²/4) λ_*^(2k) >0.             (2)

In full norm units the lower becomes (|c_(λ_*)|²/(4ρ_h))(λ_*/ρ_h)^(2k); λ_*≤||A||²≤ρ_h. This is a nonzero unmeasured odd-depth amplitude between the SAME chosen bivalent and globally metric cap rays. It does not assert a useful uniform spectral rate as J grows. For the finite 128 possible branch rays at fixed b,J one may choose the maximum of their finite thresholds so that all are reached simultaneously at every sufficiently large odd depth.

## 3. The actual positive spectral bridge is not just individual geometric occupancy

This further improves the previous positive self-spectral-weight bound: the bivalent preparation and metric cap have a **common positive spectral eigenvalue**, with a strictly positive cross projection. Let E_λ be the genuine spectral projectors of the full compact self-adjoint Φ and write r_λ=<Y,E_λ X>. These real scalar coefficients are absolutely summable by Cauchy on the spectral projections (X,Y Hermitian and Φ preserving Hermiticity). They are not presumed nonnegative individually. The actual sequence s_n=<Y,Φ^n X> is nonnegative for every n≥0 by CP. Its sufficiently large odd terms have (2).

Let R>0 be the largest absolute nonzero eigenvalue with a nonzero r_λ. It exists by compactness and the nonvanishing odd sequence; (2) also gives R≥λ_* since otherwise the full cross coefficients would decay faster than that lower. Write r_+,r_- for the coefficients at +R and −R (zero if that eigenvalue is absent). Compactness and absolute summability give

    lim s_(2k)/R^(2k)=r_++r_-,
    lim s_(2k+1)/R^(2k+1)=r_+−r_-.

Both limits are nonnegative, and at least one of r_+,r_- is nonzero by definition of R. Therefore r_+≥|r_-| and r_+>0. In particular a truly common POSITIVE eigenvalue R of the original ordinary full T_h links the bivalent and exact regular metric rays, with positive cross overlap <z_metric,E_R x_biv>=r_+ after the integer mirror phase (trivial here). The ordinary pair of consecutive depths normalized by that actual R has adjacent average tending to this positive cross coefficient. This is not merely a claim that each ray individually overlaps some possibly distinct positive modes. We do not identify R with the largest global eigenvalue ρ_h, and no persistence under normalization by ρ_h if R<ρ_h is implied.

Verification: MetricOddDepthKraus.lean kernel-checks the alternating positive-order domination for arbitrary depth and the scalar noncancellation margin. The compactness argument, the actual full mirrored rectangular Kraus identities, and the compact self-adjoint spectral decomposition are the explicit analytic parts. No new noncompact integration or side-tag truncation has been invoked.
