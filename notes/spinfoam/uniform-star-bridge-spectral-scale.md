[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# One fixed opposite-curvature target has a genuine all-even-depth bridge rate; an explicit scale for the true cross spectral bridge

This companion complements the previously proved quantitative opposite-curvature result (where the target could depend on the depth). Fix one already reached exact regular all-acute 36/36 metric half ray v at given h,b,J. For almost every regular all-obtuse metric half ray w in its exact two-modulus family, the SAME chosen w is strictly reached in every positive even depth, with a positive geometric-in-depth lower whose rate is bounded below by the true minimum shared Kraus overlap at this J. A corresponding explicit positive eigenvalue scale is available for the previously established ordinary full bivalent-to-metric cross spectral bridge. These are actual full normalizations and paths, without assuming either eigenvalue is the global principal top. The multiplicative constants for one fixed target may depend on J and can be very small; do not confuse this with the earlier uniform source neighborhood, depth-dependent-target quantitative theorem.

## 1. Fixed regular target at every depth

Keep the complete physical shared Kraus A from the original bivalent block to the uniform full-colour seam block, and original full norm rho_h. For the regular v we know mu=|<v,A u>|²>0. Set B=A A†/rho_h, compact positive with ||B||<=1. Its spectral mean satisfies <v,B v>>=mu/rho_h, so there is a highest positive eigenvalue lambda_v visible on v, since the spectrum is compact away from zero. It satisfies lambda_v>=mu/rho_h. Let P_v project to that true B eigenspace. The linear functional w→<P_v v,w> is nonzero at v, since <P_v v,v>=||P_v v||²>0. The true all-acute and all-obtuse coherent metric half family spans are equal by the earlier exact boundary monodromy theorem. Therefore this functional is not identically zero on the all-obtuse family. It has a proper real-analytic zero set there after the same nonzero raw-polynomial normalization.

Also remove the countably many proper zero sets for <w,B^k v> at each positive integer k, as in the earlier true metric-to-metric even-depth proof. For every w remaining in this full-measure opposite-curvature regular family,

    lim_(k→infty) lambda_v^(-k) <w,B^k v> = <w,P_v v> != 0.

The ordinary compact spectral decomposition proves this by absolute summability of the grouped scalar coefficients (Cauchy on the spectral projections); every remaining eigenvalue relevant to v is strictly below lambda_v. Thus for all sufficiently large k the modulus is at least a fixed positive multiple of lambda_v^k. The finite initial k values are all nonzero by the same generic choice of w, so their minimum ratio yields a single constant c(v,w,J)>0 for every k>=1. By the original full unmeasured CP alternate path dominance we obtain

    <|w><w|,(Phi/rho_h)^(2k)(|v><v|)> >= c(v,w,J) lambda_v^(2k)
                                   >= c(v,w,J) (mu/rho_h)^(2k).          (1)

The same fixed w lies on the exact all-obtuse globally intrinsic regular metric family at the same sixty spin labels as v. This is positive even-depth transmission between fixed actual opposite-curvature regular metric caps. No projection onto the uniform interior colour, onto v, or onto w is inserted between the bands. The constant in (1) is NOT claimed uniform in J; the previous interpolation estimate supplied a uniform exponential form only by allowing a different regular target at each depth. Both results hold together.

## 2. Quantitative eigenvalue scale of the actual common positive bridge

For the original bivalent-to-metric pair u,v consider the true compact A†A spectral grouped coefficients c_lambda=<v,A P_lambda u> of metric-odd-depth-kraus.md. The maximal lambda_* with nonzero c_lambda exists and is positive. We can bound its size directly from the witness without any gap assumption. All terms with larger eigenvalues have zero scalar coefficient, so

    <v,A u> = <v,A P_(<=lambda_*) u>,

where the projection in this identity is from the actual spectral expansion of A†A, not an operation inserted into the spin foam. The right hand side has modulus at most sqrt(lambda_*) because both u,v are unit vectors. Hence lambda_*>=|<v,A u>|²=mu. The preceding proof of the actual full positive cross spectral bridge shows its original eigenvalue R>=lambda_*. Consequently

    R >= mu >= c_gamma J^-90 exp(-C_gamma J)

for the regular metric rays with the explicit minimum-datum lower. For the genuine limiting degenerate test in the exact regular metric LINEAR SPAN with the polynomial shared Kraus lower, the corresponding statement is R>=c_gamma J^-96 (not a regular-ray polynomial bound). These are explicit positive eigenvalue scales of the original whole physical T_h linking the two preparation/test rays, not eigenvalues of a measured colour compression. They still need not reach the global principal rho_h.

## 3. Explicit finite singular-value count for the real half Kraus from the known full uncut norm truncation

There is a useful independent quantitative compactness statement. The previously proved full uncut physical transfer truncation in compact-physical-transfer-arbitrary-interior-depth.md gives an operator norm error <=C_h K^(-1/400) when truncating both actual exterior slice dimensions and longitudinal spins at K. Let P_s^K be the orthogonal projection on the actual half source block H_s to exterior spin dimensions <=K there, with every admissible actual compact tag. If the fixed shared slice labels exceed K, take this subspace as zero. Since a physical half disk has 21 edge colours of which six shared are fixed, at most fifteen colours vary; each has at most K possible half-integer labels. Its twelve cap tetra tag spaces each have dimension at most K (there is an incident slice leg of dimension <=K). Thus dim P_s^K<=K^27.

For a unit u outside P_s^K, its rank-one Hilbert-Schmidt matrix X=|u><u| corresponds to an actual physical full cap vector whose colour support is excluded from the entire full finite-rank truncated operator. In particular its norm contribution satisfies ||Phi(X)||_HS<=C_h K^(-1/400), since the true truncated operator vanishes on it. The same whole shared Kraus positivity comparison as before gives

    ||A u||²=||A X A†||_HS <= ||Phi(X)||_HS.

Hence ||A-A P_s^K||<=sqrt(C_h) K^(-1/800). This is an actual finite-rank approximation of the FULL rectangular half map, not an internal radial measurement. The usual singular-value minimax bound on this approximation gives squared singular eigenvalue count at any threshold rho_h tau>0 for A A† at most K^27 whenever C_h K^(-1/400)<rho_h tau. Taking an integer K above the external fixed h and shared scales if needed therefore gives the explicit conservative bound for the normalized B:

    N_B(tau) <= C [1+H_max^27+(C_h/(rho_h tau))^10800],             (2)

where H_max includes those fixed external/shared maximum dimensions. The previous C_h bound is polynomial in the fixed h scale. This does NOT infer that B is trace class; the huge exponent is simply a finite spectral counting bound, valid for the genuine complete half map.

For instance put r=mu/rho_h. The ordinary positive B spectral measure at the regular source v has mass at least r/2 in [r/2,1], since its first moment is at least r and all its values are at most one. Only finitely many distinct eigenvalues (at most the multiplicity bound (2)) are in that actual interval. Thus some true B eigenvalue there has v spectral weight at least r/[2 N_B(r/2)]. This does not identify it as lambda_v and is not a lower on the true whole-T principal occupancy. It gives an explicit finite common-half spectral witness budget, without reconstructing the integral or introducing a different transfer normalization.

Verification: UniformStarBridgeSpectralScale.lean kernel-checks the scalar positive-window moment inequality and the actual 15 internal colour +12 tag count exponent ledger, pending under read-only environment. The fixed-target spectral limit and true singular count follow from the previous analytic compact CP decomposition and full norm truncation, with the exact geometry span equality used only at the endpoints. No new noncompact cutoff or full build was undertaken.
