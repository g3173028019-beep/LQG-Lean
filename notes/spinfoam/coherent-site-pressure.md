[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True noncompact coherent-source site Hilbert-Schmidt improvement and complete outgoing pressure

On the same original Lorentzian EPRL band as radial-cross-shell-pressure.md, let X be a fixed normalized product of the actual source LS coherent tetra tags, in a compact strictly nondegenerate regularly closed intrinsic source patch with all its h/slice dimensions comparable to J. It includes the genuine curved reflected geometric source examined before. The true ordinary full unmeasured output vector now obeys

    ||T_h X|| <= C_epsilon J^(-173/6+epsilon) (1+log J)^B.        (1)

The exponent 173/6 is about 28.83, improving the earlier full source norm exponent 80/3≈26.67. All genuine outgoing slice colors and ALL their physical invariant shapes are included, as are the ordinary radial sums and all noncompact group integrations. The stronger actual analytical ingredient is a new fixed regular source SITE Hilbert-Schmidt estimate, not merely a different finite color counting. No additional outgoing geometry constraint or projection is used.

## 1. Actual regular LS source has small reduced density on any two legs

The earlier root pressure argument of difference-shell-pressure.md established for a genuine normalized regular source invariant I in its actual pair-recoupling split:

    |c_s|² <= C J^-1/2 for s>=c0 J,

and exponentially small squared mass in the remaining small-s sectors. Recall why: the raw pair probability of each total s is bounded by the largest actual coherent magnetic binomial probability times d_s/d_j, using the true partial trace of the pair spin projector. It is O(J^-1/2) uniformly on each regular two-normal pair because its two face normals are separated from both equal and antipodal directions. Projecting both pairs to their normalized singlet gives the exact factor 1/sqrt(d_s); the actual raw invariant-projected norm squared is bounded below by c J^-3/2 on this closed regular LS patch. The exponentially small low s tail follows from the actual nonvanishing two-face resultant and its coherent magnetic Hoeffding bound. These estimates are valid for ANY of the three genuine pairings, uniformly at the fixed compact nondegenerate shape patch.

The corresponding reduced density rho_ac=Tr_(other two) |I><I| on any selected pair of actual magnetic legs a,c is block diagonal with normalized sector value |c_s|²/d_s times identity on the true irreducible V_s. This is exactly the normalized invariant singlet recoupling, including the unitary physical dual if one slot orientation is reversed. Hence we have BOTH

    ||R_I||op <= C J^-3/4,      ||rho_ac||op <= C J^-3/2,      (2)

where R_I is the matrix pairing any two legs against the other two. The first was previously used at the actual root. The second is especially useful when this prepared regular source tetra is a nonroot integrated site.

For clarity the following trace inequality is immediate from realifying the actual pure state as its Schmidt matrix R. For arbitrary operators A on the selected magnetic pair, B on its complementary pair,

    |<I,(A tensor B) I>| <= ||rho_ac||op ||A||_1 ||B||op.

Indeed with the exact vectorization it is the trace pairing Tr(R† A R B^T); move R past the trace and use ||R B^T R†||op<=||R||op²||B||op. This does not assume independent magnetic marginals of the two physical legs. The analogous single-leg bound uses the exact irreducible SU2 marginal I/d_a originally employed in the all-tag integrated site argument.

## 2. True noncompact site estimate: combine BOTH physical envelopes at small relative rapidity

Use the actual integrated site map B of one-fixed-face-root-flattening.md and full-macro-area-window-operator-bound.md. It has matching leg u, two rim legs a,c and root spoke b. At the fixed prepared source site ALL FOUR of its incident actual colors are macro. As before, on a ball of radius R0=C log(2+D_max), take f(x)=phi(x) 1_ball with phi(r)=r/sinh r. Keep the true normalized minimal-K transfers and the actual root spoke W_b(x)=T_b(o,x)/phi(x), uniformly bounded in its operator norm. The site map has integral B=∫ f(x)(E_x^a tensor E_x^c tensor W_b(x)) C_u E_x^(u dagger) dx, where C_u is the actual normalized compact isometry for the chosen source invariant with its 1/sqrt(d_u) normalization factored out. As in the earlier site argument, the squared HS norm of B/sqrt(d_u) has its actual overlap at x,y as the normalized source-state matrix pairing of the two rim compressed transfers, the matching compressed transfer and W_b(x)†W_b(y). All orientation conjugations and epsilon maps are unitary, so they do not alter the reduced density spectra or these norm estimates.

Let r=d(x,y) be actual hyperbolic distance. The true minimal-K op envelope on each of the three carrier legs is C phi(r). Its actual nuclear/trace norm envelope is C phi(r) (1+1_(r<1) r^-2), as previously proved uniformly for each label. The bounded root-spoke product costs only a constant. Therefore, using the ordinary single-leg reduced density I/d_a and the exact trace/op argument, the old physical overlap majorant is

    C J^-1 phi(r)^3 (1+1_(r<1) r^-2).

For the SAME actual normalized source overlap, take instead the two rim legs a,c as the selected pair and the remaining two as complement. By (2) and the two actual rim nuclear envelopes, its majorant improves away from the diagonal to

    C J^-3/2 phi(r)^3 (1+1_(r<1) r^-2)^2.

Either bound is valid at every actual normal pair; take their MINIMUM, rather than trying to integrate the second by itself through its nonintegrable apparent small-r singularity. On real H³ the distance radial volume is proportional to sinh² r dr. For 0<r<a0=J^-1/4 use the original one-leg bound and phi<=1, sinh²r<=C r². Its radial integral is at most C J^-1 a0=C J^-5/4 (the integrand grows at worst like r^-2 before multiplying by the volume). For a0<=r<=1 instead use the two-leg bound; its radial integral is at most C J^-3/2(1+a0^-1) <= C J^-5/4. For r>=1 the two-leg envelope is C J^-3/2 phi(r)^3, integrable on actual H³ since sinh² r phi³ decays with one genuine exponential factor. Thus the MINIMUM of the two complete true overlap majorants has uniform radial L1 norm O(J^-5/4).

The previous site HS calculation is precisely the f(x)f(y)-weighted overlap. The symmetric positive distance majorant just obtained has uniform integral O(J^-5/4) over y for every actual x by hyperbolic homogeneity; ordinary Schur on L²(H³) gives the same bound for its integral-operator norm. Also ||f||_2² = O((1+R0)^3) in the true volume, since sinh²(r) phi²(r)=r². Therefore on the truncated proof's ball,

    || B_source / sqrt(d_u) ||HS² <= C (1+R0)^3 J^-5/4,
    || B_source / sqrt(d_u) ||HS <= C (1+R0)^(3/2) J^-5/8.  (3)

This is a genuine extra J^-1/8 compared to the old site HS bound J^-1/2 for its actual macro rim dimensions. The fixed normalized source and its true pair density were used; no additional shape or normal test was imposed on output or surrounding sites. The argument explicitly treats the potentially troublesome arbitrarily close actual Lorentz normals, instead of applying an away-from-diagonal bound to an uncontrolled small-distance contribution. All constants are uniform on the specified regular source patch at the actual fixed gamma. The usual complete 10-wedge spherical noncompact tail, uniform for every actual fixed normalized tag, restores the original vertex with the same improved exponent: choose the same logarithmic ball constant sufficiently large to absorb the now stronger but still fixed polynomial dimension cost and the finite all-tag ranks. This is exactly the prior full tail restoration; the improved source estimate does not require an unproved saddle approximation or finite relative-boost support.

## 3. Use this actual HS gain at every nonroot source choice

The original all-tag 2|3 integrated tensor flattening matches the four nonroot sites in two physically paired groups, and for each matched two-site synthesis one site carries the direct-sum operator bound and the other the HS estimate. Transposition/dualization of the pair allows either site to take the HS role; the complementary operator estimates for arbitrary variable tag superpositions and their joint entanglement are already symmetric in that pair. When the fixed regular source cap A lies at any one of the four nonroot sites, take it as the HS member of its actual matching pair. Its partner, including all its possible tag multiplicities, uses the ordinary direct-sum operator bound. Joint root/pair coefficients are handled by the same squared-sum orthogonality as the prior all-tag proof; the fixed source vector contributes no tag multiplicity or entanglement rank. If source A lies in the larger three-tag group and the root is a variable other tag, apply this enhanced source-site estimate uniformly to each actual root coefficient slice before the true Cauchy and orthogonal-root-block sum. If source A lies in the smaller two-tag group, insert its fixed vector before the same pair synthesis. Thus the actual full local flattening bound improves by J^-1/8 for EVERY choice of root not equal to A. If source A itself is root, use instead its previously established actual root gain J^-3/4 from (2), with no nonroot source-site factor.

This is compatible with all the original source/sink reordering and true side-tag tensor frontier contractions: the initial prepared state is the product of its actual fixed source tag vectors, and the operator at each stage acts on the rest of the active frontier with arbitrary side/output entanglement as before. No fixed outgoing tags are used. In the precise 51-coordinate physical ledger of radial-cross-shell-pressure.md, for each root choice other than A=0 replace its base exponent B by B+H/8, reflecting (3); retain every true root-spoke difference and cross/ equator comparison gain for that choice. When root is fixed source A use its exact 3H/4 root gain in place of the weaker source equator difference bound. Source conditions m_i=H+O(1) and g_m=0 remain valid, and the true new radial counting gains are unchanged. Thus the whole source computation still uses ALL actual outgoing shell colors, side tag sums and unrestricted normal integration.

## 4. Exact improved physical source pressure and unrestricted depths

With these precise analytically justified cells the actual local source ledger has

    G-C >= 173 H/144,

proved by twelve exact rational Farkas leaves across the three physical radial-order symmetry representatives and the necessary actual output slice/equator comparison branches. In each of the twelve leaves ALL 51 physical coordinate coefficients, the source equality rows and their nonnegative inequality multipliers are checked without numerical spin samples. The 51-coordinate ordinary shell constraints and input-source block dimensions are identical to radial-cross-shell-pressure.md except for the just described explicit nonroot base addition. As before, bounded dyadic log errors remain uniformly absorbed by the fixed coefficients.

Summing over the 24 original physical cells gives negative gain 173H/6. The previous unbounded all-ordinary-log coercive bound remains valid because the fixed-source count is only smaller and every new actual row is an additional genuine gain; we can retain all the former source rows and improve them. Averaging with an arbitrarily small fixed weight of that all-log coercivity restores the entire infinite ordinary and comparison shell sum. The true radial/slice row/column count for this fixed source is exactly the same as in the previous source pressure proof. Thus (1) applies to the actual original full output norm, not a selected scalar transition or a finite spin operator approximation.

At the specified actual sharp curved reflected h/source pair with ordinary B=Theta(J^-141), the established whole pressure bounds c J^-48<=rho_h<=CJ^-7+epsilon remain true. The complete normalized direct floor is of order J^-134-epsilon/polylog as before. But for the same actual fixed regularly prepared input X and all true integer depth k>=1,

    ||(T_h/rho_h)^k X|| <= C_epsilon J^(-173/6+epsilon) polylog / rho_h,

and its true full spectral projection onto |lambda(T_h)|>=q rho_h satisfies

    ||E_q X||² <= C_epsilon q^-2 J^(-173/3+2epsilon) polylog² / rho_h².

A significant unconditioned response or positive principal occupation of these particular source rays now necessitates a full pressure of order at most J^-28.833... (up to arbitrary small exponent/log losses), rather than the previous J^-26.666.... It is still conditional, because the actual rigorously positive full radius lower is only J^-48. We have therefore advanced the real fixed-source dynamical constraint via a complete noncompact Hilbert-Schmidt estimate, without falsely claiming the full relative occupation gap closed.

## 5. Independent exact verification

coherent-site-pressure-replay.py reconstructs all the physical local rows with the new nonroot gain, twelve comparison-tree Farkas leaves and every signed coefficient in 51-dimensional space. It runs no optimizer. The JSON is the exact witness and packed record. CoherentSitePressureRows and CoherentSitePressureCertificate check the native finite integer equalities, no-carry bound and actual global exponent. The angular geometry, genuine SU2 pair density proof, actual group trace/op bounds, combined H³ integrable envelope and full side/normal gluing were analytically derived here from the exact physical preceding lemmas. No heavy numerical test, paper correction or altered dynamics is used.
