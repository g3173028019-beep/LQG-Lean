[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Separated physical equatorial colors force decay even on the WHOLE macroscopic area rectangle

The earlier all-macroscopic one-band upper O(J^-13 polylog) uses the standard sqrt(J log J) narrow boundary windows. Here we prove an absolute operator-norm decay bound even when **every** physical macroscopic slice spin is unobserved within its entire O(J) interval: the equator colors of neighboring link triangles themselves impose enough competing constraints. Take the true ordinary 24-four-cell band, actual d_j weights, identity side sewings and any fixed finite real γ (bounds uniform, including ±137/500). For each J let the 24 equator dimensions d_(h_t) all lie in [cJ,CJ] and assume their adjacent triangles in the genuine link have
    |d_(h_t)−d_(h_t′)| ≥ c_sep J
whenever t,t′ share a link edge. Let P_macro project onto the whole set with all 36 slice dimensions in [cJ,CJ], ALL physical intertwiner tags, with arbitrary entanglement. Then
    ||P_macro T_h P_macro|| ≤ C_(c,C,c_sep) J^(−1/288) (1+log J)^C0 .
All radial labels, all noncompact Lorentz integrations, all finite signed side tag sums are included. This is a uniform polynomial decay of the complete macroscopic-to-macroscopic transfer rectangle, not a narrow-window bound, not full ||T_h|| on the unbounded slice Hilbert space. It uses genuine adjacent spin-area mismatches, not just dyadic label scales.

These separated equator families are present in the actual curved geometric project, not invented independent h configurations. The previously verified 12-dimensional equator-area box on the reflected curved Regge branch has independent area parameters for its 12 complement triangle pairs. No triangle is adjacent to its own bit-complement: a nonempty proper subset and its complement are incomparable, and all vertices in each link triangle are a chain, so the two complementary triangles have no common vertex. Thus adjacent triangles correspond to distinct coordinates in this box. Avoid the finitely many equality hyperplanes and take a smaller compact box with strictly positive minimum adjacent-area difference, choosing external spins by O(1) integer rounding. Nearby width-sqrt(J log J) actual packets also inherit this uniform separation. All areas remain macroscopic and the actual curved branch remains on shell in the preceding 48-cell exterior preparation. This is generic in the local area box, though the most symmetric unperturbed cube itself has coincident adjacent areas.

## 1. New true root gain from incompatible macroscopic areas, even at the SAME dyadic scale

Use the all-five-tag 2|3 physical K5 estimate and both possible root types from the two immediately preceding macro-band notes. Define H=log_2 J, signed radial deviations s_i=r_i−H, local operator gains D_i^A=4H+e_i^A and D_i^B=4H+e_i^B according to which cap lies on the two-tag side, and the two exceptional source/sink gains F^A=(7/2)H+f^A, F^B=(7/2)H+f^B. The previous side-root inequalities are valid for each direction:
    2e_i ≥ s_j ± s_i, s_j ± s_k, s_k ± s_i, s_k ± s_j,
    2f ≥ 2e_i, 2e_i−s_j, 2e_i−s_k,
where i,j,k are distinct ranks. The old cap-root bound 2e_i≥Σ s+s_i is now genuinely improved. When the equator h and the corresponding opposite-cap label n_i (or m_i) differ by ≥c_sep J/2, the root coupled intermediate s has d_s≥ |d_h−d_n|+1≥c_sep J/2 by actual SU2 fusion. The disjoint-support root-tag row norm in the new 2|3 map is then ≤C J^-1/2, rather than merely one. This is a bona fide extra H/2 in the negative log decay, even though both actual spins sit in the same macro dyadic scale.

Each physical edge of the link is shared by two triangles. The corresponding m_e is THE SAME slice label at both triangle caps, and similarly n_e. By the stipulated adjacent h difference, at least one of the two incidences has a macro mismatch with m_e, and at least one has a macro mismatch with n_e. For the bound CHOOSE exactly one such incidence for each cap color independently (if both qualify choose either). Denote the resulting six binary flags in a triangle by b_i^A for the root B/n mismatch and b_i^B for the root A/m mismatch. Across EACH link edge the two same-kind flags are exact complements, so the sum of all flags on the full 24-cell band is EXACTLY 72 (36 shared edges, two cap colors). We now have the true improved cap-root inequalities
    2e_i^A≥ Σ s+s_i+b_i^A H,     2e_i^B≥ Σ s+s_i+b_i^B H.
These can be used with all the earlier side-root estimates at the same time; no chosen root changes the physical amplitude or the unitary tag sewing. All bounded macro-ratio and dyadic rounding errors can as usual be moved into the same overall constants.

## 2. Exact local inequalities including the radial label counting

In the macro rectangle the row count of the output slice color on edge xy is at most const min(J,max(D_(r_x),D_(r_y))), not J for microscopic radial labels. This is the actual side Gauss inequality. Write its exponent as H+g_i at the corresponding opposite edge. For a triangle
    g_i≤0,   g_i≤max(s_j,s_k),   s_i≥−H.
Fix one of the six possible orders of its three s_i to make the latter bound linear. The orientation averaging weights from the all-tag band proof are three, five, three in EACH cap direction and one end of each kind. Thus the true local gain minus its exterior half-face weights, radial d_j weights-and-counts and one-way slice counting is ≥ −5H/24 + δ, where
    24δ=3(e1^A+e1^B)+5(e2^A+e2^B)+3(e3^A+e3^B)+f^A+f^B
               −8s1−12s2−8s3−12 Σ_i g_i.
All quantities are signed log exponents, not probability densities. The fixed −5H/24 baseline would allow a positive power J^5 for the full macro rectangle if we ignore the new actual mismatch incidence.

The following finite EXACT statements hold under these local linear bounds, where k is the number of its six binary flags:
    144δ ≥ 10 k H,
and, EXCEPT for the three flag patterns 000000, 101101, 111111 (each three bits in rank order on each cap),
    144δ ≥ 10 k H + H .
For pattern 101101 there are two additional exact bounds
    144δ−40H ≥ ±(3s2−H).
These are not optimistic averages of local mismatch bonuses: radial variables can adjust the relative root gain, and some individual local patterns really attain their lower margin.

For reproducibility the accompanying exact replay supplies 108 symmetry representatives covering all 6 orders × 64 flag patterns, with the two symmetries rank-1↔rank-3 and cap-exchange. It verifies 114 sparse Farkas identities in fifteen variables [s1,s2,s3,H,g1,g2,g3,e^A1,e^A2,e^A3,e^B1,e^B2,e^B3,fA,fB], including the extra equality forces at 101101. All inequality rows are the explicit ones above with denominators cleared, sign/order rows, and H≥0. All multipliers nonnegative rational with exact integer numerator and common denominator; no optimizer, finite spin tests or numerical inference in replay. SeparatedMacroPressure.lean checks the exact finite coefficient identities in base-65536 packed positive-negative natural forms (the individual column totals are strictly below the base, so no carry can mask any discrepancy), and the symmetry coverage. The analytic bound additionally tolerates bounded dyadic log errors by a fixed polynomial prefactor as in the earlier exact shell estimates.

For the all-zero flag pattern we have the stronger previously checked unflagged 1/6 deviation bound: δ≥(Σ |s_i|)/6, ignoring the helpful g_i≤0. It follows by averaging the e^A,e^B inequalities into the e_i,f of MacroBandAllPunctureGain and applying its exact Farkas certificate. In fact this bound is still available for every flag pattern by dropping the positive additional flag terms.

## 3. The actual shared radial geometry forces STRICT global margin

Define the nonnegative local residual μ_t=δ_t−5 k_t H/72. Summing the basic inequality and the exact 72 flags cancels the full baseline: Σ_t(−5H/24+5 k_t H/72)=0. Merely summing the local minima would give nondecay; the mandatory SHARED radial colors force a positive residual.

* If any triangle has a noncritical flag pattern, its μ_t≥H/144 directly.
* Otherwise suppose any triangle has pattern 101101. Across either of its edges whose omitted rank is 1 or 3 the same-kind flags 1,1 become 0,0 at the neighboring triangle. Of the three critical patterns this requires the neighbor to be 000000. That physical edge contains the rank-two longitudinal vertex: the very same s2 is present in both triangles. The local 101101 extra inequalities give μ_t≥|3s2−H|/144 and its zero-neighbor has μ≥|s2|/6. Their sum is ≥H/144 by the triangle inequality. No independent choice of radial shell at two adjacent triangles is permitted.
* The remaining case has ONLY 000000 and 111111. Across any edge the flags force neighboring opposite patterns. At least one all-six triangle exists. Its zero-pattern neighbors cover its three radial vertices (choose any containing edge for each). The sums of these DISTINCT zero-neighbor margins therefore dominate S/6, where S=Σ_i |s_i| at that all-six triangle. Also its cap-root lower bounds give e_i^A,e_i^B≥H/2−S and fA,fB≥H/2−S. Since g_i≤0, its δ≥H/2−(3/2)S, so its μ≥max(0,H/12−(3/2)S). If S≥H/24 the neighbors alone give H/144; otherwise the all-six margin ≥H/48 already suffices. Covering distinct zero neighbors avoids counting any local bound twice.

Thus Σ_t μ_t≥H/144 in EVERY possible actual radial hierarchy and allowed mismatch incidence. There is no assumed graph frustration from an invalid tag permutation: these are genuine shared spin labels, and the all-tag operator norms are exactly those sewn in the ordinary physical band.

We still have the independent unflagged macro-band deviation bound by forgetting all flags and using g≤0:
    global gain minus cost ≥ −5H+(2/3)Σ_x|r_x−H|,
where the minimum physical longitudinal degree is four. Combine this with H/144 via a convex weight 1/1442 on the unflagged bound. The resulting actual uniform inequality is
    global gain minus cost ≥ H/288 + (1/2163) Σ_x |r_x−H|.
Both constants are explicit, and the tail estimate remains centered at the physical macro scale, including arbitrarily microscopic or arbitrarily large longitudinal labels.

## 4. Physical operator bound and what remains of spectral pressure

Restore the true exterior half-face normalized weights, all radial color weights and counts, the opposite-side spin count by the genuine Gauss constraint, and the full signed side tensor networks in the established order. The just-proved strict margin leaves J^-1/288 times the 14 dyadic radial shell sum with summable factor exp2[−Σ |r_x−H|/2163]. Absorb the fixed logarithmic factors in the full vertex bounds by this tail, uniformly in h and real γ. The block-norm Schur inequality then proves the asserted decay on the complete macroscopic slice-area rectangle (no microscopic width assumption, no cap intertwiner rank factor). The identical column argument uses the other cap label counts. This is a genuine all-cost single-band operator compression over the full 36-color macro range.

This strict decay arises from the physical inter-cell mismatch of neighboring conserved equatorial areas. It complements the sharper J^-13 estimate within ordinary coherent-width windows, and is insensitive to how broad the wavepacket is inside the entire scale-compatible macro rectangle. It can be interpreted as a finite-scale pressure defect **within the macro slice sector** for generic separated curved punctures in the unrescaled physical transfer. The unknown full spectral radius for growing h might itself be small, and actual long unmarked strips can use arbitrarily large or anomalously small slice labels outside this rectangle. We neither assert positivity of general T_h nor infer that common normalized many-mode propagation fails without further control of that full operator. In particular the prior necessary positive-spectrum cluster condition is not treated as disproved. No claim about the whole unmarked 72-cell high-cost amplitude, global continuum gravity or the validity of LQG is made.
