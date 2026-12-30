[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual finite-J compact-normal balanced-exterior suppression up to any subhalf growing low/radial scale

This advances the remaining original finite-J jointly growing radial/ordinary sector in a different way than the small-radial complement estimate. For every fixed a<1/2, the genuine finite-J ORIGINAL carrier integral on the part with both high intermediate normals in a sufficiently slowly growing compact ball, **both exterior ordinary slices in comparable dyadic shells R≥J^λ**, and ALL physical radial dimensions ≤J^a, is o(J^−48) for any fixed λ>0 with λ≤a. It retains all actual variable matched offsets, every cap and side shape, arbitrary unequal radial dimensions within that budget and all D/E normal integrations. The proof does not use the limiting kernel or replace t-dependent finite local symbols by their diagonal limits. It retains the two actual axial low fields as weighted L² operators after the transverse integral is bounded. The restriction to compact HIGH normals is real: their escapes are not estimated here. This also does not treat generally unequal ordinary exterior shell geometries. No full unrestricted finite-J pressure coefficient follows.

Use the same designated matching family with twelve fixed genuine matched equator reference spins a_e comparable to J, actual m,n offsets supplied by the true cap Gauss condition, and genuine full original finite-J operator. We use physical dimensions d=2j+1 throughout when counting, with harmless fixed spin/dimension comparison constants. In each flag root the actual K5 at C, the radial pair as in the prior charged low-geodesic calculation. Impose a smooth bounded product cutoff χ_T(d(o,X_A))χ_T(d(o,X_B)) for the two high normals, T=τ log J, with τ>0 sufficiently small below. All radial colors are truly restricted only by the upper J^a of this statement. There is no restriction on the two other normals x,y at D,E. The cutoff defines a selected integral, not a physical measurement or a positive subchannel. We neither compare its value monotonically to the real uncut transfer nor assume the omitted part is small.

## 1. Uniform magnetic-affinity estimate allowing t-dependent rank multipliers

A new strengthening of the preceding Beta line estimate is useful here. Fix any real γ and actual minimal-K magnetic j,p. With a=j+p+1, b=j−p+1, S=a+b and d=min(a,b), the absolute axial affinity of the two logit densities bounding the true return has the exact representation

    h(a,b;t)=E[(1+2 U(1−U)(cosh t−1))^(−S/2)],
    U∼Beta(a,b).

Indeed the product of the two shifted positive logit density denominators is (1+exp z)^2+2 exp z(cosh t−1), and division by the unshifted density gives the formula in ordinary Beta coordinates. The real Immirzi phase has modulus one. This identity uses the actual minimal carrier magnetic vector, not a coherent replacement.

For every a,b≥1 the usual independent unit-rate Gamma realization U=X/(X+Y) gives a uniform elementary concentration bound for U≥a/(2S), 1−U≥b/(2S). For instance X≥3a/4, Y≥3b/4 and X+Y≤3S/2 suffice; the Gamma Laplace transform (1−u)^−a and the Chernoff estimate give violation probability ≤C exp(−c d) with absolute c>0. On this event U(1−U)≥ab/(4S²)≥d/(8S). Consequently

    h(a,b;t) ≤ C exp(−c d min(t²,1))

for all t, because log(1+d(cosh t−1)/(4S))≥c' d min(t²,1)/S. This is a POINTWISE envelope uniform in the full magnetic range. In particular

    ∫_|t|≤2T sup_{min(a,b)≥D} h(a,b;t) dt
       ≤ C (1+T)/sqrt(D) , D≥1.                      (1)

There is no need to interchange a supremum with a family of known fixed-p integrals and pay the number of such p. That would have been invalid.

For the true two low carriers j,k in the full unitary Lorentz representations, their axially translated magnetic Gram on the initial minimal-K tensor is diagonal in each separate magnetic number. Restrict its input to total magnetic m. Each allowed magnetic pair p,q with p+q=m has at least one deficit 1+j−|p| or 1+k−|q| ≥ c[1+dist(m,{±j±k})], by replacing the two numbers by their signed extremes. Thus the operator norm of this compressed two-time Gram is bounded by (1) with D comparable to the pole-distance, as a function of time difference. Let f be an arbitrary vector in that total magnetic sector, with arbitrary Hilbert spectators, and let D_t be an arbitrary bounded operator on the sector itself, with sup_t||D_t||≤A. The exact full-carrier line vector V(t)=U(a_t) E_o D_t f on |t|≤T satisfies

    ||∫ V(t) dt||²
      ≤ C A² (1+T)^2 (1+dist(m,{±j±k}))^(−1/2) ||f||².       (2)

This follows by integrating absolute two-time inner products, using the compressed Gram OP norm above on the two independent time-dependent vectors D_t f,D_t' f. In particular the proof does not require D_t to commute with the individual magnetic projectors, only preserve the recorded total magnetic number. Scalar phases and cutoffs may also depend arbitrarily on t within their modulus bound A.

The actual weighted two-site positive projection estimate of joint-line-pair-decay.md / axial-pair-comparable-pressure.md applies to (2) BEFORE projecting onto minimal K at the two exterior spatial normals x,y. For the true root/coincidence weight w(x,y)=φ(ox)φ(oy)h(xy) (h(r)=1+1_(r<1)/r), the integrated positive tensor projections have operator norm ≤C_ε(d_jd_k)^(-1+ε). The same is true for the more separable root-singular weight used there. It follows that the projected actual integrated line map has weighted L² norm

    ≤ C_ε A (1+T)(d_jd_k)^(-1/2+ε)
                       (1+dist(m,{±j±k}))^(-1/4).            (3)

It is uniform over all spectators and covariant under a fixed common left translation of the line by a group element in a bounded ball: absorb that unitary in the two spatial projections, translate x,y together, and φ-root weights change by only bounded factors. The coincidence weight is invariant. This strengthening is crucial because the finite-J high cap multipliers below DO vary with t and with genuine low-pair rank s. Using the old fixed magnetic mixture formula without the above new sup bound would not justify this step.

## 2. Genuine finite-J transverse integration and straight shifted lines

Let the near-root high rays at AB,AC,BC be z,z_A,z_B. Use affine δ_A,δ_B relative to the unit ray z; all three are the actual coherent resolution variables of the original three high edges, with their exact dimension prefactors. The preceding finite-j-rank-angle-thick-line.md gives the following removals with O(J^−M) error for every fixed M after all polynomial bounded physical tag/label counts and true group integrations on this compact-high-normal part. Since all pair ranks s and offsets are O(J^a) with a<1/2, choose A sqrt(J log J) in its exact rank test and restrict the two angular displacements to a smooth bounded mask supported on

    |δ_A|,|δ_B| ≤ ρ = C exp(T) sqrt(log(2+J)/J).

Then by its genuine nonstationary angular argument restrict each transverse high-normal impact coordinate to |b_A|,|b_B|≤η=J^(-1/2+χ), where χ>0 is arbitrarily small and τ>0 is sufficiently small relative to χ and the chart constants. These are two independent smooth product masks; the errors are bounded on the actual original compact-normal integral, not an identity between that integral and the limiting kernel. The retained b masks are independent of the axial t variables; their removed region was integrated with the actual high phases. All D/E variables remain uncut in this removal.

At fixed base ray z and b in this support, use the actual hyperbolic factorization in the compact basis (z,Jz)

    H=XX†=g_b diag(e^t,e^(-t)) g_b†,
    g_b=[[1,0],[conj(b),1]],    X=g_b diag(e^(t/2),e^(-t/2)).

This is an allowable local boost section; any other compact endpoint rotations cancel or act unitarily on the legitimate invariant legs. The normal Haar is a constant times exp(2t) d²b dt. The base ray transformed by X† stays on z and the other high ray transforms into the affine relative coordinate

    ζ = e^(−t) δ/(1+bδ)

in the SAME frame. In particular no t-dependent rotation of the low rank-s vector's quantization axis was inserted. The two true high inverse norm-squared cocycle factors at this normal exactly cancel the exp(2t) in Haar, leaving

    (1+|δ|²)/[|1+bδ|²+e^(−2t)|δ|²],

bounded uniformly, since |bδ|≪1 on the retained tube. Their true norm phases retain modulus one. The original χ_T(d(o,X)) implies |t|≤T. Thus after this exact factorization all the scalar high norm/cutoff/phase weights along the line are bounded; it is unnecessary to take absolute values inside the t integration.

Now expand the true finite high-pair cap in this local coherent frame. For fixed physical rank s and signed high defect q, its normalized output (or adjoint equivalent) is a sum of |s,m〉 with m=q+ℓ (possibly both signs reversed by the phase conventions), ℓ≥0, each coefficient bounded by

    ε_ell = (C J^a sup |ζ|)^ℓ/ℓ!.

This is directly the falling/rising exact spinor coefficient of power-window-finite-matching-comparison (from expanding the leftover symmetrized slots). The true b_s≤1 and every residual high overlap/modulus factor is ≤1; no phase is discarded inside the axial integration. Since |ζ|≤C exp(2T) sqrt(log(2+J)/J) throughout, choose τ also such that a+2τ<1/2. Then ∑_ell ε_ell(1+ell)^m≤C_m for each fixed m; for fine J the argument of the exponential series can be ≤1. The s-dependent complex coefficient and actual high phases can be kept as the bounded diagonal operator D_t on each total magnetic q+ℓ sector in (2)–(3). This is a genuine termwise decomposition of the finite polynomial, not replacing its rankwise projectors by a common q vector. The low Lorentz transports along X=g_b a_t are exactly that translated axial group. Its fixed shear g_b is bounded and may be moved to the spatial projections as in (3).

For each ℓ, the low two-leg line bound therefore keeps the desired pole-distance factor for its shifted magnetic number. The elementary inequality

    <dist(q+ℓ,S)>^(-1/4) ≤ <ℓ>^(1/4)<dist(q,S)>^(-1/4)

follows by the triangle inequality, with <x>=1+|x|. Thus summing the genuine finite shift series costs a uniform constant in (3), preserving the charge-controlled pole-distance gain of the ORIGINAL finite-J A and B line fields, independently of the true low rank budget. Their direct sums over a recorded charge retain uniform controlled-operator bounds; there is no summation cost of the input or output charge register.

## 3. C root charge fusion and the high-dimensional normalization power

At the rooted site C the two actual angular rays are both within O(ρ) of z, and its high-pair symbol has the same finite magnetic shift decomposition with summable coefficients. For each fixed ℓ_C its complete (ν,s) rank/charge map, relative to the actual chosen first-root-ray frame, is a diagonal bounded multiplier followed by the physical orthogonal embedding into |s,±ν+ℓ_C〉. This is an actual orthogonality jointly in s and ν at fixed shift. The two matched flags may have different frames and different fixed shifts; their respective source and range projections are still pairwise orthogonal in ν. Consequently the full fused shared rank-s wire is a contraction of the shifted type in fused-charge-comparable-pressure: the reindexing (σ,ν)↔(τ=σ+ν,ν) on the physical matched-color registers is unchanged and summing the complete fixed-shift operator over charges costs no rank or charge count. Its bound is multiplied by the two ε_shift factors; the uniform summability above handles the complete actual finite shift series. Controlled exterior line operations and the copied/merged physical charge registers are exactly as in the previous fused proof. This uses the **C-rooted** construction only; no switch to a different high root or inconsistent normal cutoff at another flag is made.

For fixed δ_A,δ_B,b_A,b_B, the line operators just derived sit on the two actual A/B incoming/outgoing low carriers, with C root pair, real D/E compact stack maps and vacuum/radial transfers in their original physical parity wiring. The two different A/B shears do not cause a problem: each line's weighted L² bound is taken separately against the same genuine root/coincidence weight, and the middle operator is the fixed-normal real D/E/C contraction. The positive high-dimensional normalization of the original coherent resolutions contributes O(J³) from the three actual high edges and O(J^(-3/2)) from extracting the three high pair normalizations. This is exactly their finite normalization, not an imposed geodesic replacement. Matched source/target dimensions are comparable to the high reference by the physical cap Gauss bound on B.

Now take absolute integration ONLY over the two small affine angular displacements and two transverse normal impact coordinates, not over the axial variables already integrated in the line maps. The high angular and horizontal-normal volume is bounded by

    C ρ^4 η^4 ≤ C exp(4T) log(2+J)^2 J^(-4+4χ).

The base direction has finite probability-sphere measure. Multiplying the actual J³ J^(-3/2) prefactors therefore gives local high factor

    C J^(-5/2+4χ+4τ) polylog(J).

All angular/transverse parameter choices obey the uniform line and C fusion bounds just proved. Minkowski over these variables across the actual fixed 24-flag network is legitimate; the relative error estimates of section 2 were already superpolynomial after bounding every finite label/count involved. Restoring the original half-face matched dimensions contributes O(J^12), so the high normalization factor on the selected compact-normal graph is at most J^(-48+96(χ+τ)) times a fixed polynomial logarithm.

## 4. Comparable exterior shell: genuine original compact sector suppression

We have retained exactly the same scalar low/radial majorants as the old comparable **limiting** proof, now as true estimates of the original compact-normal finite-J integral:
- the two genuine low line weighted L² reciprocal dimension factors and pole-distance gain, both controlled on their actual charge registers;
- the shared C charge/rank contraction no extra multiplicity, with summable finite shifts;
- the actual original D/E compact pair stacks, their four radial/exterior incidence gains and coincident normal HS leg;
- the true source/target half-face dimensional weights, physical Gauss bands and radial label measures.

The limiting proof in fused-charge-comparable-pressure uses these bounds on the entire charge/shape Hilbert blocks and gives O(R^(-2+ε)) for the comparable exterior dyadic shell, with the full physical radial sum. It uses the genuine paired input/target pole sets (their common charge eliminates to the four-variable quartet), the two primary incidence forests and the actual foreign quartet leaf edges, and for very large radial maximum relative to R the true connected radial band count. In the present original bound all those scalar estimates are unchanged: the ℓ shift loss in the line pole factor has already been paid, and the original Gauss bands depend only on the actual side spin labels. We may therefore apply the same proved scalar Schur/forest summation as an UPPER on the present finite set of radial labels ≤J^a. It is not an exchange with an infinite limiting operator; it is the same inequality on an actual finite subset with positive majorants. The original fixed C-root wiring suffices for this COMPARABLE shell; no mixed-root change of the compact normal cutoff is used.

Consequently the actual compact-high-normal original finite-J shell norm is bounded by

    C_ε J^(-48+96(χ+τ)) polylog(J) R^(-2+ε),

uniformly over all natural matched offsets, complete physical tag spaces, and all radial labels ≤J^a, when both ordinary source/target slices are comparable to R (in a fixed comparison ratio; arbitrary within each shell). For a fixed desired λ>0 choose χ small relative to λ, τ sufficiently small relative to χ and the subhalf gap 1/2−a, so 96(χ+τ)<λ/2. Choose ε≤1/2. Then Σ over R in [J^λ,CJ^a] is o(J^-48), including the earlier superpolynomial finite-angle/rank-mask removal errors. This is an actual partial estimate on the original jointly growing ordinary/radial complementary sector, not a guessed semiclassical exponent and not a statement that only one diagonal observable is suppressed.

## Remaining exact finite-J obstacle

The compact HIGH-normal cutoff T=τ log J is essential in the two angular localizations and the finite shift power bound. Its escapes are not controlled at this general a by the earlier normalized L^424 exp(−cT) tail: taking τ sufficiently small to retain the thick-line and subhalf-rank estimates may be incompatible with beating that growing prefactor. Our finite-J bound also uses a fixed C root and the comparable quartet summation. Unequal exterior hierarchies need the full rerooted mixed-scale argument with compatible original normal tail control; changing a compact cutoff under a different root without an actual conjugation/domain check would be invalid. For B≥sqrt(J) the finite magnetic shift series need not have uniform total norm in this estimate, so genuinely macroscopic radii/exteriors and angle configurations remain open.

This is therefore NOT a full original pressure upper. It rigorously identifies another finite-J portion that cannot contribute to the leading matched scale: comparable growing exterior boxes above the known polynomial window, subhalf growing radial budget, and compact (slow-log growing) high-normal configurations. Together with the prior small-radial all-normal original complement and actual limiting all-charge compactness, it narrows the possible escaping contribution. To close the full pressure one still needs actual normalized upper bounds on high-normal escape, mixed exterior large-radial hierarchies and higher/macro rank tubes. No uniform convergence of the entire original transfer has been proved here.

**Verification boundary.** This is an analytic extension of the exact established finite rank-symbol coefficient, genuine axial Beta densities and positive weighted projection bounds, original angular mask estimate in finite-j-rank-angle-thick-line, and the true finite incidence/control of FusedChargeComparablePressure. All operations in this note are original finite-J bounds or algebraic integration/summation inequalities applied to them; no full Lean kernel formalization of the noncompact oscillatory analysis and no filler module is claimed.
