[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Fixed-puncture genuine matched macro metric modulus crossing intrinsic curvature sign

The complete regular-cap result used a single equilateral intrinsic metric at the genuine curved equal-area h. We now connect a COMPACT ONE-PARAMETER family of fully matched nondegenerate intrinsic metrics, at this SAME actual conserved h, to the original complete EPRL transfer. Their physical uniform unmatched slice area l is a genuine gauge-invariant modulus, and some actual interior curvature signs cross zero as l/a varies, with the real h unchanged. At least linearly many distinct macro area lists at fixed a are included in the rigorous underlying route, with a uniform actual raw cross floor a^-124 for each. The original true normalized whole outgoing probability into either of two different-curvature macro bands is at least a^-187-o(1). The canonical event-visible pressures of both bands are strictly positive. This is a constructive broad metric/curvature channel through the original unrestricted transfer, not a result about a chosen truncated color model, a blanket theorem of global principal overlap, or a classical extrinsic time evolution.

## 1. A genuine common-length assignment on the original physical cap

Use the actual cap triangulation (tip T, rank-one x, rank-two y, rank-three z), all 24 true maximal flags in the link sphere. Keep the same genuine equal-puncture color sector h_t=a of GrowingFullCapVolume. A cap's intrinsic metric is not fixed by these area labels alone. In particular the new intrinsic metric below does not claim to equal the complete exterior link LENGTH data of the previously exhibited curved Lorentzian Regge branch. It is a true additional family of cap length geometry at the very same conserved h for the original operator, which uses those puncture spin labels.

Set one common length L>0 and a parameter s in the compact interval [1,9/5]. Give every actual link edge length L and every actual tip-to-extreme edge (rank one or three) length L. Give every actual tip-to-rank-two edge length sqrt(s)L. Every cap tetra then has two opposite edges x-z of length L and T-y of length sqrt(s)L; its four other lengths equal L. There is a strict Euclidean spatial tetra realization at every such s:

    x=(-L/2,0,0), z=(L/2,0,0),
    T=(0,-sqrt(s)L/2,Z), y=(0,sqrt(s)L/2,Z),
    Z=L sqrt(3-s)/2.

Indeed the four cross edge squared lengths are L²/4+sL²/4+Z²=L², and Z>0 throughout. All common physical triangle faces match EXACTLY, since their edges have a SINGLE global assignment on the original cap vertices, including faces between different rank roles. The true exterior puncture triangle (x,y,z) and the true matched slice triangle (T,x,z) are equilateral L, of area A_h=sqrt(3)L²/4. The other two actual triangular slice faces, (T,x,y) and (T,y,z), each have sides L,L,sqrt(s)L, of area A_l=L² sqrt[s(4-s)]/4. Consequently

    lambda=A_l/A_h=sqrt[s(4-s)/3],
    lambda in [1,sqrt(33)/5],  s=2-sqrt(4-3lambda²).

The ratio is strictly increasing on this compact s interval: the squared numerator difference is (s2-s1)(4-s2-s1)>0. Fixing actual labels h_t=a and matching a, take any ordinary integer l with 1<=l/a<=sqrt(33)/5 and use s from this inverse formula and L from the area scale (or the common physical normalization of spin-area units). The spin-area Casimir correction sqrt(j(j+1)) relative to j tends uniformly to one on all these comparable macro labels; for the quantum shape construction below we use exact spin-coherent closure at the classical flux scales j. The spatial geometry of the complete cap is well defined and nondegenerate for every such color list. It has exactly the desired conserved areas a and a single varying real metric length ratio s, not independently mismatched local tetra shapes.

## 2. Exact face Gram, absolute volume and physical curvature crossing

Label the four actual outward area flux vectors F0,F1 (high h/matched) and F2,F3 (unmatched). Divide them by the common high area A_h. Up to common rigid rotation the coordinates above give exactly

    F0=(0,sqrt(3-s)/sqrt3,-sqrt(s)/sqrt3),
    F1=(0,-sqrt(3-s)/sqrt3,-sqrt(s)/sqrt3),
    F2=(-sqrt[s(3-s)]/sqrt3,0,sqrt(s)/sqrt3),
    F3=( sqrt[s(3-s)]/sqrt3,0,sqrt(s)/sqrt3).

Their closure is literal sum zero, high squared magnitudes one, low squared magnitudes lambda²=s(4-s)/3. The actual three types of distinct pair products are

    F0·F1=(2s-3)/3,
    F2·F3=s(s-2)/3,
    F_i·F_j=-s/3  for one high and one low.

The squared true scalar triple using one high and two low fluxes is q_s²=4s²(3-s)²/27, with |q_s|>=4/(3sqrt3)>0 uniformly on [1,9/5]. This is a strict three-dimensional macro tetra geometry of comparable areas throughout, not merely four formal nonzero spins. The cleared Gram closure identities, lower s(3-s)>=2 on [1,2], and monotonic area modulus are checked natively.

The physical interior dihedral angle at the tip-to-middle edge T-y, between its two low faces, and at every tip-to-extreme edge T-x or T-z, between a high and a low face, have respectively

    cos theta_mid(s)=(2-s)/(4-s),
    cos theta_ext(s)=sqrt[s/(3(4-s))].

These follow from the actual pair products of normalized opposite outward normals with the minus sign for the interior dihedral. The original true interioredge valences from RegularCapCurvaturePressure are four for middle vertices, six for extreme vertices. The corresponding actual intrinsic spatial Regge deficits therefore are

    Delta4(s)=2pi-4 arccos[(2-s)/(4-s)],
    Delta6(s)=2pi-6 arccos[sqrt(s/(3(4-s)))].

On [1,9/5] the middle cosine is positive and strictly less than one, hence Delta4(s)>0. For extreme vertices the threshold theta_ext=pi/3 is exactly its cosine squared =1/4, or 4s=3(4-s), equivalently s=12/7. The cosine is positive and increases strictly (its squared ratio has positive derivative, or cross-multiply two ordered s values with positive denominators). Thus Delta6(s)<0 below 12/7, zero at 12/7 and >0 above. The two fixed compact bands

    I_-=[1,6/5],     I_+=[7/4,9/5]

have respectively all extreme deficits strictly negative and strictly positive, separated uniformly from zero by a fixed margin on each band. The middle deficits remain positive in both. The corresponding intervals of lambda have fixed strictly positive lengths by its genuine strict monotonicity. This is an actual macro matched cap geometry with all fourteen original internal edge deficits positive in I_+, while the geometry in I_- has eight negative and six positive interior deficits. No exterior puncture area has changed between these two families. These are intrinsic spatial deficits, not the distinct four-dimensional Lorentzian normal-plane curvature of the outer Regge branch.

The actual square root s of the low-face area ratio is an ordinary physical color modulus in this cap family; its dihedral response is determined by the actual geometry, not fitted by hand. The exact cleared sign crossing is in MacroMetricModulus.lean.

## 3. True macro quantum shape events uniformly along the actual area band

For each actual integer l in the area range at fixed a, use its s just defined. At every tetra take the ordinary spin-coherent product with high spin a, low spin l, with normals in the directions F_i; the exact weighted closure a F0+a F1+a F2+a F3=0 means in individual normalized spin rays j_i n_i=a F_i. The coherent vector is an actual tensor of four true compact face carriers. The group projected normalized gauge invariant LS ray at fixed s has the same genuine centered moment estimates of RegularCapCurvaturePressure uniformly in this compact shape family. To check uniformity: all four labels are between fixed positive multiples of a, the normalized operator J_i/a is the sum of the 2j_i actual fundamental Pauli factors divided by 2a, whose mean is F_i. The tensor expansion for products of r centered fluctuations is unchanged; in its squared norm every nonzero term has no singleton site, at most r distinct sites, and there are O_r(a^r) such assignments with constants uniform in this compact label ratio and normal window. Noncommuting Pauli factors at one site remain exact. The actual SU2 projection norm squared has a positive a^-3/2 Gaussian saddle, uniformly because the normals remain strictly noncollinear, the actual closure cancels the linear phase, and all ratios stay in the indicated compact nondegenerate region. The Gaussian lower and the compact noncentral tail have fixed uniform constants by compactness.

Define the true actual local aggregate error observable on the invariant tag space of (a,a,l,l),

    L_s= sum_(i<j)(J_i·J_j/a² - F_i·F_j Id)^2
          +(Q_signed²/a^6 - q_s² Id)^2.

Every coefficient on the right is an actual function of this exact color ratio and the real intrinsic geometric formulas, not a fitted target matrix. Compact recoupling makes L_s and the squared-volume observable real symmetric. The invariant LS high moments and the true single-error signed triple high moments are uniform. To be explicit each centered error is an ordered polynomial with at least one centered generator, so any Mth power of L_s has at least 2M centered factors upon full expansion. The normalized projected norm bound is C_M a^(-M+3/4). Let E_s=1_(L_s<=a^-1/2) be the actual spectral event and choose the normalized larger real/imaginary part of the ordinary LS tag, then apply E_s once and normalize. The resulting actual real unit tag v_(a,l) is exactly in E_s and within O_N(a^-N) for every fixed inverse-power order of that real incoming tag. The genuine |Q_signed|<c0 a³ spectral complement is O_N(a^-N) in norm as well, for fixed c0=3/8, since all classical |q_s| are bounded uniformly away from c0, and the same high moment estimate applies to the true signed triple before taking its real-even |Q| test. These conclusions hold uniformly for every integer l in this actual ratio range. This is a one-time physical preparation and an exact final geometry-event ray, not an intermediate filter.

The genuine full noncompact Lorentz Gram lower for these actual tags follows by the same magnetic high-volume argument of GrowingFullCapVolume, now with all four j_i uniformly comparable to a. Define polar projection P_D by ALL deficits j_i-|m_i|<=D. One true application of the scalar triple shifts the magnetic deficits by at most one and contains two transverse generators on distinct legs and one longitudinal generator, so ||Q_signed P_D||<=C a²(D+1), uniformly across this compact range of label ratios. For arbitrary fixed M its power bound implies, for the actual high |Q| subspace, P_D-weight <=C_M ((D+M+1)/a)^(2M). The actual v_(a,l) has additionally only super-polynomial low-volume complement, so add an arbitrarily small inverse-power error to this bound. The exact magnetic polar envelope and discrete Laplace estimate then give an ABSOLUTE full radial tail bound of the form phi(r)^(7/2)[C_M(1+a min(r²,1))^-2M+O_N(a^-N)]; its integral outside R/sqrt a is arbitrarily small relative to a^-3/2 as R grows. On the compact rescaled core the genuine beta boost formula is uniform over j_i/a in this compact ratio range, with cancellation of the true four magnetic phases by sum m_i=0. Its real product has a strictly positive uniform lower on a fixed scaled compact core, irrespective of the shape coefficients. These facts apply to the actual completely restored original integral:

    <v_(a,l),G(a,a,l,l) v_(a,l)> >= c a^-3/2.

No nonresonance assumption at these equal-pair labels is used. The completely integrated theta shape comparison then gives the true uniform ||H(a,l,0)^T v_(a,l)||>=c a^-13/2, because the three genuine lateral dimensions are all comparable to a. This is a lower on the actual physical local operator, not a substitute for the full transfer's pressure.

## 4. Exact full propagation of an order-a band of distinct macro metrics

For every l in the range just described, take its v_(a,l) as the same physical outgoing tag on all true 24 tets. Apply the exact two-middle radial/shape Gram-square identity of GrowingFullCapVolume. There is no restriction l<=a needed in that finite identity: the genuine invariant tag dimension is 2 min(a,l)+1, identical at every cell, every actual unmatched-side trivalent is (l,l,k), and the two complete inner radial sets are still k,k'=0,...,2l exactly, with the same actual matched shape contraction layout and real cut data. Its proof uses positivity of the complete theta at k=0 and the actual finite Gram square of the entire shape vectors, valid at any such dimensions. In particular the family with l>a poses no new radial/shape cancellation. At the actual chosen shared data, the real outgoing half product tag yields the same exact full inner sum ||U||²/||w_0||²>=||w_0||^12, with w_k=H(a,l,k)^T v_(a,l) and U=sum d_k <w_0,w_k>³ w_k. ALL true local noncompact integrations, all inner radial k,k' and all internal shape identities are included. The true mirrored full original cross has the proven normalization d_a^12 d_l^20, comparable to a^32, and hence

    g_l=<X_(a,l),T_h X_b> >= c a^-124

uniformly over every actual integer l in the macro range. Here X_(a,l) is the actual normalized mirrored real product cap tag, and X_b is the EXACT SAME original bivalent source at this h=a. The orientation phase is identical across these actual seam labels since all labels integer and the two matched seam spins unchanged. Thus the full normalized original ordinary cross is positive >=c_epsilon a^-94-epsilon/polylog, with its true rho upper from the unrestricted angular-spoke pressure bound.

For each of the two fixed s bands I_±, let Lambda_±(a) be the corresponding actual integer l set and N_± its size. Strict positive lengths of the associated lambda intervals imply N_±>=c_± a for all large a (ordinary integral rounding only changes count by at most two). The actual color lists at distinct l are orthogonal in the ordinary full physical cap space. Define P_±^(full) as the direct sum over these true colors of the all-24 actual E_s tag events; it retains all other allowed tags in each event. Each X_(a,l) lies exactly in its respective event. Orthogonality and the true pointwise lower now give

    ||P_±^(full) (T_h/rho) X_b||²
       >= sum_(l in Lambda_±) |<X_(a,l),(T_h/rho)X_b>|²
       >= c_epsilon a^-187-2epsilon/polylog.

This is a positive complete ordinary output in TWO distinct macroscopic metric/curvature families, each containing order-a true different color lists, all on the SAME h. The true entire model retains the other output colors and geometric histories. It is not a sequence of independent filtered EPRL transitions or a claim the normalized output has order-one weight there.

In particular each band also has an actual normalized broad phase-aligned physical source/target vector X_I=N_I^-1/2 sum_(l in I) X_(a,l), a positive blockwise mirrored HS operator in the true original seam direct sum. Since all pointwise crosses have the true common sign, its genuine complete normalized cross is >=c_epsilon a^-93.5-epsilon/polylog, without invented fitted phase control. This is an actual coherent color-band overlap, though it does not identify a classical extrinsic angle or a real conjugate translation generator for that band.

## 5. Genuine quantum curvature-modulus response and visible pressures

In the original variable-color Hilbert space the uniform l itself is an ordinary physical macro slice spin (read any one true unmatched face on this family); its function s(l/a) is a genuine color-block diagonal observable there. The conditional intrinsic geometry test P_I depends on the true corresponding s, so in each retained block every state has bounded actual squared errors in all pair Grams and squared macro volumes. Since the actual Casimir-corrected outward dot divides by sqrt[j_i(j_i+1) j_j(j_j+1)], its difference from the corresponding classical normalized F_i·F_j/(|F_i| |F_j|) is small in norm on that exact event by the true mean-square Gram bounds and the uniformly comparable spins. The correction and all normalizations are uniformly bounded in this compact parameter interval. The true arccos dihedral operator is obtained from this one physical dot observable via functional calculus. The scalar arccos difference quotient relative to the corresponding classical point is uniformly bounded over the entire spectral interval since the classical dots lie in a compact subinterval of (-1,1). Thus on ANY vector supported on the exact P_I regularity event, each dihedral error norm is <=C a^-1/4. Summing the actual 4 or 6 separate terms for each individual edge yields the genuine physical deficit readout

    ||(D_x-Delta_(valence x)(s(l/a))) Psi||
                       <= C a^-1/4 ||Psi||.

The color-modulus observable commutes with true tag operators within each actual color sector, so this bound extends across the band by the Hilbert orthogonal direct sum, without treating different edge curvatures as commuting on a shared tetra. It establishes the variable intrinsic geometry-curvature relation measured on one physical actual area-modulus family. In particular the extreme sign matches the negative sign on I_- and the positive sign on I_+, each with wrong-sign probability <=C a^-1/2 because the classical sign margins are uniform on each compact band. A single final ordinary shape-band test followed by an extreme-edge sign projection yields actual unconditioned lower (1-C a^-1/2)c_epsilon a^-187-2epsilon/polylog in the correct curvature sign on either band. In the I_+ band all fourteen separate actual interior defects concentrate at strictly positive values, while I_- has the above mixed signs. No simultaneous sharp measurement of noncommuting angles or all possible edge operators is assumed.

For the corresponding genuine HALF events P_± retain all twelve local E_s tests in the actual band of uniform half colors. The real broad X_I is positive and supported in the corresponding half event, with genuine raw cross from X_b >=c sqrt(N_I) a^-124. Thus the canonical actual volume/metric-event-visible pressure argument gives

    r_(P_±) >= c a^-123.5

as a lower on the visible spectral endpoint of the original complete operator, hence a true positive leading PSD operator in a reducing physical sector whose full restricted pressure is exactly r_(P_±), with nonzero stationary probability for that appropriate metric band. This bound is distinct from the original whole-pressure lower a^-48 and is much smaller. It does not show the two sectors must be the same, nor that either equals the global rho. One can apply the previous genuine regular-cap signed-curvature sandwich correlation to a sign observable on a fully internal half extreme edge (e.g. x=1) in each respective band: the effect P_I 1_(correct sign D_1) P_I >=(1-C a^-1/2)P_I, so its true even/adjacent full evolution correlations at that canonical sector pressure are strictly positive with the same delta_I² factor and no intermediate state projection. The two sectors' curvatures differ at one and the same conserved h. We have not shown a direct unconditional macro-to-macro transition between opposite bands without choosing state preparation, a sharp whole-pressure occupied band, or a classical proper-time identification.

## Verification

MacroMetricModulus.lean proves the cleared exact geometric Gram rows, uniform triple floor, strict real metric/area modulus, actual curvature-sign crossing and the strict opposite band margins. It relies on the independently verified actual cap graph and equal-area curved fixture and uses the original genuine established finite/infinite operator identities rather than an altered model. The explicitly stated uniform compact LS and original complete Lorentz Gram estimates follow from the prior proofs with comparable actual labels and a compact nondegenerate metric window; the finite Lean target does not claim to formalize the full noncompact analysis.