[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine complete all-macro quantum-volume cap on a curved equal-h Lorentzian family

This strengthens the prior all-cap spin-one quantum volume route in two separate directions on the original 24-cell, standard Lorentzian EPRL amplitude, all shared and nonshared histories retained. First we identify an EXACT finite-shape Gram-square for two real middle radial clusters when the actual conserved punctures are all equal. There is a genuine curved Lorentzian Regge family with this particular conserved h, not just a flat or abstract color assignment. Taking ALL 36 exterior outgoing slice faces at the same macro spin a then produces at ALL 24 true cap tetrahedra an exact spectral |Q_signed|>=3 a³/8 event. The actual original full cross from the bivalent cap is at least c a^-124. This is genuine nonzero MACRO quantum volume scale a^(3/2) at every tetra, rather than the earlier sqrt(a) fixed-leg scale. Second, on any previous nonuniform but comparable matched h family, an actual fixed-l matrix asymptotic restores this same Gram-square in the limit a_e→∞. This permits l(J)→∞ on a slow diagonal with all 36 slice labels diverging, all 24 triples >=c J l(J)² and raw cross >=J^(-48-o(1)). Neither result asserts a cap regular coherent metric, uniform order-one whole-principal weight, or the equality of the canonical volume-visible pressure to the entire true pressure.

## 1. Exact full-cap two-cluster shape and radial sum on the original graph

Use the actual pointwise-mirror link sphere and shared six-cycle from pointwise-mirror-full-transfer.md. All input unmatched slice spins are zero, and each matched edge carries its physical paired h spin a_e. In the target put the SAME ordinary integer l>=1 on all 24 unmatched slice edges, and retain a_e on all twelve matched edges. Let a_e>=l. The actual target tag space at every tetra is the equal-pair four-valent invariant space (a_e,a_e,l,l), identified in its physically normalized real recoupling coordinates s=0,...,2l. Choose a real unit tag v_e in those coordinates (specified below); it may be the same at all a_e or depend on a_e.

Use exactly the shared radial values of the prior FullCapQuantumVolume route with 1 replaced by l: r_3=r_12=0, r_4=r_7=r_8=r_11=l. The actual unmatched sides (1,3) and (12,13) force r_1=r_13=l. The only remaining genuine nonshared radials, r_5=k and r_9=k', each range over ALL integers 0,...,2l, exactly by the real trivalent fusion (l,l,k). Each other unmatched side has a unique compact trivalent tag. At a real local flag cell with middle radial k_y the actual A,B,C,D,E labels are

    AB=AC=BC=a_e, AD=AE=0,
    BD=BE=CD=CE=l, DE=k_y.

Here A is the bivalent input, B the outgoing cap, C its real matched side, and D,E the unmatched sides. Define H(a,l,k_y) as the REAL fully integrated local matrix with rows the B invariant and columns the C invariant. The D/E compact tags are the actual unique normalized trivalents (l,l,k_y,0). The actual rank-role ordering fixes C slots (two slice labels, extreme radial on rank-one side and on rank-three side); the two neighboring cells of a matched side therefore contract its ordinary normalized invariant identity in THESE same coordinates. This is the actual pairing established by the pointwise-mirror orientation audit and complete-cap-forced-kraus-radials.md. It is not a hand-selected internal tag. Integer magnetic reorientation factors are +1; any common real local phase convention can be transported at every cell, independently of k_y. In particular H(a,l,0) is, in the actual paired theta convention, the strict positive whole theta shape operator for (a,l,l;a), since DE is vacuum and the actual D/E tags reduce to the corresponding normalized bivalent cups. Write H_0 for this matrix, H_k for general k.

The five interior matched edges and two cut matched edges have the exact following actual incidences (the listed numbers are the real flag middles in the R half):

    (1,7): (3,5); (1,11): (3,9); (1,13): (5,9);
    (4,13): (5,12); (8,13): (9,12);
    (4,7): (5) cut; (8,11): (9) cut.

These identities preserve ALL twelve physical flags, exactly two with middle3, two with middle12, four with middle5 and four with middle9. There are no other free side shape indices after the actual compact identity on the unmatched sides. The independent exact replay verifies the geometric incidence and every radial admissibility in the finite k,k' range, and the new Lean target verifies this matched layout.

Now first take a_e=a the SAME integer in all actual cells. Let v be the same real unit outgoing tag at every tetra, and put

    w_k=H_k^T v,     c_k=<w_0,w_k>,      alpha=w_0/||w_0||.

H_0 is strictly positive on the actual invariant space by the all-four-finite-label Lorentz Gram and whole theta comparison proved in full-radial-zero-principal-support.md and whole-theta-shape-gram-floor.md. Therefore w_0!=0. Select the shared matched cut tags alpha at (4,7) and (8,11); this is a legitimate orthonormal cut Kraus direction, by the usual basis independence of the full positive sum over actual shared labels/tags. On (1,7) and (4,13) the complete internal tag sewing is precisely c_k; on (1,11),(8,13) it is c_(k'); on (1,13) the COMPLETE tag identity produces <w_k,w_(k')>. The two cut factors are c_k/||w_0|| and c_(k')/||w_0||. There is no projection on any middle radial or on any internal matched side in this expression. Thus the scalar of the ACTUAL half amplitude paired against the outgoing product tag is exactly, up to its known positive real physical weights and a common sign,

    sum_(k,k'=0)^(2l) d_k d_(k') c_k³ c_(k')³
              <w_k,w_(k')> / ||w_0||²
      = ||U||² / ||w_0||²,
    U=sum_(k=0)^(2l) d_k c_k³ w_k.                           (1)

The equality is a literal finite Gram-square identity, not positivity of each local noncompact matrix, and includes EVERY actual choice of the two nonshared radial variables coherently. The essential anchoring identity is

    <w_0,U> = sum_k d_k c_k^4 >= ||w_0||^8,

since d_0=1 and c_0=||w_0||². Thus (1) is at least ||w_0||^12. This argument works for EVERY finite a>=l>=1 with NO large-spin approximation. It does not use the special one-dimensional low-pair-parity eigenspace of the spin-one route. In particular it permits l=a, with order-a dimensional side shapes and order-a many interior radial values.

Restore the actual physical face normalization. The half exterior slice weight is d_a^6 d_l^6: five internal matched edges and two cut matched edges (each contributes sqrt(d_a)), ten internal unmatched edges and four cut unmatched edges (each contributes d_l^(1/4)). The two internal extreme radial l weights and four shared extreme radial sqrt(d_l) weights give d_l^4 per half. The two internal middle d_k weights are already in (1), and the boundary middle spin zeros contribute one. Hence the chosen ACTUAL shared Kraus half cross has magnitude >=d_a^6 d_l^10 ||H_0^T v||^12. The other half is its conjugate in the physical mirror, and the whole true CP map sums all remaining shared directions as well. The real ordinary T_h cross from the normalized mirrored bivalent cap X_b to this normalized mirrored target X_v satisfies

    <X_v,T_h X_b> >= d_a^12 d_l^20 ||H_0^T v||^24 >0.     (2)

In this route all seam phases F are equal: the two matched seam colors remain the same integer a. So the displayed sign is the same for original and rephased transfer. This is not the radial-zero norm treated as a Kraus contribution; rather the entire coherent inner sum at an actual selected shared datum was evaluated by (1). All other true shared sectors remain part of the complete ordinary full operator.

## 2. Genuine curved Lorentzian h with every actual equator area equal

We supply an exact real reference metric g on the genuine original 24-simplex Kuhn 4-cube. It is NOT necessary for the point mirror to be a classical isometry: only the genuine conserved h must be reflected and matched. Choose precisely

    d=(1.03138, 1.05138, 1.07138, 1.09138),
    g_ii=d_i,   g_ij=-sqrt(d_i d_j-1)  (i!=j),

where the four d_i are exact rationals, not rounded metric data. Every d_i d_j>1, and every coordinate two-plane principal determinant is EXACTLY one by definition. The exact independent interval replay encloses each radical using rational 2^-80 endpoints obtained from integer isqrt, and then computes all determinant intervals by rational endpoint arithmetic. It certifies det g < -1/10000. For all four coordinate tangent hyperplanes x_i=0, and all six hyperplanes x_i=x_j, it certifies every leading principal minor of the restricted 3x3 Gram is strictly positive; for the latter six even the smallest full restricted determinant is >1/4000. These are also independently checked on the actual 120 four-simplex tetra occurrences, not just presumed by symmetry. In particular the signature is (-+++), by positive three-plane restriction and negative full determinant.

The actual Kuhn simplices have vertices 0,e_pi1,e_pi1+e_pi2,...,ones, for all permutations. Every facet tangent is one of exactly these coordinate/equality hyperplanes. Every genuine equator triangle is a flag (relative ranks 1,2,3), with two successive differences equal to DISTINCT coordinate basis vectors. Hence its squared doubled area is the exact corresponding 2x2 determinant, one. Thus all 24 genuine equator areas equal 1/2, agreeing under the actual mirror and along every actual matched edge. Integer spins h_t=a for all t, scaling a→∞, quantize this genuine common area. The metric is not asserted mirror-symmetric.

There is moreover an actual nearby CURVED on-shell branch of the original Lorentzian Regge problem preserving all these equal equator areas. The original sole interior length is q=length²(0,15); freeze all true link lengths, and vary the genuine EXTERIOR squared-length spoke (0,13) by b. At the flat reference evaluate the same normal-plane oriented rapidity differential of curved-hyperdiagonal-exact.py and its genuine scalar Regge force, now on the actual algebraic g. Remove from all hinge derivative coefficients their common positive factor 1/sqrt(-det g), since it cancels from the scalar response q'. In detail, for each actual hinge face (0,t,15) form the Schur complement 2x2 normal-plane Gram (A,C;C,B) of its actual hinge-plane Gram in each actual adjacent cell. For a squared-length derivative, the invariant normalized rapidity coefficient with the above common factor omitted is

    dC-C*(dA/A+dB/B)/2.

The same original normal-plane sign convention and stable oriented Lorentzian branch as the earlier exact proofs is used. Derivatives of the projected normal Gram are computed by its actual Schur differentiation. All A,B and the positive hinge determinant remain strictly positive, while C²-AB>0, in the exact replay. For the fourteen actual hinges let D_q, D_b be the sums of these cell coefficients and w_t=(length²(0,t)+length²(t,15)-q)/8. The true scalar Regge Hessian/source with the common factor omitted are H=w·D_q, B0=w·D_b. The exact rational interval replay certifies

    -1.06 < H < -1.05,
    .272 < B0 < .273,
    .256 < q'(0)=-B0/H < .259,
    -1.001 < (D_q q'(0)+D_b)_(t=13) < -.999.

All w_t>0 in this actual fixture. Thus H is nonzero and the analytic scalar Regge implicit-function theorem supplies a real local on-shell q(b). The indicated actual deficit derivative at hinge (0,13,15) is nonzero (restoring the fixed positive factors preserves that). For sufficiently small nonzero b the solution is genuinely curved; real Lorentzian simplex signatures and all spacelike tetra conditions persist by openness. The true link lengths were frozen, so ALL 24 actual equator areas remain exactly equal throughout this curved branch. No fictitious equal-h requirement was imposed on a nonuniform earlier metric. This is a new physical equal-area subfamily in the SAME original triangulation and EPRL model. The full fixed-h transfer uses exactly these genuine conserved puncture colors. The separate classical-nearby Regge construction does not identify this new quantum cap with a chosen classical solution's complete lateral metric or extrinsic phases.

## 3. True high-volume spectrum at every tetra and a uniform Gram lower despite resonance

Take l=a in (1)-(2), all outgoing 36 spins exactly a. Each physical tetra tag is the true invariant space of four equal spin-a legs, not a formal operator on an auxiliary oscillator. With the actual signed triple Q_signed=J_1·(J_3×J_4), the usual recoupling cut s of equal pairs has neighboring bond magnitude (the orientation convention of the standard Heron recurrence for 4Q_signed)

    q_s² = [((2a+1)²-s²)s²]² / [16(4s²-1)].

This is the genuine four-spin Heron formula, also recovered for unequal equal-pairs by replacing one of the two numerator factors with ((2l+1)²-s²)s², as in the original kinematics Heron recurrence. It agrees with the exact singlet-to-s=1 fixed-small volume norm. In particular at s=a,

    q_a² >= 9 a^6/64,

because ((2a+1)²-a²)>=3a² and 4a²-1<=4a². A matrix operator norm is at least any single bond magnitude. Consequently the genuine |Q_signed| has an eigenvalue >=3a³/8. In the normalized real tag convention Q_signed is imaginary antisymmetric Hermitian, so its square is real symmetric. Choose a REAL unit |Q_signed| eigenvector v of maximum magnitude (a real eigenvector of Q_signed²). Thus v lies EXACTLY in the genuine high-volume spectral event; each physical volume proxy is >=sqrt(3/8)a^(3/2). The mirrored dual shares the same magnitude. This is not a claim v is a coherent regular tetra ray; it is a genuine large-volume quantum shape at four comparable macro areas.

For the quantitative lower in (2), the previous all-label strictness alone provides no polynomial in a, and the ordinary all-tags nonresonance argument is inapplicable to four equal spins. We instead prove a true COMPLETELY integrated G lower on the genuine high-|Q| spectral subspace, using that its actual magnetic distribution cannot concentrate at the all-polar resonance.

Let P_D be the ordinary magnetic projection in the actual four-leg compact tensor product onto indices with ALL four polar deficits a-|m_i|<=D. (P_D need not preserve the invariant space.) Since Q_signed is an actual sum of six products with one longitudinal J_z and two transverse J_x/J_y on distinct legs, and each transverse operator has on this polar set operator norm <=C sqrt(a(D+1)) by its exact J_± coefficients, one gets

    ||Q_signed P_D|| <= C a²(D+1).

For example the squared nonzero raising/lowering factors are (a∓m)(a±m+1); at a pole or within D of it each relevant factor has modulus <=C sqrt(a(D+1)). The two transverse factors act on different tensor legs, so their restricted tensor product norms multiply. This bound remains usable with D>=a by the ordinary full generator norm. Each term in Q changes the magnetic number on each affected leg by at most one, so Q P_D has range in P_(D+1). Fix any integer M>=1. Iterating and using self-adjointness gives

    ||P_D Q_signed^M||=||Q_signed^M P_D||
           <= (C a²)^M product_(i=1)^M (D+i).

For unit v in the actual |Q_signed|>=c0 a³ spectral space, the genuine inverse power on THAT spectral subspace has norm <=(c0 a³)^-M (no inverse on its kernel is used). Consequently

    ||P_D v||² <= C_(M,c0) [(D+M+1)/a]^(2M).             (3)

The same bound holds for superpositions of the two orientation signs. This estimates the real magnetic distribution on all four legs, not just a one-leg expectation. In particular it is uniform for every unit v in the given true high-volume subspace.

In the actual Cartan boost Gram G, the quadratic form is the magnetic probability-weighted sum of the four compressed normalized t_(a,m_i)(r). The invariant condition is sum m_i=0. Set Dmax=max_i(a-|m_i|) in this actual magnetic distribution. The previously proved polar envelope bounds one factor corresponding to Dmax by C exp[-c Dmax min(r²,1)] at fixed real gamma, while every leg has the uniform spherical bound C phi(r). Interpolating half the stronger factor with its spherical envelope gives the absolute coefficient expectation bound

    |F_v(r)| <= C phi(r)^(7/2) E exp[-c Dmax min(r²,1)].

By (3), the CDF of Dmax is <=min(1,C_M [(D+M+1)/a]^(2M)). For tau=min(r²,1)>0, actual discrete summation by parts writes

    E exp[-c tau Dmax]
      = (1-exp[-c tau]) sum_(D>=0) exp[-c tau D] Pr(Dmax<=D)
      <= C_M min(1,(a tau)^(-2M))
      <= C'_M (1+a tau)^(-2M).                          (4)

The estimate follows from the elementary exponential moment sum of (D+M+1)^(2M) at 0<tau<=1. This avoids assuming a uniform signed length gap at the resonance. Multiplication by the genuine sinh²r radial Haar density shows that for r>=1 the integrated bound is O(a^-2M), since phi^(7/2) is integrable there. On R/sqrt a <=r<=1 it is bounded by

    C_M a^-3/2 ∫_R^infty x²(1+x²)^(-2M) dx,

which tends to zero relative to a^-3/2 as R increases (take M>=2). Thus the ENTIRE original noncompact tail is uniformly small at the small-radius scale; this is not a lower from a truncated signed integral.

On every fixed compact scaled core r=x/sqrt a, the genuine magnetic beta small-boost limit previously proved in whole-theta-shape-gram-floor.md is uniformly

    exp[-i gamma m r] t_(a,m)(r)
      = exp[-(1+gamma²)x²(1-(m/a)²)/4]+o(1).

It is valid uniformly down to polar magnetic ratios by the actual beta variance bound. The four phases cancel on the genuine invariant condition sum m_i=0. Hence the real part of the product tends uniformly to a strictly positive function on bounded x and all four magnetic values. For 0<=x<=1 it has a fixed positive lower; on 1<=x<=R it is nonnegative for sufficiently large a for that fixed R. Combined with (4) and then choosing R large, this gives the full, uniform genuine high-volume Gram floor

    <v,G(a,a,a,a)v> >= c_gamma,c0 a^-3/2.                (5)

Only high-|Q_signed|>=c0 a³ was assumed here. We do NOT infer this for arbitrary equal-spin low-volume tags. In particular for our actual selected real v with c0=3/8, ||Gv||>=<v,Gv> and the original full theta Gram-square floor yields

    <v,H_0 v> >= c_gamma d_a^-7/2 ||Gv||²
               >= c'_gamma a^-13/2.
    ||H_0^T v|| >= c'_gamma a^-13/2.                     (6)

All real dual/slot transports in H_0 are those of the strictly positive whole paired theta operator. This positivity applies to the entire restored local theta integration, not a stationary phase guessed separately for resonant tags. The extra power d_a^-7/2 is exactly max_i d_a/(product_i d_a)^(3/2) for the three genuine macro lateral paths.

## 4. True fully unmeasured full-macro cap transition and its physical sector

Equations (2),(6) give, on the genuine uniform-h curved family, the all-macro-volume target X_v,

    <X_v,T_h X_b> >= c a^(32-24*13/2) = c a^-124.         (7)

Its true h pressure rho is bounded above by C_epsilon a^-30+epsilon polylog from the earlier actual unrestricted angular-spoke pressure theorem (all punctures comparable, no nonresonance requirement), and still bounded below by c a^-48 from the true bivalent diagonal. The true S=T_h/rho normalized original full transfer consequently gives

    <X_v,S X_b> >= c_epsilon a^-94-epsilon/polylog,
    ||P_macro S X_b||² >= c_epsilon a^-188-2epsilon/polylog,

where P_macro is the actual final event that ALL 24 tetra tags have signed triple magnitude >=3a³/8, retaining every other true color/tag index. This is an actual output spectral event at all tetra, and all 36 target slice labels are also macro. The norm is in the genuine physical full cap space, not a separately normalized conditioned spin history. These lower scales are conservative and decay strongly with a; they are not order-one global principal weight.

The previous exact VolumeVisiblePressure result applies to the half event P (all twelve actual half volume thresholds) using this actual pure half target, yielding canonical volume-visible pressure r_P>=c a^-124, a true positive leading eigenoperator in the original complete transfer, nonzero joint volume probability on all twelve tetra in its normal stationary state, and nonzero simultaneous full mirrored all-24 volume weight in its true Hilbert vector. Its support reduces EVERY genuine Kraus and has exact full restricted pressure r_P. As before, equality r_P=rho or a whole-principal uniform volume fraction remains unproved, and is not necessary for the strict genuine original transition. The same actual selected Kraus from (1), with ALL interior variables coherently restored, also gives the earlier AlternatingVolumeKraus true unmeasured odd-depth route to the whole all-macro quantum-volume cap, with the small stated depth-dependent rate lower and a physical prepared incoming wavepacket. This does not assert order-one continuum survival or a regular semiclassical intrinsic metric.

## 5. Stronger submacroscopic growth on any previous nonuniform matched family

We can additionally restore (1) asymptotically without demanding all conserved a_e equal. For clarity this is a DIFFERENT estimate on the existing nonuniform but comparable matched integer h family, and does NOT transfer the fully macro bound (7) to that family. Fix any integer l>=1 while all a_e~J→∞. Every local matrix H(a,l,k), k=0,...,2l, has the actual finite scaled limit d_a^(5/2) H(a,l,k)→C_(l,k), in fixed real coupled-tag coordinates. Moreover C_(l,0) is strictly positive definite. The proof generalizes the genuine fixed-small-spin Gram and true high-triangle rank-one limit, as follows.

The actual a,a high-pair space is End(V_a), decomposing under compact conjugation into one copy of each spin rank s=0,...,2a. The matching low-pair ranks in the invariant space are fixed s=0,...,2l. For every fixed s the normalized rank-s high tensor component of magnetic weight zero is a diagonal polynomial in J_z of degree s, orthogonal (normalized trace) to every lower degree. One construction starts with highest component J_+^s, applies adjoint lowering s times, and uses the exact compact generator relation to rewrite the zero-weight product as a polynomial in J_z of degree at most s. It is nonzero in rank s, and the lower ranks exhaust the smaller-degree diagonal polynomials by induction and trace orthogonality, so its degree is exactly s. Choose its highest polynomial coefficient phase positive. In the rescaled variable m/a, trace orthogonality is uniform counting measure on the compact grid {-1,-1+1/a,...,1}, normalized by 1/d_a. For each fixed s the moment matrix converges to the strictly positive continuum moment Gram on [-1,1] with measure dx/2. The normalized trace polynomials therefore converge coefficientwise to sqrt(2s+1) P_s(x), with P_s the ordinary Legendre polynomials, by the finite Gram-Schmidt recurrence, uniqueness and positive leading coefficient. Thus for each fixed polar offset the high rank-s zero-magnetic coupled singlet component, multiplied by sqrt(d_a), tends in magnitude to one after the true 1/sqrt(2s+1) singlet coefficient, at either pole with the appropriate fixed parity phase. There is no use of a growing rank asymptotic.

For arbitrary fixed-l invariant coefficient vector, the rescaled low conditional vectors at the two opposite high polar magnetic values consequently approach isometries onto the fixed (2l+1)-dimensional low space m3+m4=0, in the actual low rank basis. The actual high one-leg density Id/d_a guarantees that all other total-high-magnetic conditional squared weight tends to zero at each fixed polar offset. Summing the exact geometric polar high pair series for fixed boost radius, and using the true high-leg nuclear bound and spherical envelope just as in fixed-small-volume-return.md, proves actual operator-norm convergence of d_a G(a,a,l,l). Its quadratic limit is

    [4pi/(1+gamma²)] ∫_0^infty
       (<W_+ v,D_l(r) W_+ v> + <W_- v,D_l(r) W_- v>) dr,

where W_± are those true low isometries and D_l(r) is the true finite diagonal low matrix of |t_(l,m)(r)|². The integral is absolutely convergent by the same original uniform domination of the physical complete high-pair Gram; it is strictly positive definite by D_l(r)>=Id/4 on a fixed small interval depending on l. Therefore G>=c_l d_a^-1 Id for large a. The true whole theta comparison, with two fixed lateral dimensions, gives H(a,l,0)>=c_l d_a^-5/2 Id.

For the actual local H(a,l,k) matrices, the true high triangle of equal a uses one Id and two normalized high tensor ranks s,t<=2l in its cyclic trace, times d_a^-3/2. Each bounded normalized tensor rank component is a fixed linear combination of finitely many rotations of the zero-weight polynomial just established: the fixed rank's orbit spans its irreducible component, and the same coefficients may be used for every a by the exact compact conjugation law. Hence it is a degree<=2l polynomial in normalized generators along fixed axes, with coefficients converging as a→∞. In the true CP1 coherent kernel, inserting a product of k such normalized generators replaces at most k of its 2a symmetric tensor spinor factors. This follows by expanding J_axis/a=(1/(2a)) sum_r sigma_axis^(r) and grouping ordered distinct or repeated tensor slots. The repeated-slot terms have coefficients O(1/a) for fixed k; the exact remaining smooth factors are bounded matrix elements of Pauli products times powers of the normalized mixed spinor Gram with exponent 2a-j, j<=k. This expression does not divide by the possibly zero mixed Gram. On compact positive-boost charts the same true two-ray stabilizer integration by parts as in full-cap-quantum-volume.md gives C_(l,M) d_a (1+2a sin(angle/2))^-M for the inserted kernel: fixed insertions and their derivatives cost only fixed smooth factors and the Lie field brings the same sin(angle/2)^-M cost. The scaled nearby-ray limit inserts the corresponding finite limiting polynomial of the true local direction symbol in the previous horizontal Fourier integral. Consequently the compact cyclic triple-kernel trace multiplied by d_a has a finite limit. All spin ranks in this argument are fixed, not growing with a.

Restore the outside charts with the same true noncompact domination from the previous rank-one-insertion proof: the finite low magnetic sums are bounded by constants depending on fixed l times the genuine spherical weights; the bounded high insertions factor through actual R_i C_i R_i^dagger on each fixed high-normal cell with uniformly bounded C_i. The two HS and one op bounds and geometric mean give the same d_a times trace weighted graph domination, with high links phi^(2/3), six high/low links phi and low-low link phi. All proper cuts have weight>2, so the original sum of escaping cluster/cell bounds is integrable and independent of a. Restoring all high and low nuclei by dominated convergence establishes d_a^(5/2) H(a,l,k)→C_(l,k) for every fixed l,k, not just bounded boosts. The preceding uniform theta lower gives C_(l,0)>=c_l Id in the same actual real pairing. The spin-real phase convention is inherited from the actual integer high-triangle trace; all shared role phases independent of k can also be divided out using the positive theta pairing.

Finally choose real high-|Q| outgoing tags v_(a,l) which converge to the same fixed real v_l in every recoupling space of this size. The true finite Jacobi squared bond for Q_signed between s-1 and s is

    [((2a+1)²-s²)s²][((2l+1)²-s²)s²]/[16(4s²-1)].

Thus Q_signed/a converges as a finite matrix to the corresponding purely imaginary Hermitian tridiagonal limit, with at s=l a squared bond at least (3/16) l^4. This follows because the limiting squared bond divided by l^4 is ((2l+1)²-l²)/(4(4l²-1))>=3/16. Choose a threshold in (l²/8,l²/4) avoiding that finite limiting |Q| spectrum, and a real unit v_l in the upper spectral window. The corresponding actual finite-a real spectral projection of v_l, normalized, converges to v_l, by ordinary finite spectral continuity. Thus these actual tags v_(a,l) are in the |Q_signed|>=a l²/8 event for sufficiently large a. Every actual a_e tends to infinity, although their ratios need not agree. Normalize each local H(a_e,l,k) by its d_(a_e)^-5/2. All matrices and target tags converge to the same C_(l,k),v_l. On the two actual cut tag spaces select the real normalized anchor C_(l,0)^T v_l. The genuine five internal matched contractions and two cut vectors converge, in their physically complete fixed finite shape/radial sums, to EXACTLY the Gram square (1) with w_k=C_(l,k)^T v_l. It has a strictly positive limit from the anchor. No one k or shape index is selected. Restoring the actual face weights and all twelve high local factors in each half gives raw true cross >=c_l J^-48 for large J, with c_l>0 depending on fixed l, gamma and the comparable matched family. Every true cap tetra simultaneously has actual |Q_signed|>=c J l². This is not a high-spin stationary approximation of the nonuniform ordinary full transfer; it is its true selected shared datum with ALL inner labels/shape choices coherently summed and the full noncompact local coefficients restored.

In particular choose increasing sufficiently large integer thresholds N_l so that for J>=N_l this result holds with a_e>=l, l/J→0 along the eventual diagonal (e.g. N_l>=l²), and c_l J^-48>=J^(-48-1/l). Such thresholds exist for each fixed l by the proven positive asymptotic. Define l(J) as the largest l with N_l<=J, taking strictly increasing unbounded thresholds. Then l(J)→∞ as slowly as needed, ALL 36 target slice labels diverge, the actual full raw cross is >=J^(-48-o(1)) and all 24 true cap triples >=c J l(J)², with volume scale >=c' sqrt(J) l(J). This exactly strengthens the fixed spin-one volume route, and realizes a nonzero relative triple at the natural anisotropic product-of-areas J l². No explicit uniform growth rate of l(J) is claimed; it need not be any power of J. It is not the uniformly macro a^(3/2) result of sections 2-4 nor a proof of sharp principal occupation of these particular growing color families. In both regimes the same ordinary unmeasured EPRL map and its actual pressures and sector interpretations remain in force.

## Verification and remaining scope

GrowingFullCapVolume.lean proves the actual matched graph pairing and finite exact two-cluster double-sum Gram identity, strict anchored positivity for arbitrary signed finite vectors, cleared Heron lower and actual power accounting in stock Lean. growing-full-cap-volume-replay.py independently certifies the actual original graph, exact all-equal Lorentzian equator metric and all spacelike tetra occurrences, genuine scalar force Hessian and nonzero hinge curvature slope using the 80-bit dyadic exact arithmetic intervals, and the complete two-middle routing. The actual full Lorentz Gram magnetic estimates and fixed-rank whole noncompact limit are analytic deductions written above using the previously proven true compression bounds; the finite Lean certificates are not a claim those infinite-dimensional integrations have been fully kernel-formalized. The principal occupied scaling pressure of the whole full rho, regular metric/shape matching and physical continuum dynamics remain the principal unresolved directions.