[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Same-pressure-scale positive volume production via a resonant two-high/two-fixed-spin Lorentz Gram

The original matched local-volume construction supplied actual locally nondegenerate MACRO four-valent target tets with full positive transition lower J^-71. We now derive a separate, sharper **same-as-bivalent-pressure-scale** constructive channel with two high legs and two fixed spin-one legs. Although its local volume is a quantum smaller scale (sqrt J rather than J^(3/2)), it is truly nonzero and uses the entire physical four-valent shape space at the affected cells. The key is a genuine uniform high-a edge Gram lower in the resonant list (a,a,1,1), not covered by the earlier uniform nonresonant four-macro-spin theorem. This is useful as an actual pressure comparator involving nonzero quantum volume.

All results are at the original fixed finite real gamma, same actual mirrored h family and the same fully unmeasured transfer. No alternative dynamics or pressure assumption is introduced. We prove that on the real three-dimensional invariant space

    G(a,a,1,1) >= c_gamma d_a^-1 Id,     d_a=2a+1,             (1)

for all sufficiently large actual integer a. This yields the genuine complete local theta operator lower Q(a,1,1;a)>=c d_a^-5/2 Id. The same actual original intersecting-star route now has a target with both selected reflected tetrahedra in a true |Q_signed|>=c J quantum volume spectral event, and full transition from the original bivalent source >=c J^-48, the same large-spin power as its sharp full bivalent self-return.

## 1. The genuine high-pair tensor operators at compact ranks s=0,1,2

Identify the two equal high compact legs V_a tensor V_a with End(V_a) via the actual unitary magnetic dual. It decomposes under compact conjugation into one copy of each rank s=0,...,2a. On the two fixed spin-one legs there are exactly s=0,1,2. The genuine full invariant space at (a,a,1,1), a>=1, therefore has orthonormal recoupling basis I_s that pairs the equal high and low pair s irreps by their ordinary normalized singlet. Write any unit I=sum_s c_s I_s. The low pair basis at s,m=0 consists of three orthonormal vectors |(1,1)s,0>.

For the high pair, the normalized zero magnetic tensor for rank s=0 is the operator Id/sqrt(d_a). At s=1 it is J_z/sqrt(Tr J_z²). At s=2 it is (3 J_z²-A Id)/sqrt(Tr(3 J_z²-A Id)²), A=a(a+1). These are indeed the genuine compact tensor rank components: the first two are the scalar and vector, while the last is the zero magnetic component of the symmetric traceless product of two vector generators, transforming in rank two and orthogonal to the scalar. Each has multiplicity one in End(V_a). Standard invariant dual phases may be absorbed into the corresponding unit basis vector. The exact normalized traces are

    Tr J_z² = d_a A/3,
    Tr J_z⁴ = d_a A(3A-1)/15,
    Tr(3 J_z²-A Id)² = d_a A(4A-3)/5.

The two finite integer magnetic sums and the quadrupole trace identity are verified natively in FixedSmallVolumeReturn.lean, universally in integer a, rather than sampled. In the ordinary rank-s singlet invariant I_s there is also the factor 1/sqrt(d_s), d_s=2s+1. For fixed polar offset k and m=a-k, the zero-total-magnetic pair (m,-m) coefficient of I_s, after multiplying by sqrt(d_a), therefore tends in magnitude to one, with the corresponding low vector |(1,1)s,0>. To see this directly:
* s=0 has exactly that normalization.
* s=1 uses m/sqrt(A), tending to +1 at the north and -1 at the south pole, after the rank-three singlet factor.
* s=2 uses (3m²-A)/sqrt(A(4A-3)), tending to +1 at either pole after the rank-five singlet factor.

The actual spin-a dual introduces only a common phase for given high m. The fixed singlet/tag basis phases and the south-pole parity can be included in fixed unit phases of each low vector. Consequently for a general coefficient vector c=(c0,c1,c2), the rescaled conditional low vector at the high magnetic pair (m,-m) tends (apart from a common irrelevant phase) to W_+ c or W_- c at the two poles, where W_± are ISOMETRIES onto the same three-dimensional low space m3+m4=0, with the phases just described in its orthonormal coupled-s basis. This is a uniform finite-dimensional linear convergence for each fixed offset. We do NOT approximate the entire high pair magnetic distribution by its polar values.

For any unit invariant I, the genuine normalized reduced density of one high spin is Id/d_a by SU2 irreducibility. At fixed m the sum of squared coefficients over all other magnetic labels is therefore exactly 1/d_a. As the rescaled mu=0 low conditional vector just found has squared norm tending to ||c||²=1, the remaining rescaled probability at total high magnetic projection mu not zero tends to zero at each fixed polar offset, uniformly over the finite coefficient unit sphere. There is no assumed independence of the high or low magnetic labels.

## 2. Actual positive operator limit of the complete resonant Gram

Let F_I(r) be the ordinary Cartan magnetic diagonal pairing of the four real compressed minimal-K boost matrices on I. The genuine scalar Gram is the full radial integral

    <I,G I>=4 pi ∫_0^infty sinh²r F_I(r) dr.

For r>0 fixed, the actual pole envelope q(r)^(k+1)+q(r)^(2a-k+1) on the first high coefficient, with q(r)<1, and its exact leg marginal bound all rescaled magnetic sums by summable geometric tails in polar offset. Other legs are bounded in operator norm. Thus at each fixed polar offset one may use the preceding conditional limit. On the surviving mu=0 high pair its two boost coefficients are actual complex conjugates by the compact Weyl and unitary inversion relation. The previously proved real-beta fixed-pole limit gives their product |p(r)|^(2k+2) with p(r)=1/(cosh r+i gamma sinh r). On the low pair m3+m4=0, the two fixed spin-one coefficients are also conjugates. Define D_1(r) on that actual three-dimensional low magnetic space to be the diagonal operator of |t_(1,m)(r)|² for m=-1,0,1. It is positive semidefinite, and tends to the identity as r tends to zero.

Summing the geometric high pole series in each of the two pole regions and using the uniform vanishing of the other conditional components therefore gives the exact pointwise limit

    d_a F_I(r) ->
    [ <W_+ c,D_1(r) W_+ c> + <W_- c,D_1(r) W_- c> ]
                                 /[(1+gamma²) sinh²r].

Here |p|²/(1-|p|²)=1/[(1+gamma²)sinh²r], and the two isometries correspond to one geometric series per pole. For rigorous radial domination use the true first-high marginal and all other actual op envelopes:

    d_a |F_I(r)| <= ||T_a(r)||1 ||T_a(r)||op ||T_1(r)||op²
                  <= C phi(r)^4 (1+1_(r<1)r^-2).

Multiplication by the genuine sinh²r Haar density is integrable from zero to infinity. Thus DCT for the COMPLETE original integral gives, on the coefficient space,

    lim d_a <I,G I> =
      [4 pi/(1+gamma²)] ∫_0^infty
        ( <W_+ c,D_1(r)W_+ c> + <W_- c,D_1(r)W_- c> ) dr.    (2)

The right-hand operator is strictly positive definite. Indeed for r in a fixed small positive interval, all three actual low-spin compressed coefficients have modulus >=1/2 by continuity at the identity, so D_1(r)>=Id/4. Both W_± are isometries. Thus the right-hand side is bounded below by a uniform positive multiple of ||c||², independent of a; it is also finite, as D_1 op<=C phi(r)^2. The finite-dimensional quadratic-form convergence promotes to operator-norm convergence by polarization in the fixed three-dimensional coefficient basis (there is no growing matrix dimension here). Hence the exact complete G is >=c_gamma Id/d_a at large a. This proves (1) despite the genuine signed resonance due to equal high and low labels. No assumed strict nonresonance margin was used.

The ordinary whole theta shape Gram comparison from whole-theta-shape-gram-floor.md (valid even on resonance) now gives

    Q(a,1,1;a) >= c_gamma d_a^-1/2 G^dagger G
                >= c'_gamma d_a^-5/2 Id.                  (3)

The two small lateral spin dimensions are fixed constants; all three active length-two paths, direct a, and the actual vacuum links remain in this original positive theta integration.

## 3. Actual nonzero local volume spectral shape at the resonant list

In the very same actual invariant space take I_0, the product of the high a,a singlet and the low 1,1 singlet. Let

    D=J_1 dot J_3, E=J_1 dot J_4, S_L=J_3+J_4,

where leg 1 is one high leg, legs 3,4 are the two exact spin-one legs. These physical gauge scalars act on the actual invariant space. The compact Gauss law gives D+E=-S_L²/2 on that space: high pair total is the negative low pair total, and the equal high single-spin Casimirs imply J_1 dot (J_1+J_2)=(J_1+J_2)²/2. Operators on distinct legs commute. Their exact compact commutator is [D,E]=i Q_signed, with Q_signed=J_1 dot(J_3 cross J_4). Consequently

    Q_signed = (i/2)[D,S_L²] on the true invariant space.

Each J_1 component acting on the high singlet transforms in rank one under the high pair's total compact rotation; each J_3 component acting on the low singlet does the same for the low pair. Contracting them as D preserves the gauge invariant singlet, and D I_0 lies wholly in the equal pair s=1 invariant line. Since S_L² I_0=0 and S_L² D I_0=2 D I_0, it follows EXACTLY that Q_signed I_0 = -i D I_0.

On the normalized singlet the one-leg density is exactly maximally mixed; for the high leg Tr(J_i J_j)/d_a = A delta_ij/3, and for the low spin-one leg it is 2 delta_ij/3. Therefore the actual norm is

    ||Q_signed I_0||²=||D I_0||² = 2 a(a+1)/3.

The physical Q_signed is a self-adjoint finite operator in the genuine invariant space. It follows that some true unit eigenvector I_V has eigenvalue with magnitude at least sqrt(2a(a+1)/3)>=c a. This selects an actual quantum volume/flux-triple spectrum endpoint, not a semiclassical guess for these two fixed small face areas. Since a~J, |Q_signed|>=cJ on this prepared state, and its intrinsic volume proxy sqrt(|Q_signed|) has order at least sqrt J. The corresponding upper order a on the triple itself follows directly from one high angular momentum norm and two fixed spin-one norms. This is a genuinely nonzero quantum volume shape, NOT the macroscopically regular volume J^(3/2) of four comparable nondegenerate fluxes.

## 4. Original shared route and full same-pressure-scale positive local volume production

Use the two intersecting actual mirror seam stars x=4,z=7 of MatchedLocalVolumeGeometry, now setting l_x=l_z=1. All twelve matched slice colors a_e remain unchanged; the six actual new slice edges carry spin one. There are the same 2 reflected four-valent tets, 8 singly decorated trivalent tets and 14 unchanged bivalent tets. At the two overlapping tets choose the real gauge-invariant I_V just constructed, reflected to the partner so the target is a genuine PSD rank-one HS preparation. Other cap tags are unique.

Select actual shared cut radials r_4=r_7=1, all others zero. As already proved from the exact physical zero-edge graph, the half internal radial values are all uniquely zero, and all internal side tags are unique. The ONE nontrivial variable shared tag is the actual four-label C=(4,7) on the genuine seam, with a,a,1,1. Contract its actual squared sum against the normalized I_V under the canonical compact theta slot identification, equivalently choose an orthonormal shared tag basis containing that vector, which gives the same CP map. The genuine local expectation is bounded from below by (3). No selection of arbitrary unshared coherent histories has occurred. The other local factors are the established bivalent triangle and fixed-small-leg trivalent theta of MatchedSpinOneDecoration, all at least c J^-5/2. Thus all 24 true integrated local scalar magnitudes now have the SAME such lower, including the two genuine volume tets. The exterior matching factors give J^12; the extra six spin-one labels and two radial spin-one labels contribute only fixed ordinary positive weights. Therefore the full original CP scalar, and the same unphased T_h element since the matched seam phase is unchanged, obeys

    g_V = <X_V,T_h X_b> >= c J^(12-24*5/2)=c J^-48.          (4)

This is a same-large-J-power comparison to the actual sharp ORDINARY bivalent self return b_h=Theta(J^-48). Since the true source and target are orthogonal and positive, their pair Rayleigh gives rho_h>= (1+kappa_V)b_h for a uniform kappa_V>0, and additionally one may include this genuinely nonzero-volume state in the positive comparison family with the previously constructed trivalent states; no assumption of invariant compressed dynamics is involved.

At both affected actual tetrahedra the target tag is an exact |Q_signed|>=cJ spectral state (the reflected dual has the same absolute triple), i.e. it lies in the genuine simultaneous volume event. Let P_V be that physical final output projection retaining all other colors/tags. The established whole pressure upper rho_h<=C_epsilon J^-30+epsilon polylog yields the true relative amplitude bound

    <X_V,S X_b> >= c_epsilon J^-18-epsilon/polylog J,
    ||P_V S X_b||² >= c_epsilon J^-36-2epsilon/polylog J.

The last inequality is simply the complete output projected norm lower using the EXACT event-supported unit target, not a postselected probability or intermediate measurement. These powers improve the earlier macro-fourleg J^-71 comparison for this different, genuinely quantum smaller-volume regime. They show positive production of local quantum volume on the SAME large-spin raw scale as the true bivalent pressure comparator, despite the resonance. A proof of the sharper full rho_h asymptotic, a classical tetra volume of order J^(3/2) at the same pressure scale, or a genuine positive principal-mode volume distribution is still not supplied. In particular the previously established stationary area/flux detector correlations cannot be reinterpreted as a stationary volume law merely from the off-diagonal lower (4).

FixedSmallVolumeReturn.lean directly proves finite compact magnetic sums/normalizations and the cleared squared-volume scale for actual integer high a, without Mathlib dependencies. The genuine fixed-pole noncompact limit, exact SU2 invariant representation and shared cut route are analytic deductions above, using the same previously verified original graph and exact physical theta comparisons, not a new approximate local amplitude or a modified theory.
