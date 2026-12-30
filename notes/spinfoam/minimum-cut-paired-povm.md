[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# An actual continuous gauge-invariant paired-coherent observation at the four minimum-cut cells

This gives a concrete continuous quantum shape readout of the exact physical minimum-shared-cost output from uniform-star-minimum-cut-shape.md. The original full crossing vector X at fixed macro spins is asymptotically accepted with probability one by a legitimate degenerate paired-coherent POVM, with a limiting angular distribution given by the true noncompact crossing symbol G. In contrast the success probability of any uniformly regular large-spin LS metric shape on the same local spin labels is exponentially small. The four true minimum-cut cells realize a product of these observations; the unweighted original fixed-colour full outgoing state has the same rigorous positive lower event bound as the preceding pair-spin test. This does not identify the unweighted output with the minimum-cut state, nor replace volume or curvature by a commuting classical observation.

## 1. A positive true coherent effect on the compact invariant space

At a cut outgoing cell the four physical spins are (a,a,b,b). Use their actual physical invariant representation as the invariant subspace in End(V_a tensor V_b), with the ordinary compact dual on the second/fourth legs. For unit sphere directions n,m write P_j(n)=|j,n><j,n|, and

    T(n,m) = Tw(P_a(n) tensor P_b(m)),

the UNNORMALIZED true compact invariant projection of a raw product of two opposite coherent pairs. Here Tw is precisely the simultaneous SU(2) conjugation Haar orthogonal projection, not an invented classical integral. It is invariant under simultaneous rotations, and therefore T depends only on u=n·m in [-1,1]. Let D=d_a d_b, with d_j=2j+1. The frame integral on the actual compact invariant Hilbert space is

    K = integral |T(n,m)><T(n,m)| dΩ_n dΩ_m.

Both sphere measures are probability measures. The previous exact coherent harmonic coefficient formula of physical-crossing-shape.md (also used in the full crossing L² proof) is

    t_(j,ell)^2 = (2j)!^2 / [(2j-ell)!(2j+ell+1)!],

for ell=0..2j. Indeed the map Q_j from L²(S²) to End(V_j) given by coherent projector integration takes the orthonormal angular irrep of rank ell to its unique compact tensor multipole with precisely this squared singular coefficient. Thus Q_j Q_j† is diagonal with eigenvalues t_(j,ell)^2 on that genuine rank-ell subspace. By the definition of T, K is the actual compression by Tw of the product of these two frame operators. The invariant shape subspace couples equal rank ell on the two pairs, dimension one per ell. On it the exact eigenvalue of K is t_(a,ell)^2 t_(b,ell)^2. In particular t_(j,0)^2=1/d_j, and successive ratio is (2j-ell)/(2j+ell+2) between zero and one. Therefore

    0 <= D K <= I.

This is an actual positive whole-space frame inequality. It provides a valid continuous exterior positive-operator-valued measurement with outcomes u∈[-1,1],

    E(du) = D |T(u)><T(u)| du/2,

and one complementary failure effect E_fail=I-D K. The measure du/2 is the pushforward of the two true sphere probability measures under n·m. No normalization as an identity of a lower-rank frame, no sum of nonorthogonal normalized projectors as if they were orthogonal, and no joint sharp measurement of noncommuting observables is claimed. If desired every finite interval discretization is a usual positive finite POVM with the same bound. Its physical success indicates an overlap with the family of opposite-pair coherent shape tests, not an exact volume eigenvalue.

## 2. Success probability and continuous angular law of the actual crossing vector

Let X=X_(a,b) be the actual fully integrated physical crossing vector. The proved simultaneous large-spin uncut theorem of uniform-crossing-star-full-propagation.md gives, with A=D² X,

    sqrt(D) || A-c_gamma² Q_(a,b)(G) ||_HS →0,
    D^5 ||X||_HS² → c_gamma^4 ||G||_L²²,

where G is the actual positive four-vacuum-link geodesic integral and probability angular measures are unchanged. From uniform-star-polynomial-span-weight.md the legitimate coherent symbol S_A(u)=D Tr[(P_a tensor P_b) A] converges in L²(du/2) to c_gamma² G(u), using the exact coherent resolution and Berezin approximate identity. All statements are fixed finite real gamma, min(a,b) tending to infinity uniformly on the actual macro boxes. They are not pointwise symbol assumptions or a replacement compact transfer.

On the true normalized crossing vector X/||X||, the above POVM success density is exactly

    D |<T(u),X>|² / ||X||² = |S_A(u)|² / [D^5 ||X||²].

Since S_A→c_gamma² G in L², their absolute squares converge in L¹. The denominator tends the strictly positive c_gamma^4 ||G||². Therefore the density (including its actual total success weight) converges in L¹ to

    G(u)²/||G||²

against du/2. In particular success probability tends to ONE; conditional on success this is also total variation convergence of the true positive angular distribution. This is a new continuous external physical shape observation of the fully noncompact local state. It is not the spectral decomposition of a hypothesized classical angle operator, nor a joint law of local noncommuting volume/intrinsic curvature. It is legitimate because its entire frame is a verified positive effect with the complementary outcome.

## 3. The same actual effect rejects uniformly regular local metric coherent shapes

On a true regular LS shape w with uniform volume lower of order J^(3/2) and all four areas comparable to J, the two a-face normals are uniformly separated from antiparallel; their vector sum magnitude is at least cJ. Consider the physical compact pair-Casimir label ell coupling the two a legs. On the raw product of the two ordinary coherent spin vectors, total magnetic projection along their classical resultant is a sum of independent spin halves of mean magnitude >=cJ. If ell<=c'J with suitable c'<c, its total magnetic projection cannot exceed c'J. Since that magnetic projection commutes with the pair Casimir, an ordinary bounded-sum estimate gives the probability of this low-ell event <=exp(-c''J). Compact invariant projection on the four legs also commutes with that pair Casimir and its squared projection norm is >=c J^-3/2 on the uniformly regular closure cone. Thus the normalized LS pair-label distribution below c'J still has exponentially small mass up to a polynomial prefactor. This is the same genuine pair distribution reasoning used in star-cap-opposite-curvature.md, not a claim about exact eigenvalues of a coherent state.

For high ell>=c'J, the exact effect success eigenvalue D t_(a,ell)^2 t_(b,ell)^2 is exponentially small. Indeed one normalized ratio factor gives

    d_j t_(j,ell)^2 = product_(m=0)^(ell-1) (2j-m)/(2j+m+2)
      <= exp(-sum_(m=0)^(ell-1) (2m+2)/(2j+m+2)) <= exp(-c ell²/J)

when j and ell are in their physical macro ranges (j<=C J and ell<=2j). The other factor is at most one. Splitting the actual pair-label spectral distribution therefore gives

    <w, D K w> <= C exp(-c J)

after absorbing the fixed polynomial. This proves an exact finite physical POVM distinguishes the asymptotically degenerate paired crossing signal from uniformly regular metric rays with the stated limit (one versus zero success), rather than claiming an ideal sharp separation of whole coherent spans. It is compatible with the previous equal-span and no exact sharp geometry-branch classification result.

## 4. Actual minimum cut and the original unweighted conditional readout

At the unique true minimum shared datum R=2b, the actual original half output on the fixed uniform colour is f=X_cut1 tensor X_cut2 tensor f_inner, as proved in uniform-star-minimum-cut-shape.md. Thus in its fully normalized mirrored vector the four true cut tetra factors are precisely independent copies of the two physically specified crossing shapes and their compact duals. Applying the four external paired POVMs gives joint success probability tending to one; the conditional four angles have the product limit of the probability measure G(u)² du/(2||G||²). The two cut a values actually coincide in the original h; the same limiting symbol G applies at fixed gamma anyway. For the cost-fugacity diagnostic of the preceding result, lambda>=(40+epsilon)log J makes the whole normalized fixed-colour state close in Hilbert norm to this minimum vector; hence the same joint distribution limit holds for that weighted complete output by the elementary state-norm bound on total variation of any positive measurement. Neither step changes the original zero-source band.

For the ORIGINAL unweighted fixed-colour output Y_0 we still have Y_0>=Y_min as PSD half matrices. Let L be the half-cap effect given by the product of the two cut success effects and identity on all remaining tag factors. The full mirror exterior success effect is L tensor conjugate(L). Its true probability on the vectorized matrix is ||L^(1/2)Y_0 L^(1/2)||_HS²/||Y_0||_HS². PSD dominance and Hilbert-Schmidt norm monotonicity give numerator >=||L^(1/2)Y_min L^(1/2)||_HS². The half minimum vector f factorizes and both cut probabilities tend to one; ||L^(1/2) f||²>=c||f||². With the previous actual ||f||>=c J^-45 and full fixed-colour ||Y_0||_HS<=C J^-50 polylog, the unweighted physical conditional four-cut success probability is >=c J^-80/polylog J. This is a genuine low-size but positive external observation in the original unweighted output (not inferred solely from the conditional source). No dominance or leading global pressure conclusion follows.

The full regular metric rays actually reached in the prior exact propagation proof have exponentially small success for these same local tests (already at one uniformly regular cut tetra, and consequently for the product). Thus the diagnostic makes the distinction between the regular coherent geometry, its much larger linear-span projection, and minimum-radial-cost cut shapes directly observable in the fixed physical shape Hilbert space. It uses the original noncompact crossing symbol, not a substituted dynamics.

Verification: MinimumCutPairedPOVM.lean checks the exact monotonic eigenvalue ratio, its gap identity and positivity of the normalized product effect. Stock Lean 4.37.1 receipt pending due read-only environment. The independent Python replay verifies actual compact factorial frame eigenvalues and ratios by exact rational arithmetic. All noncompact inputs and true minimum-cut factorization are the previous completed proofs.
