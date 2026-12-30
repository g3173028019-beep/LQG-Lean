[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# An actual volume-visible principal pressure and its reducing physical sector

The original complete reflected EPRL transfer already supplies positive local-volume production from the bivalent cap, and honest all-depth positive volume responses from suitable physical incoming half wavepackets. We now construct a genuinely spectral principal-volume interface *inside the original full operator*, not an arbitrary projection or a newly normalized finite volume window. At fixed h there is a canonical physical pressure selected by a specified true local volume event; a positive leading eigenoperator at that pressure has nonzero stationary volume probability, and its true support is a reducing sector of EVERY original Kraus operator and the full transfer. The sector's full pressure equals this actual volume-visible pressure. This gives a precise criterion for when the construction is also a genuine global positive Perron state. Establishing equality to the entire original pressure for growing h remains a separate question.

We work in the same actual half-Hilbert-Schmidt reflection representation of the whole fixed-h original transfer Phi=F T_h F, compact, self-adjoint and completely positive, rho=||Phi||. The actual physical volume event P is a nonzero block-diagonal orthogonal projection on its genuine underlying half Hilbert space, e.g. the true spectral event at the chosen rank-one/matching/rank-three overlapping tetra where |Q_signed|>=cJ for the fixed-small-leg volume route, or |Q_signed|>=cJ³ for the local nondegenerate macro route. It is defined from the actual gauge-invariant flux triple at that tetra, retaining all other colors and tags, and commutes with the common seam blocks. The target construction proved some actual unit half v in this event with <v_volume,A v_b> !=0 for a genuine shared half amplitude A; thus its mirrored positive source X_v=|v><v| has nonzero response under the original Phi. The event is not asserted invariant under intermediate physical evolution.

## 1. Positive visible leading eigenmode for any actual positive source

For a unit positive HS source X in the original half algebra with Phi X!=0, let mu_X be its true self spectral measure for Phi on the entire original Hilbert space. By compactness and nonzero response, the maximum modulus r_X>0 of its occupied spectral points is attained at a nonzero true eigenvalue (not a finite regulator eigenvalue). All odd self moments <X,Phi^(2k+1) X> are nonnegative because the complete true Phi is CP and X>=0.

These facts imply that +r_X has a nonzero spectral atom of X. If not, the occupied endpoint must be -r_X. Dominated convergence on the ACTUAL self spectral measure would then give

    lim_(k->infty) <X,Phi^(2k+1) X>/r_X^(2k+1) = -mu_X({-r_X}) <0,

contradicting the true nonnegative odd moments. Notice that no Hilbert PSD spectrum assumption was made and a negative endpoint may coexist.

Let E_{r_X} be the true spectral projection of the complete Phi at eigenvalue +r_X. Consider the actual full adjacent-depth normalized source vector

    L_k(X) = (1/2)[(Phi/r_X)^(2k)+(Phi/r_X)^(2k+1)] X.

This uses the original ordinary repeated transfer, not a projection inserted between its layers. Since X has no spectral support with modulus above r_X, its spectral multiplier t^(2k)(1+t)/2 is bounded by one on the occupied interval, tends to one at t=1 and to zero elsewhere (in particular t=-1). Hence L_k(X) converges in HS norm to E_{r_X} X. Every L_k(X) is PSD in the actual half algebra because each entire Phi power is CP. Thus the limiting eigenoperator is truly PSD, nonzero. Define

    Y_X=E_{r_X} X/||E_{r_X} X||_2,    Phi(Y_X)=r_X Y_X,
    eta_X=<Y_X,X>=||E_{r_X} X||_2>0.

This is a volume-accessible leading eigenmode when the original X is a volume source, not a guess from a projected shape operator. Also r_X>=||Phi X||, because the complete spectral measure has modulus at most r_X. The preceding actual positive cross lower to volume gives r_{X_v}>=c J^-48 in the fixed-small-leg comparison, or >=c J^-71 in the macro local volume comparison. Both are bounds on an existing true positive eigenvalue of the ENTIRE original transfer, not just a regulator pressure.

## 2. A canonical volume-visible pressure independent of faithful probe choices

Choose ANY positive HS unit probe X_P supported in the physical volume event P, with support exactly P. Such probes exist concretely: take any orthonormal basis of the event in its actual half color/seam blocks, mix its rank-one projectors with strictly positive square-summable (e.g. summable geometric) weights, then normalize the HS vector. Each gauge-invariant local-volume event is a direct sum of ordinary finite spin/tag blocks, so this is a genuine positive physical probe even if the total event Hilbert space is infinite.

Denote its visible rate by r_P=r_{X_P}. It is nonzero. In fact the previously prepared pure volume source v lies in P, and its leading PSD Y_v from section 1 satisfies <Y_v,|v><v|>>0, so P Y_v P is nonzero. Strictly faithful positive X_P on P then has <X_P,Y_v>>0. (For positive HS operators faithful on the relevant support this pairing is strictly positive whenever the supported other operator is nonzero, by its ordinary compact diagonal spectral expansion.) Thus r_P>=r_{X_v}.

The value r_P does NOT depend on the particular strictly faithful weights or basis used for X_P. To prove this, for two such probes X1,X2 take Y_1 at r_1 given by section 1. Because <Y_1,X1>>0 and X1 is supported in P, the positive corner P Y_1 P is nonzero. Therefore <Y_1,X2>>0 by the latter's strict faithful support. This is an overlap with a true positive eigenoperator at r_1, so r_2>=r_1. Conversely exchange the probes. Thus the actual r_P is a property of the specified genuine physical volume event in the original Phi, not of a selected arbitrary positive normalization.

Indeed r_P is EXACTLY the supremum of the true visible rates of normalized pure half sources |v><v| in P. One inequality follows as above from their leading positive eigenoperators. In the other direction the positive leading Y_P from X_P has P Y_P P nonzero, so some unit v in P has <v,Y_P v>>0. Its mirrored pure source hence sees the exact eigenvalue r_P and its true rate is at least r_P. All v may be chosen in ordinary actual seam blocks, since P and Y_P are block-diagonal there. For positive sources supported on P with no response the visible rate can simply be zero; they do not affect this statement.

This provides an exact observable-specific criterion about the WHOLE true principal spectrum:

    r_P = rho
        iff some actual positive whole-pressure principal Y
            has strictly positive half-volume event probability Tr(P Y²).

For the forward implication Y_P is such an actual norm eigenoperator and P Y_P P!=0. Conversely if an actual positive norm eigenoperator Y has Tr(P Y²)>0, its PSD block P Y P cannot vanish (positivity then forces its off-diagonal corner with P also zero), so its overlap with X_P is strictly positive. Thus X_P sees rho. We do not assert that this equality holds for either of the growing volume event choices yet: it is precisely the remaining whole-principal volume problem. But r_P is now a canonical true scale, rather than a guessed geometry-selected reference number. For our two actual event examples

    c J^-48 <= r_P <= rho_h <= C_epsilon J^-30+epsilon polylog J

in the fixed-small-spin nonzero-volume route, and replace J^-48 by J^-71 in the explicitly macro local-volume event route. These are actual whole-operator visible spectral brackets, not eigenvalues obtained after filtering dynamics.

## 3. The true volume-visible pressure is the FULL pressure of an actual reducing physical sector

Let Y=Y_P be unit positive at r_P and K be its ordinary half support (orthogonal projection P_Y onto the closure of its range, blockwise actual seam spaces). The original CP identity Phi(Y)=r_P Y implies separately for EVERY actual Kraus operator A,

    A Y A^dagger <= r_P Y.

Consequently A maps K into K (from the support of the positive operator on the left, equivalently the standard bounded Douglas relation). The original adjoint Kraus sum is equal to Phi by its actual self-adjointness, as previously proved for alternating volume propagation. Therefore also A^dagger maps K into K. Thus K is a REDUCING subspace for each original A, not merely selected after each band. In particular the actual Hilbert space of HS operators supported in K is reducing for the original full Phi, by ordinary Kraus action (the complement and rectangular corners remain invariant too). It carries a compact, self-adjoint, CP restriction of the SAME original transfer. The sector is determined dynamically from the physical event's actual leading state, not equated with P itself or obtained by projecting onto a geometry event at successive depths.

Its true full norm is exactly r_P. For suppose the restricted CP map's norm were larger. The genuine compact self-adjoint CP Perron argument would yield a positive unit HS eigenoperator Z at that higher positive end on K. But Y has strictly faithful support on K by definition, implying <Y,Z>>0. One may see this directly by diagonalizing compact positive Y with all strictly positive eigenvalues on its support: a nonzero PSD Z cannot have all diagonal entries zero there, and their weighted trace pairing is strictly positive. This contradicts actual self-adjoint orthogonality for distinct eigenvalues. Thus the restricted pressure is r_P. In particular Y is not merely a subprincipal vector of a guessed finite projected matrix: it is the true principal vector of this genuine full reducing physical sector. If independently r_P=rho, it is also a whole principal mode; otherwise the distinction is essential.

The exact positive norm-state construction of Perron normalization in the full half algebra now applies to that dynamical support with pressure r_P. It gives an actual unital CP covariance channel with faithfully stationary D_P=Y² there. Its Hilbert sandwich intertwines with the ORIGINAL Phi/r_P on that true reducing HS subspace. Because the sector is reducing, the complete original powers restricted to these physical source vectors are identical to the full powers, no intermediate support truncation required.

## 4. Actual local-volume probability and genuine area/volume Hilbert response in this pressure sector

Write eta=<Y,X_P>=||E_(r_P) X_P||_2>0. As X_P is supported in P, Hilbert Cauchy-Schwarz gives eta<=||P Y P||_2 (X_P unit). Therefore the actual full mirrored cap eigenvector Y has joint volume-event weight ||P Y P||²_2>=eta²; the genuine half-state stationary volume probability also satisfies

    delta_V=Tr(D_P P)=||P Y||²_2 >= eta²>0.

These are strict weights in the exactly original local volume observable (with its actual tag spectral threshold) at an actual positive eigenstate of the original Phi. No quantitative uniform-in-J lower on eta is proved here.

For the real area-incidence operator N of the previously established principal geometry argument, N>=12 and N=12 only on the bivalent line. Nonzero triple volume threshold at the selected tetra entails at least TWO nonzero slice legs and excludes that bivalent line. Since the volume test P lies in fixed physical color blocks, it commutes with N. Thus A=(N-12)/24>=P/24. Both are true bounded gauge-invariant physical half observables. In the sector's actual normal equilibrium,

    Tr(D_P P)>0,    Tr(D_P A P)>=delta_V/24>0.

Use the genuine physical sandwiches Z_P=Y^(1/2) P Y^(1/2) and Z_A=Y^(1/2) A Y^(1/2). These are actual positive HS sources supported on the true reducing sector, with Z_A>=Z_P/24 and <Y,Z_P>=delta_V. On that sector S_V=Phi/r_P is the complete original self-adjoint contraction, CP, with Y at +1. The even and adjacent even/odd spectral multipliers are everywhere nonnegative and equal one at +1. Thus the actual full Hilbert cross pairings obey for every integer k>=0

    <Z_A,S_V^(2k) Z_P> >= delta_V²/24 >0,
    <Z_A,(S_V^(2k)+S_V^(2k+1))/2 Z_P> >= delta_V²/24 >0.

Positive order and CP give the cross lower from the Z_P self lower. These pairings are genuine all-depth physical area/volume responses in the real volume-accessible principal sector, performed by the original ordinary powers with its actual sector pressure scale. They are positive at fixed h with no intermediate area, volume or support measurement and no guessed uniform gap. The global common rho normalization instead introduces the separate factor (r_P/rho)^depth, and cannot be interchanged with this sector normalization without proving equality; any growing-J uniform stationary volume fraction remains unproved.

## 5. Extracting the actual canonical volume pressure from genuine returns

The canonical r_P can in principle be read from true unmeasured volume-source correlations, not from a new transfer's fixed-point fit. For any faithful unit positive probe X_P as above let

    a_k=<X_P,Phi^(2k) X_P>.

The true spectral measure gives a_k>0, and eta² r_P^(2k)<=a_k<=r_P^(2k). Consequently a_k^(1/(2k))->r_P as k grows. The actual consecutive even moments are log convex by spectral Cauchy-Schwarz (a_(k+1)²<=a_k a_(k+2)), so the ratio sqrt(a_(k+1)/a_k) is nondecreasing, bounded above by r_P, and tends to it by the actual endpoint spectral atom and dominated convergence. The adjacent limits yield Y_P as in section 1. All these are genuine whole physical powers at the original raw scale, not fitted shape-measured dynamics. There is no uniform-in-J rate claimed absent a true visible spectral-weight lower and gap. Prior actual pressure and volume response bounds give rigorous nonzero polynomial lower scales but do not yet evaluate this canonical r_P for the growing Regge family.

VolumeVisiblePressure.lean verifies the universal finite weighted even-moment log convexity and strict faithful positive diagonal pairing backbone without Mathlib. Compactness, true CP support reduction, event-faithfulness argument, exact spectral limits and both geometric observable responses are analytic deductions using the original full proven transfer. This is a positive physically defined normalization/sector and principal local volume weight in that sector, leaving the exact whole-pressure equality as the central clearly separated open question.
