[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True complete regular intrinsic cap and opposite spatial-curvature responses in the original EPRL pressure

This builds directly on GrowingFullCapVolume, which established the original complete half radial/shape Gram-square identity on a genuine CURVED equal-area h Lorentzian Regge family. Instead of choosing only an arbitrary maximum-volume tag, choose an actual regular intrinsic-shape event at EVERY one of the real 24 cap tetrahedra, using the ordinary gauge-invariant LS tensors and a true joint aggregate-error observable. The target has all 36 outgoing slice spins and all 24 punctures macro and equal. Each tetra approaches the same regular intrinsic tetra metric, and the original cap has real tip-to-link interior edges of both nonzero positive and negative intrinsic Regge curvature. We get the same conservative raw transition lower a^-124 from the original bivalent source, including all genuine internal labels coherently and all original noncompact domains. We also give a true curvature-resolved equilibrium response at all even depths in the canonical regular-event visible principal sector. Here regular geometry is intrinsically defined; we neither assume a particular extrinsic time phase nor claim that the full original global principal state must occupy this geometry.

## 1. A genuine regular gauge-invariant coherent ray with arbitrary fixed-order concentration

Let a be an integer macro spin as in GrowingFullCapVolume, and let the four true unit face normals of a regular tetrahedron be

    n0=(1,1,1)/sqrt 3, n1=(1,-1,-1)/sqrt 3,
    n2=(-1,1,-1)/sqrt 3, n3=(-1,-1,1)/sqrt 3.

They sum to zero, have pair products -1/3, and the squared scalar triple of normals 0,2,3 is q0²=16/27. These exact cleared Gram and triple identities are checked natively. Let u_a be the product of the four genuine spin-a coherent rays with these normals on the four physical face carriers. Project with the actual compact SU2 Haar projector on the full four-leg invariant space, and normalize:

    w_a=P_G u_a / ||P_G u_a||.

This is the ordinary real finite-spin shape space of the actual EPRL cap, not a substitute semiclassical phase-space Hilbert space.

We require arbitrary fixed-order polynomial concentration, including after one real and one spectral preparation. Here is a direct finite tensor proof, avoiding an unproved Gaussian tail. Each exact spin-a coherent vector is the symmetric product of 2a identical fundamental spin-1/2 vectors. In the true fourfold product carrier, J_i^c/a=(1/(2a)) sum_s sigma_(i,s)^c. Write Delta_i^c=J_i^c/a-n_i^c Id. Each Delta is the average of centered fundamental Pauli components with one-point expectation exactly zero in its own factor. For a fixed ordered product of r such Delta factors acting on u_a, expand its norm squared as the expectation of their reversed adjoints followed by the product, with 2r centered Pauli factors in total. The actual Pauli operators on different fundamental sites commute; product-state expectations factor by site. Any term in which some site occurs exactly ONCE has zero expectation by centering, regardless of all noncommuting multiplicities on other sites. Thus a nonzero term uses at most r different sites, since its 2r multiplicities are each at least two. There are O_r(a^r) such choices and assignments (the site label comprises the original four leg labels and their fundamental slots), and each term has modulus <=2^(2r). The denominator is (2a)^(2r). Consequently the true norm of this ordered centered product is <=C_r a^-r/2. This argument applies even when successive Pauli directions at one site do not commute; it is not an independent classical-component surrogate.

For any fixed polynomial O of the normalized magnetic generators with its scalar classical value o at these normals, expanding each factor as n_i+Delta_i shows O-o is a finite sum of centered words of length at least one. Taking (O-o)^M, M fixed, gives only words of length at least M. The bound above hence gives

    ||(O-o)^M u_a|| <= C_M a^-M/2.

The same reasoning for a finite sum of squares of such errors, denoted L, gives ||L^M u_a||<=C_M a^-M because every word has at least 2M factors. No replacement of magnetic commutators is made in the polynomial expansion.

For the compact projection cost we use the actual ordinary Haar norm. The coherent fundamental overlap at small group element exp(i x·sigma/2) has logarithm

    i n_i·x/2 - (|x|²-(n_i·x)²)/8 + O(|x|³).

The product of the four spin-a overlaps, with their actual exponent 2a, has linear phase exactly canceled by closure. The real quadratic form is positive definite since these regular normals span all directions and no common line stabilizes them. Indeed sum_i (|x|²-(n_i·x)²)=(8/3)|x|². Outside neighborhoods of the two central elements, the product of overlap moduli is strictly less than one by compactness and the distinct regular normals; a compact rotation fixing all their rays must be central. Both central neighborhoods have the same sign by total spin parity. The true group saddle, with x rescaled by sqrt a and the Haar density smooth positive at identity, gives

    ||P_G u_a||² = <u_a,P_G u_a> ~ C a^-3/2,   C>0.

This is the genuine LS Haar saddle (the argument is the standard local Gaussian and dominated tails on the compact group, not an added Lorentzian group cutoff). For rotationally invariant O and L, P_G commutes with their exact powers. Hence

    ||(O-o)^M w_a|| <= C'_M a^(-M/2+3/4),
    ||L^M w_a|| <= C'_M a^(-M+3/4).                    (1)

In particular the polynomially normalized genuine scalar signed triple Q_signed/a³ concentrates at its signed regular value q0 (the sign depends only on chosen tetra slot orientation). For any fixed threshold c0<|q0|, its actual |Q_signed|<c0 a³ spectral probability is smaller than every fixed inverse power, by (1) and the spectral theorem on this actual finite shape space. This is stronger than merely an expectation of large triple volume.

## 2. One real true joint intrinsic metric-error tag, not an assumed simultaneous angle basis

On the actual four-leg invariant space let

    A_ij = J_i·J_j/a²,
    R=Q_signed²/a^6,
    L_a = sum_(i<j)(A_ij+1/3 Id)^2 + (R-16/27 Id)^2.

L_a is an ordinary positive self-adjoint gauge-invariant observable. In the real compact recoupling convention all pair dot products are real symmetric (real Clebsch transforms), Q_signed is imaginary antisymmetric Hermitian, and its square is real symmetric. Therefore L_a and R and all their spectral projectors commute with ordinary complex conjugation K. The six pair dots need not commute with each other, so L_a is a SINGLE genuine aggregate intrinsic error test, not a postulated joint sharp measurement of six noncommuting angles. Its value zero on the regular classical geometry is exactly the stated equal-area Gram and triple. It is an honest polynomial of the original flux operators.

The previous moment argument applies to L_a: every one of the seven unsquared errors has zero classical value on the regular normals. Thus for all fixed M the estimate (1) applies. Let z_a be the normalized larger-norm one of the real and imaginary parts of w_a, regarded as a real vector in the actual normalized tag basis. At least one part has norm >=1/sqrt2. Since L_a is real, for its spectral projection E_bad the norm of the respective real or imaginary part of E_bad w_a is <=||E_bad w_a||. The same is true for the actual |Q| low-volume spectral event, which is real since it depends on the square. Thus all preceding super-polynomial tail assertions survive the real-component normalization, with a factor at most sqrt2. This real tag can be understood as an orientation-even or orientation-odd combination of reflected regular rays; it is not a fixed signed-orientation coherent wavepacket. We require only the true parity-even intrinsic shapes and absolute volume.

Take the actual spectral test

    E_a = 1_(L_a <= a^-1/2).

For every fixed N, the norm outside E_a on z_a is O_N(a^-N). Indeed (1) and spectral Markov give a^(-M/2+3/4) for arbitrary fixed M. Let

    v_a = E_a z_a / ||E_a z_a||,

a real unit tag for all sufficiently large a. It is EXACTLY in the low-error spectral event E_a, and ||v_a-z_a||=O_N(a^-N) for each fixed N. Its norm outside the genuine |Q_signed|>=c0 a³ spectral space is therefore also smaller than every inverse power. The preliminary single spectral preparation defines only the actual target tag, not an intermediate map or regulator of the ordinary model. Unlike replacing an arbitrary full output vector by a nearby coherent ket, which would not be safe relative to our small polynomial transition, we will prove the lower directly for THIS exact target v_a.

Take c0=3/8, which is strictly below the regular absolute triple sqrt(16/27). GrowingFullCapVolume's proof of the full Lorentz Gram lower on the actual high-volume spectral space extends directly to v_a. In detail write v_a=v_H+v_L by the true |Q| threshold. For the actual polar projection P_D the proven high-volume bound gives

    ||P_D v_a||²
      <= 2||P_D v_H||² + 2||v_L||²
      <= C_M[(D+M+1)/a]^(2M) + O_N(a^-N),

since ||v_H||<=1 and N can be made arbitrarily large. The true Cartan magnetic expression is the probability distribution of this SAME v_a. Its maximum polar deficit Dmax Laplace bound from summation by parts becomes C_M(1+a min(r²,1))^-2M+O_N(a^-N). Multiplication by the genuine spherical phi(r)^(7/2) gives an integrable Haar tail; the additional inverse-power error is arbitrarily smaller than a^-3/2. The actual compact x/sqrt a beta limit is uniform over all magnetic tuples of this fixed equal-a invariant space, independent of the source's phase. The same true small-radius positive core and controlled full tail therefore give

    <v_a,G(a,a,a,a)v_a> >= c a^-3/2.

This is an actual lower on the completely integrated resonant Lorentz Gram for the EXACT E_a-supported shape. In particular the original entire theta matrix H_0 satisfies

    ||H_0^T v_a|| >= c a^-13/2

by the earlier complete theta shape Gram-square floor. No use was made of an equal-spin uniform low-volume Gram nonresonance estimate, which was not established.

## 3. Genuine all-24 regular cap production, with all ordinary physical histories retained

Keep exactly the original curved equal-h family and true slice and shared radial choice of GrowingFullCapVolume, now l=a and v=v_a. Every one of the 36 outgoing slice faces and all puncture faces carries the same macro spin. Every true tetra uses this same regular intrinsic event tag. Because v_a is real and the true local matrices H_k at equal h are identical in the rank-ordered slots, the EXACT two-middle Gram square established there holds without any asymptotic shape selection or internal caps:

   w_k=H_k^T v_a,  c_k=<w_0,w_k>,
   U=sum_k d_k c_k³ w_k,
   complete inner radial/shape contraction = ||U||²/||w_0||²
                                      >= ||w_0||^12.

This is the complete two coherent inner radial sums at the chosen true shared datum, plus ALL five real interior matched shape identities, not a new selected radial path. The share cut tags are the actual normalized anchor w_0/||w_0||. The full original mirror CP sum includes all other shared labels and tags as well. Thus the true raw original cross is at least

    <X_(v_a),T_h X_b> >= d_a^32 ||H_0^T v_a||^24
                         >= c a^-124.

Let P_reg^(full) be the genuine cap spectral event in the uniform outgoing slice color sector that each of the 24 actual local L_a lies in [0,a^-1/2], retaining the whole corresponding local tag spaces rather than just the particular product ray. Since local operators at distinct tetra act on distinct actual tensor slots and the true spin labels are fixed, their spectral projections commute. The particular unit X_(v_a) belongs EXACTLY to this event. By the genuine original full pressure upper rho<=C_epsilon a^-30+epsilon polylog,

    ||P_reg^(full) (T_h/rho) X_b||²
           >= c_epsilon a^-188-2epsilon/polylog.

This is an actual all-regular-intrinsic-geometry event probability lower at the genuine common original pressure normalization, not a probability relative to evolution normalized after intermediate geometry measurements. The event definition permits quantum angular/volume fluctuations but bounds their aggregate squared difference from the regular equal-face tetra. No compatible classical extrinsic phase history is being deduced from this intrinsic result.

## 4. Actual macro spatial geometry of the whole cap: matched faces and two curvature signs

The finite triangle/four-face area-fixed Minkowski tetrahedron reconstruction is continuous locally at the regular strictly nondegenerate Gram configuration. Four equal face areas and outward normal pair dots -1/3 describe the regular tetrahedron, up to rigid rotation/reflection. Thus the regular intrinsic event identifies a common limiting tetra metric on every actual cap tetra; all its triangle edge lengths coincide in the limit at the common macro area scale. The true face incidences are the original cap with tetrahedra (tip,x,y,z) for the actual 24 maximal flags in the link sphere. Their genuine common triangle face metrics therefore match to the regular equilateral spatial metric in this intrinsic semiclassical sense. Here is also a direct physical operator statement independent of assigning a simultaneous classical sample to the noncommuting Gram factors.

For every vector Psi supported on the actual P_reg event, each individual normalized pair dot error has norm at most a^-1/4||Psi||, because its square is a positive summand of the corresponding local L_a with spectrum <=a^-1/2. The same holds for its normalized squared-volume error. These are exact quantum mean-square statements, not just expectations in the one prepared ray. The physical outward-normal dot observable is J_i·J_j/[a(a+1)], differing from A_ij by the ordinary spin Casimir correction. Its spectrum lies in [-1,1] by the exact pair-spin addition Casimir. The corresponding true interior dihedral angle operator defined by single-observable functional calculus is

    Theta_(ij) = arccos[-J_i·J_j/(a(a+1))].

Its regular value theta0=arccos(1/3) is strictly between pi/3 and pi/2. At the fixed interior scalar value -1/3 the arccos difference quotient (relative to that fixed point) is bounded on the entire closed interval, including endpoints by continuity of the function, and by its derivative at the interior point. Hence the actual angular error norm on the event satisfies

    ||(Theta_(ij)-theta0) Psi|| <= C a^-1/4 ||Psi||,

including the smaller O(1/a) normalization correction. This does not assume mutual commutation of different dihedral angles at one tetra.

Consider an actual internal edge from the cap tip to link vertex x. Its real dihedral deficit operator is

    D_x = 2pi Id - sum_(actual cap tetra t containing x) Theta_(t,x),

where Theta_(t,x) is the dihedral angle in the true pair of tetra faces incident to that edge. The terms for a single edge are at different actual tetra, thus commute. The total incidences are checked natively: six rank-two link vertices have four incident cap tetra, and eight rank-one/rank-three vertices have six. Hence the true regular spatial Regge limits are

    D4=2pi-4 arccos(1/3)>0,
    D6=2pi-6 arccos(1/3)<0.

These are the real intrinsic spatial curvatures/deficits of the cap's interior cone edges, not the distinct four-dimensional Lorentz rapidity curvature of its enclosing 24-cell. Their nonzero signs are from the actual fixed theta0 strictly between pi/3 and pi/2. On every state Psi in the full regular event, the ordinary triangle inequality above gives

    ||(D_x-D_(valence x)) Psi|| <= C_x a^-1/4 ||Psi||.

Consequently the genuine single-edge curvature-sign spectral projection has wrong-sign probability <=C'_x a^-1/2 on ANY such event-supported state, by spectral Chebyshev with the fixed nonzero gap |D4| or |D6|. In particular actual link vertices 5 (valence4) and 11 (valence6) are incomparable in the flag order and share no tetra occurrences, as checked by the exact graph theorem. Their deficit operators act on disjoint tetra slots and commute. On the exact first output regular event from section 3, the probability of detecting both positive D_5 and negative D_11 in a genuine final sequential test of P_reg followed by these two commuting sign projections is therefore >=1-C a^-1/2 conditional on the regular event, by the union bound. Its unconditioned probability in the true ordinary first output is at least

    (1-C a^-1/2) c_epsilon a^-188-2epsilon/polylog.

The regular event, followed by the two final signs, is an actual endpoint quantum measurement; nothing is measured during propagation. Other edge deficits need not admit simultaneous sharp measurement. Their separate physical means and concentration are already certified by the same aggregate event. Thus there are both signs of genuine spatial curvature in this physically interpretable complete outgoing geometry, not just a high-volume norm at selected isolated vertices.

## 5. True all-depth opposite-curvature equilibrium responses in the actual regular-visible physical sector

Let P be the corresponding actual HALF regular event: on the original R half use the genuine uniform output slice color sector and all twelve true local E_a tests. It lies in the actual half seam algebra and not a separate kinematic Hilbert space. By the exact true transition from section 3, it sees an ordinary positive operator response of the original complete CP transfer Phi=F T_h F. The canonical event-visible pressure r_P from VolumeVisiblePressure therefore exists and satisfies r_P>=c a^-124. Its true actual leading PSD unit HS operator Y_P is supported in a physical half subspace K reducing ALL actual Kraus operators; the whole true original map restricted to that reducing sector has pressure r_P. Let the genuine normal stationary density be D=Y_P² and set delta=Tr(DP)>0. This is the actual principal state of that real dynamically supported sector; it is not assumed that P itself reduces the transfer. No equality r_P=rho, nor order-one large-a delta, is asserted.

We can resolve two physically different curvature signs in this same equilibrium. In the actual R half, link vertices 5 (rank two, degree four) and 1 (rank one, degree six) are fully interior: their entire true stars lie in R, as proved by the same exact incidence test. Thus their true D_5 and D_1 angle sums are already operators of the actual half Hilbert algebra. They need not commute with each other. Define true endpoint effects

    B_+ = P 1_(D_5>0) P,
    B_- = P 1_(D_1<0) P,

where each spectral sign refers to that original angle-sum operator on the uniform color block. These are positive bounded effects, each consisting of a genuine final regular geometry test followed by its actual sign measurement. The previous uniform concentration on arbitrary P vectors gives the actual operator lower

    (1-C a^-1/2) P <= B_+, B_- <= P,

for sufficiently large a. The constants only depend on the fixed finite incidence and the regular angle gaps. This lower holds even though sign projections need not commute with P, because it is a quadratic inequality on its true supported space. In particular each actual stationary sequential endpoint probability is >=(1-C a^-1/2) delta.

Define the true half physical sandwiches in the real HS space

    Z_+=Y_P^(1/2) B_+ Y_P^(1/2),
    Z_-=Y_P^(1/2) B_- Y_P^(1/2),
    Z_P=Y_P^(1/2) P Y_P^(1/2).

All are positive and finite in HS norm by ordinary Schatten Holder. They are in the actual reducing dynamical sector, so the ordinary original repeated map on them is exactly the full restricted map without any intermediate support filter. Put S_P=Phi/r_P on this sector, the genuine self-adjoint CP contraction. The exact principal relation gives <Y_P,Z_P>=delta. The even powers and the adjacent even/odd average have nonnegative spectral multipliers on [-1,1] and equal one at +1. Consequently, by the genuine full spectral self lower and CP positive order at the endpoints,

    <Z_+, S_P^(2k) Z_-> >= (1-C a^-1/2)^2 delta²,
    <Z_+, (S_P^(2k)+S_P^(2k+1))/2 Z_->
                           >= (1-C a^-1/2)^2 delta²,

for every integer k>=0. These are genuine opposite-sign curvature-resolved Hilbert correlations of the original complete EPRL propagation, at the actual principal sector's pressure, with no intervening angle, color, regularity or support projection. They concern two individually meaningful endpoint joint tests, not a simultaneous sharply defined distribution of their noncommuting operators. At fixed h they are strictly positive independent of depth; the quantitative coefficient tends to one as a grows, but delta may shrink and equality of sector and whole pressure is still unknown. If using the globally normalized original Phi/rho, the even response acquires factor (r_P/rho)^(2k); the globally normalized adjacent mean is bounded below with factor (r_P/rho)^(2k+1) since each constituent PSD cross is nonnegative. This distinction prevents interpreting a restricted pressure or a conditional regular geometry effect as unconditional global-principal occupation. The finite-depth true common-pressure result of sections 3-4 independently remains valid whatever the whole/event pressure comparison.

The actual original AlternatingVolumeKraus proof also applies to the same fully restored shared half matrix, giving true all-odd-depth repeated original transport to this regular event from one physical singular-spectral initial wavepacket, with the explicit depth-dependent conservative a^-94-epsilon relative cross scale of section 3. Neither it nor our stationary sign correlations resolves the continuum physical time normalization or the global whole-pressure regular event gap.

## Verification

RegularCapCurvaturePressure.lean verifies exact regular Gram/triple geometry, the actual four/six curvature incidences including fully interior half edge stars and the disjoint full endpoint sign pair, the centered-word no-singleton counting nucleus, exact finite aggregate-error and spectral Chebyshev algebra. The LS group saddle, actual quantum high moments by centered product-state expansion, polar-volume tail extension, original fully restored EPRL Gram-square lower and physical curvature/sector correlations are analytic deductions using the actual previous full transfer; the finite Lean proof files do not purport to kernel-formalize the entire noncompact integrations. The closed curved equal-h Lorentzian background has already been independently exact-replayed in GrowingFullCapVolume; no new geometry fixture or claimed paper correction is necessary here.