[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Whole 24-tetrahedron nonzero quantum-volume cap, same-pressure-scale positive production by the original EPRL transfer

This gives a new constructive whole-cap geometry result on the SAME actual matched comparable growing h and original pointwise-mirror full Lorentzian EPRL band. The target has four NONZERO face spins at EVERY one of its 24 tetrahedra, and each target tag is an exact nonzero quantum-volume spectral state at intrinsic triple-flux scale J (volume scale sqrt J). We prove its original full positive transition from the bivalent incident cap is at least c J^-48, the same exponent as the genuine bivalent self pressure comparator. Importantly, the actual two nonshared radial sums in each half are NOT forced or individually selected; their complete coherent sum is shown to have a nonzero asymptotic using the true noncompact high-triangle matrix-element limit and an exact compact parity property. This is a whole-cap nonzero quantum-volume state and complete ordinary propagation, not a new truncated spin foam. Its two large and two fixed small face spins per tetra are nonuniform and do NOT define a macroscopically regular classical nondegenerate metric with volume J^(3/2).

## 1. Genuine full-cap color/tag configuration and true half routing

Keep the actual h of pointwise-mirror family already constructed, with equal matching spin a_e at each of the twelve physical rank-one/rank-three matched slice edges, all integer rounded and comparable to J. As usual the incoming X_b has m_e=a_e on the matched edges and zero on all unmatched. Define the target X_all with n_e=a_e on the same matched edges, but NOW n_e=1 on EVERY one of the other 24 real unmatched slice edges. Each true cap tetra has spin labels (a,a,1,1). Use the ordinary four-valent gauge invariant coupling basis I_s, s=0,1,2 of its two high equal spins and two fixed spin-one legs. At EVERY one of the 24 target tetra choose its actual normalized s=1 tag and the reflected conjugates in the mirror half. This is a legitimate unit mirrored positive HS pure half state. There are no zero slice areas on the target.

The actual pointwise mirror seam contains rank-two vertices 3,12 and extreme vertices 4,7,8,11. Choose the actual shared radial datum

    r_3=r_12=0,  r_4=r_7=r_8=r_11=1.

At each actual unmatched side tetra the input slice m=0, outgoing spin n=1. Its compact invariant is the unique trivalent of (1,r_x,r_y) if allowed. The two true half-interior extreme radial vertices are 1,13. Their respective unmatched edges (1,3) and (12,13) tie them to the fixed zero middle radial, hence force r_1=r_13=1 exactly. Thus EVERY extreme radial in this half is now 1. The remaining real interior middle vertices are 5,9. Each has four actual adjacent cells/edges to extreme radials 1, so their allowable complete values are independently

    r_5=k5 in {0,1,2},       r_9=k9 in {0,1,2}.

These finite trivalent fusion ranges follow exactly from (1,1,k) and integer parity. No radial beyond these values is admissible at this selected true shared datum; all nine combinations are allowed. Neither of these two inner radials is measured/selected in the following. The actual half contains two flags at middle3, two at middle12, and FOUR at each interior middle5 and9; every real flag has exactly one matched and two unmatched sides. All these true link incidence and side triangles are checked in FullCapQuantumVolume.lean and its exact replay.

At every local vertex the labels in the real A,B,C,D,E roles are:

    AB=AC=BC=a (three high equal labels),
    AD=AE=0,
    BD=BE=CD=CE=1,
    DE=k_y (0,1,2).

Here A is the bivalent input cap, B the target four-valent, C its actual matched side, and D,E the real unmatched side tetrahedra, each with unique trivalent tag (1,1,k_y,0). The actual C invariant space is the same four-valent (a,a,1,1) as B. Denote by H_{s,t}(a,k) its exact ordinary integrated local scalar with target tag s and matched side tag t.

## 2. A real compact parity eliminates every unwanted matching shape sum

The four true high-spin labels and low attachments just listed are exactly symmetric under the local exchange D↔E: all edges to A,B,C remain equal, DE is unchanged, and the normalized D/E trivalent tag has the same labels with the role order transported. The ordinary integrated vertex is invariant under this exchange after its actual wedge/compact tensor reorientation. Indeed reversing the DE wedge costs epsilon_k=(-1)^(2k)=+1 (k integer), and all other relevant reversed integer wedges likewise sign +1; any ordering sign on the two IDENTICAL D/E trivalent tags is duplicated. B and C exchange their two low spin-one legs. In their actual coupled s,t invariant basis the low-pair swap eigenvalues are respectively (-1)^(2-s)=(-1)^s and (-1)^t. Thus the true full local matrix satisfies

    H_{s,t}(a,k) = (-1)^(s+t) H_{s,t}(a,k).

This is exact for the entire noncompact integrated vertex, not a saddle assumption or deletion of shape components. For target s=1 only the odd t=1 channel is allowed, since the genuine tag dimension is exactly three. Therefore EVERY internal matched side shape sum has just this actual surviving component, and on the two actual cut matched edges we choose the common tag t=1 in the shared datum. Define H(a,k)=H_{1,1}(a,k), with the actual role-identification and consistently normalized real tags. For k=0 the vacuum DE and bivalent D/E give the ordinary positive whole theta Q(a,1,1;a) evaluated on the s=1 tag (up to the fixed vertex phase). The prior FixedSmallVolumeReturn result gives H(a,0)>=c d_a^-5/2 in its actual positive theta pairing convention. All appearances can use this convention; any fixed a-dependent external role phase is common to all k and may instead be removed by taking ratios H(a,k)/H(a,0).

It remains to prove the complete actual radial-sum noncancellation. We need the fixed-k high-spin limit of the three H(a,k), not an assumption that every local signed scalar is positive.

## 3. Genuine high triangle with rank-one insertions: compact CP1 limit

Here and below gamma is any fixed finite real Immirzi. In a local cell fix the low trivalent D at o. Write y for E normal and x_1,x_2,x_3 for the normals of A,B,C. The high-a edges form a triangle. With actual invariant duals directing this high cycle, its A bivalent tensor is Id/sqrt(d_a). The high pair spin-one tensor at B or C, including its singlet coupling to the low spin-one pair, is a normalized generator component J_mu/sqrt(d_a a(a+1)), with the usual spherical-component phase. This follows directly from the rank-one tensor normalization Tr(J_z²)=d_a a(a+1)/3 and the compact spin-one singlet factor 1/sqrt 3. The low tensor parts are the actual finite coupled spin-one magnetic vectors. Depending on oriented slots a generator component may be transposed/dualized; this is a fixed signed/conjugate component of the same vector tensor. All high a are integers, the chosen cycle orientation's skew signs are +1. Thus the physical high part of each fixed low magnetic component is exactly a triangle trace of three actual smeared minimum-K projectors with insertions

    L_A=Id,  L_B,L_C=J_component/sqrt(a(a+1)),

times the factor d_a^-3/2. The low magnetic indices (including the fixed k<=2) are finite; their coefficient functions in the normal variables are independent of high a. Their phases are included in the actual vertex convention.

We state the required analytic limit for compact spectator weights f,g,h on H³ smooth in a positive-boost chart. Let M_f^L=∫f(x) E_x L E_x^dagger dx for L=Id or one of these bounded normalized rank-one components. In the true Hopf CP1 kernel coordinate z,w, H=XX^dagger, a_z=z^dagger H z, u_z=X^dagger z/||X^dagger z||, and n=2a, the physical inserted coherent kernel is, with the common norm denominators and principal representation phase,

    d_a (a_z a_w)^-1 exp[i gamma a log(a_w/a_z)]
       * (u_z^dagger u_w)^n                     for Id,
    d_a (a_z a_w)^-1 exp[i gamma a log(a_w/a_z)]
       * (a/sqrt(a(a+1))) (u_z^dagger sigma_mu u_w)
                           (u_z^dagger u_w)^(n-1)           for J_mu/sqrt A.

The second is the exact symmetric tensor spin generator insertion: one of the 2a fundamental spin factors is replaced by sigma_mu/2. Spherical/dual components are fixed combinations of the same formula, and changing local constant unit conventions only changes corresponding low coefficients. There is NO division by a possibly zero mixed spinor overlap.

The same genuine two-ray stabilizer rotation of vacuum-triangle-tail.md keeps a_z,a_w and the principal boost phase invariant, and rotates the normalized mixed Gram by e^(+/-i theta). Its divergence-free Haar derivative acts on the high power with n (Id) or n-1, and differentiations in its Lie field on a fixed compact support cost O_k(s^-k), s=|det(z,w)|. The smooth additional spinor matrix factor for the insertion has the same bounded derivative cost: unit spinors and the positive square-root frame on a fixed compact H chart are smooth, their norm denominators bounded below. Integrate by parts in that true Lie field before absolute values, combining with the raw coefficient bound at s near zero; for growing a the resulting compact kernel bound is

    |K_f^L(z,w)| <= C_(f,k) d_a (1+n s)^-k.

This is precisely the genuine localization width of the old projector kernel, now with a finite-rank tensor insertion, not an independent coherent-state assumption. At nearby rays z(t/n),z(v/n) the high power n-1 has the same limit as n: the extra Gram factor tends to one, a/sqrt A tends to one, and its extra spinor matrix tends to the smooth direction symbol xi_L(H,z)=u_z^dagger sigma_mu u_z (or 1 for Id). Therefore the previous true compact local Fourier kernel limit becomes

    d_a^-1 K_f^L(z(t/n),z(v/n)) -> k_(f,L)(z,v-t),
    k_(f,L)(z,t)=∫dH f(H) a^-2 xi_L(H,z) exp{i[Im(t b)+gamma Re(t b)]},

with the same a=z^dagger H z and b=z^dagger H u/a in the local orthogonal spinor frame. Conjugation conventions cause corresponding fixed sign changes of the phase or generator symbol, covered by the low coefficients. For compact support weights these ordinary horizontal Fourier functions are smooth with the established uniform local-tail domination.

Apply the actual cyclic trace formula to three such kernels. Exactly as in vacuum-triangle-asymptotic.md, the two true near-ray Schur decays dominate the two rescaled ray variables, while the middle kernel has its raw compact bound. The complement of the affine disk gives vanishing row tails. Thus d_a Tr(M_f^L M_g^M M_h^N) converges to a finite triple Fourier/geodesic integral. Equivalently the old two Fourier inversions integrate the three actual vertical line symbols X_(f,L)(z,b)=∫ f(H(z;a,b)) xi_L(H,z) da/a (where the smooth xi_L follows the actual local frame). The key assertion needed here is existence of this actual finite limit with its FIXED conventions, not a claim that each inserted limiting trace is positive.

## 4. Restoring ALL noncompact high/low normals without an uncontrolled new tail

For fixed low y, the actual finite low magnetic coefficient expansion yields scalar weights f_A,f_B,f_C on high normal positions. The A factors are the two genuine vacuum phi links to D and E; B,C each carry two genuine fixed-spin-one compressed matrix coefficients to D and E, together with fixed finite low Clebsch coefficients. The D-E coefficient is a fixed spin k compression. Thus

    |f_i(x)| <= C w_y(x),  w_y(x)=phi(d(o,x)) phi(d(y,x)),
    |low D-E coefficient| <= C phi(d(o,y)).

These are smooth on bounded normal charts; all low magnetic multiplicities are finite and independent of high a. Compact high/low truncations are therefore within the preceding exact compact analysis.

To justify the limit of the full original noncompact amplitude, partition the three high normals into the usual fixed-radius smooth cells with centers i,j,k and positive partition weights chi_i. Put m_i=sup_cell w_y and the genuine positive cell projector S_i=∫ chi_i m_i P_x dx. For a cell with scalar complex weight and normalized rank-one insertion, the integrated M_i factors as R_i C_i R_i^dagger, where

    R_i : L²(cell, V_a) -> carrier, g -> ∫ sqrt(chi_i m_i) E_x g(x) dx

and C_i is multiplication by f_i/m_i times the bounded generator insertion (or identity), with uniform op bound. This is an ordinary exact operator factorization. It avoids needing a uniform inserted-kernel derivative estimate across escaping cells. The previous true positive projector estimate gives ||S_i||op<=C m_i/d_a for each translated cell. The true compressed spin HS envelope also gives

    ||R_i^dagger R_j||HS² = Tr(S_i S_j)
                     <= C m_i m_j phi(r_ij)^2,

because the possible r^-2 coincident singularity integrates on these fixed three-dimensional cells and phi is comparable at separated cell centers. And ||R_i^dagger R_j||op<=C sqrt(m_i m_j)/d_a. In the cyclic trace of three M_i, apply Schatten Holder with two adjacent R_i^dagger R_j in HS and the third in op, leaving all bounded C_i factors. Take the geometric mean over the three choices. This proves the SAME sharp absolute domination used for the genuine bare high triangle:

    d_a |Tr(M_i M_j M_k)|
        <= C m_i m_j m_k product_(triangle) phi(r_ij)^(2/3).

After the genuine low D-E factor phi(d(o,y)), this is precisely the previous integrable five-normal weighted graph, with weight 2/3 on the three high triangle edges, one on six high-to-low links and one on the low-low edge. Every nonempty proper cut has weight >2 (excluding the root D, a subset with a high vertices and b=0,1 low E gives (2/3)a(3-a)+a(2-b)+b(3-a)+b; its minimum positive value is 10/3). The earlier actual H³ approximate finite-tree shell count and volume growth hence give absolutely summable cell bounds and integrable low y. This works without assuming summability of individual m_i supers alone, and includes escaping clusters and coincidences. There is no use of a particular finite boost region as an amplitude lower.

Apply dominated convergence to the compact inserted triangle limit on the whole original local coefficient, including the finite low magnetic sums and y integral. With its exact high normalization d_a^-3/2 and the high trace scale d_a^-1, this proves for each fixed k=0,1,2

    d_a^(5/2) H(a,k) -> C_k

in the consistently chosen local tensor/phase convention. These constants are finite and real by the actual spin-real tag convention. Equivalently the ratio H(a,k)/H(a,0) tends to the real finite h_k=C_k/C_0; this version eliminates any shared fixed external sign convention. Since k=0 is the actual positive theta shape matrix element with prior same-scale strict lower, C_0 is nonzero (choose its positive convention). Thus h_0=1. No sign or nonzero claim about h_1,h_2 is needed. These are true local asymptotics of the same physical noncompact vertices, not a constant-radial ansatz or a compact BF replacement.

## 5. Entire internal finite radial sum has positive leading and gives J^-48 production

At our actual shared cut datum all matched side tags are now uniquely t=1 by the established parity and the chosen cut tag. The half amplitude after real side identities is, up to its genuine half exterior/radial weights and overall fixed phase, the complete finite sum

    prod_(t:y=3,12) H(a_t,0)
       * [sum_(k=0)^2 d_k prod_(t:y=5) H(a_t,k)]
       * [sum_(k=0)^2 d_k prod_(t:y=9) H(a_t,k)].

This is the true half graph incidence: each interior middle appears in exactly four real cells, there is no remaining coupling between k5,k9 after the real shape identity contractions, and the other four flags use the fixed boundary zeros. Normalize each actual local factor by its H(a_t,0); every growing a_t has its own genuine ratio but tends to the same h_k for that fixed k and uniform integer comparable family. Each middle sum's normalized leading value is therefore

    sum_(k=0)^2 d_k h_k^4 >= 1,

even if its two nonzero-k constants are signed or zero. All integer wedge orientations and physical common-side identities leave no k-dependent overall sign (the old actual orientation audit covers arbitrary radial integer labels here). The reflected partner supplies the conjugate half. Consequently the absolute value of this actual COMPLETELY summed half amplitude is bounded from below, for sufficiently large J, by a fixed positive multiple of the product of its twelve H(a_t,0) magnitudes and its fixed actual weights.

It follows at this chosen legitimate SHARED datum of the full pointwise CP transfer that the mirrored original cross amplitude from X_b to X_all is at least

    c J^(12-24*5/2)=c J^-48.

Here all twelve original matching face weights contribute J^12 globally, the fixed spin-one decoration's 24 new outgoing face weights contribute only constant factors, and all seam/finitely many radial weights have been retained in the actual sums. Other shared histories still enter the full sum of squared half amplitudes. We emphatically did NOT select k5=k9=0 inside one coherent Kraus word; the true full internal finite sum was established nonzero by its actual asymptotic. The fixed seam sign F matches the source and target because the relevant matched seam spins are unchanged. Thus the same lower holds for the ordinary original physical T_h scalar. The true whole pressure upper J^-30+epsilon implies normalized cross >=c_epsilon J^-18-epsilon/polylog J.

## 6. Exact all-tetra quantum volume property and genuine event/sector consequences

The four-valent tag I_s has high and low total pair spin s. Swapping the two fixed spin-one low legs has parity (-1)^s. The genuine gauge-invariant signed triple Q_signed=J_high dot(J_low1 cross J_low2) changes sign under this low-leg swap. Thus Q_signed interchanges even and odd tag subspaces, and Q_signed² preserves them. The odd subspace is EXACTLY one dimensional (s=1). The prior FixedSmallVolumeReturn calculation proved ||Q_signed I_0||²=2a(a+1)/3 at the genuine s=0 double singlet, and Q_signed I_0 lies wholly in s=1 by this parity. Self-adjointness then gives ||Q_signed I_1||²>=2a(a+1)/3. Since Q_signed² on that one-dimensional odd space is a scalar, I_1 is an exact eigenstate of |Q_signed| with eigenvalue >=sqrt(2a(a+1)/3), of order J. This proves the EXACT real local volume spectral property of EVERY tetra of the chosen X_all; we neither invoke a classical vector closure for its small legs nor only an average nonzero volume.

Define the true physical final cap event P_all requiring all 24 actual tetra triple magnitudes >=c J (c fixed below their actual minimum asymptotic ratio). Operators of distinct tetra tags commute on the ordinary cap, and the target X_all is EXACTLY in this event. Therefore the ordinary entire unmeasured first output from X_b has genuine whole-cap nonzero quantum-volume weight

    ||P_all S X_b||² >= |<X_all,S X_b>|²
                     >= c_epsilon J^-36-2epsilon/polylog J.

Each local intrinsic quantum volume proxy is order sqrt J, not the order J^(3/2) from a uniformly macroscopically nondegenerate closed four-face geometry. All physical punctures and the matching slice areas are macro, the remaining target faces quantum spin one. Thus the geometry is genuinely nonzero-volume at every original tetra in the exact quantum sense, but macroscopically highly anisotropic, with no asserted smooth full Regge metric convergence.

The previous actual VolumeVisiblePressure construction can now be applied to the true corresponding HALF event that EVERY one of the twelve actual half tetra has this nonzero quantum triple threshold. Its pure physical source v_all lies exactly in that event, and its positive overlap from X_b above is nonzero at the same raw J^-48 pressure comparison. Consequently its canonical event-visible pressure r_all>=c J^-48, its actual full-operator leading PSD Y_all has strictly positive simultaneous volume weight at all true half tetra, and the support of Y_all is a genuine reducing physical sector with full restricted pressure r_all. The corresponding true mirrored eigenvector has positive joint event weight on all 24 volume thresholds by the same actual HS sandwich argument. This is a constructive whole-cap quantum-volume principal sector of the ORIGINAL dynamics, not replacement by a diagonal projected volume-only map. Equality with the whole original rho and an order-one joint large-J global principal weight remain open.

The previous true alternating Kraus construction also applies directly to the shared datum proved nonzero here (now its A includes the two complete coherently summed internal middle radial variables). It gives an actual engineered incoming half wavepacket with positive whole-cap volume event at every odd physical normalized depth, amplitude floor (|z0|²/(8rho))^depth with |z0|²>=cJ^-48, and eventual odd-depth strict positives from the unchanged actual bivalent input at fixed h. All these statements concern the full true cap observable and actual ordinary complete powers. No claim of uniform order-one propagation at joint large J and large depth or full-classical nondegenerate dynamics is made.

## Verification

FullCapQuantumVolume.lean verifies the exact half graph, real middle/radial alternatives and the odd invariant squared-flux algebra nucleus in stock Lean. full-cap-quantum-volume-replay.py verifies independent triangle ranges for all nine genuine interior radial choices. The exact parity selection, CP1 generator-insertion limit, absolute noncompact weighted-tree domination, full radial-sum asymptotic, and actual volume operator spectral property are detailed analytic arguments using the existing original proven harmonic/edge bounds. These are not claimed to have been entirely formalized by the finite graph and algebra certificates alone.
