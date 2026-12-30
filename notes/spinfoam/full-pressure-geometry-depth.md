[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual leading geometric phase and all-depth response of the complete matched/reflected EPRL transfer

Use the ordinary fixed-h source-free 24-flag band, its true pointwise mirror half-algebra and the newly proved exact full pressure in mixed-side-full-pressure.md. This is no longer a small-source/finite-window diagnostic. With the compatible charged cap identification on stable low-label sectors the actual normalized self-adjoint contraction S_J=Phi_J/rho_J tends in full operator norm to S_\infty=\widehat T/p_off, compact CP of norm one on the complete charged cofinal half-HS space. Write epsilon_J for a vanishing positive error bound on this norm difference, including its actual inverse-power/polylog rate from the previous uniform exterior tail and positive-power matching comparison. No uniqueness of either principal eigenspace or microscopic proper-time interpretation is assumed.

## 1. Whole positive principal states, true stationary density and uniform fractional tightness

For every J choose ANY actual full positive unit principal HS vector Y_J (positive as an operator in the exact reflected half algebra), S_J Y_J=Y_J. Its ordinary half equilibrium density is D_J=Y_J^2 of unit trace, exactly as in pointwise-mirror-full-transfer.md. If low half-projection U_{J,K} keeps all actual ordinary dimensions <=K, with all compatible matched offsets and shape tags, its cap projection is the true low-low compression P_{J,K}(X)=U_{J,K}XU_{J,K}. It is not a reflection-equality subspace. Its complement includes all mixed and high-half blocks.

Uniformly for every Y_J and every K in the stable growing low range,
\[
   ||(1-P_{J,K})Y_J||_2
      \le ||(1-P_{J,K}) S_J||
      \le C_\delta K^{-1/10+\delta}+\epsilon_J
      \tag{2}
\]
by the actual cofinal compact tail and full operator norm comparison. The same bound holds for (1-P)S_J^d for EVERY integer d>=1 by contraction. Larger K use instead the genuine new arbitrary-input normalized shell tail from mixed-side-full-pressure.md:
\[
        ||(1-P_{J,K}) S_J||
          \le C_\zeta J^\zeta(1+\log(2+J+K))^B K^{-c}
          \tag{3}
\]
for some fixed c>0 and arbitrarily small positive zeta, with c possibly decreased by the logarithmic shell sum. This includes K beyond J and every radial configuration, not just a bound conditional on positive incoming colors. For the actual half event {\mathcal L>K}, where \mathcal L is the largest of the half ordinary dimensions, its stationary probability is ||P_{\mathcal L>K} Y_J||_2²; this left multiplication annihilates the low-low block, so the same squared bounds apply to the original half stationary density.

These two estimates imply more than tightness in probability. For some fixed p>0, uniformly in J and the choice of principal state,
\[
                 \operatorname{Tr}(D_J\mathcal L^p)\le C_p .
                 \tag{4}
\]
Proof by dyadic tails: for K=2^k below J^lambda in (2) write a=1/10-delta>0 and epsilon_J<=C J^-eta up to logs with eta>0 (decrease eta if needed). The low terms are bounded by the convergent series of 2^{(p-2a)k} and by C J^{lambda p-2 eta}. The high terms from (3) are bounded by C J^{2 zeta+lambda(p-2c)} times fixed log factors. Choose 0<p<2a and lambda p<2 eta and p<2c, then zeta small enough for the last exponent strictly negative. This proves (4) for at least one positive fractional p; no first moment or arbitrary high moment is asserted. Exactly the same tail argument applies to the squared Hilbert output amplitude of any unit initial state under any d>=1, as a sub-probability norm if that nonunitary output is not renormalized.

For subsequential principal limits we use compactness, not a simple-eigenvalue hypothesis. Under the actual charge-label stable embedding, ||S_\infty Y_J -Y_J||_2<=epsilon_J. Since S_\infty is compact and the Y_J are bounded, any sequence has a norm-convergent subsequence to a unit positive principal Y_\infty of S_\infty. Its half vectorization is the same original reflected algebra (label, multiplicity and low seam phases use the consistent charge embedding), so its ordinary density is D_\infty=Y_\infty². Schatten Holder implies
\[
             ||D_J-D_\infty||_1\le2||Y_J-Y_\infty||_2\to0 .
\]
If one uses only the stable truncated identification of the two complete spaces instead, first truncate both Y's on the genuine low-low half projections using (2) and the norm tail, and then make the same conclusion after extending by zero; the limits are independent of the identification of the vanishing exterior complement. In particular the leading physical states themselves, not merely their eigenvalues, have tight charged ordinary data. All possible limiting states lie in the finite-dimensional actual positive principal eigenspace; they are not assumed identical.

## 2. True physical area, flux Gram and macro-volume degeneration

At one actual half-cap tetrahedron let a=h_t be its fixed positive high spin (rather than dimension), b=a+sigma its nominal matched spin, and j,k its two actual ordinary spins. In the project conventions a/J->c_t>0. Compact Gauss implies |b-a|<=j+k, so ordinary tightness makes b/J->c_t. The dimensionless usual area of each leg is sqrt(j(j+1)), with the project standard common physical area factor if desired. On each fixed-low block both high areas divided by J converge to c_t; the two ordinary areas divided by J vanish. Their actual half probability, and even the positive fractional moments justified by (4), obey these conclusions in every leading state. In particular the area of each ordinary leg divided by J has p-th moment O(J^-p), possibly with p decreased.

For the true compact flux generators J_a,J_b,J_j,J_k define the ordinary invariant Gram operators D_uv=J_u dot J_v. On fixed j,k,sigma blocks the high-pair total compact rank s equals the low-pair coupled rank, bounded by j+k. Therefore D_ab=(s(s+1)-a(a+1)-b(b+1))/2 and D_ab/J² -> -c_t². The two high one-leg norms divided by J² converge to c_t²; all other pair dots vanish in that normalization by the elementary compact generator bounds. This gives the actual dimensionless normalized flux Gram matrix a rank-one limit (two equal antiparallel macroscopic fluxes and two vanishing ordinary scaled fluxes). The bounded block readouts converge jointly to this scalar matrix even though before the limit different flux pair operators need not commute. It is a statement about the true spin-network flux observables, not a choice of classical normals.

There is also a controlled macro squared-cross statement. For the pair (a,b) set A=a(a+1), B=b(b+1), S=s(s+1). By the existing exact quantum identity C_ab=AB-D_ab²-D_ab,
\[
       4C_{ab}=-(A-B)^2+2(S+1)(A+B)-S^2-2S
                    \le 2(S+1)(A+B).                         \tag{5}
\]
Any high-ordinary pair cross square is bounded by C J² (1+\mathcal L)^2 on tight blocks; so is the high-high cross by (5). Ordinary-ordinary cross is bounded on each fixed low block. Thus every classical normalized squared cross C_uv/J^4 tends to zero in the physical principal probability, while the already proved J²-scale **quantum** squared-flux detector of principal-flux-geometry.md is not forced to zero. No mean of C/J^4 without an appropriate moment is inferred merely from probability tightness.

Write the actual signed triple Q=J_a dot (J_j cross J_k). Every different triple in the genuine four-valent Gauss invariant is equal up to sign to this one. To verify replacing a leg by minus the other three, terms with two generators on the SAME leg in the two repeated-leg epsilon contractions cancel by the actual SU(2) commutator (not by incorrectly commuting them). Thus the project AL oriented volume at this four-valent tetra is V_t=\kappa_t sqrt(|Q|), where the already specified fixed orientation and physical units are kept in \kappa_t; if its orientation factor vanishes the conclusion is trivial. In particular its operator bound on ANY color block is
\[
       ||Q|| \le C\, a(1+\mathcal L)^2,\qquad
       V_t/J^{3/2}\ \le C(1+\mathcal L)/J .
       \tag{6}
\]
There is no assumption that the high matched spin is equal to a when applying this bound: the chosen triple contains the fixed h-spin and the two true ordinary legs. The physical dimensionful volume factor is constant at fixed Planck scale and gamma. Equations (4),(6) give an actual positive fractional moment O(J^-p) of V_t/J^{3/2}, uniformly in every principal state. In particular the probability of any nonzero classical nondegenerate volume fraction goes to zero. The rank-one normalized flux Gram and macro-volume collapse are geometric, not merely counting statements. They do not imply vanishing absolute volume, a vanishing high-face area, or a physically smooth GR continuum.

## 3. Exact nontrivial quantum-volume scaling operator on the charged limiting cap

At fixed ordinary j,k and signed high offset sigma=b-a, the genuine four-leg tag basis is coupled ordinary rank s. Let W_{j,k,\sigma} denote the actual low pair magnetic-total-\sigma subspace (basis |j,m;k,\sigma-m>). The existing charged high-pair extremal Clebsch calculation gives the finite tag map
\[
      U_a I=\sqrt{d_{\max(a,b)}}\,\langle a,a;\ b,-b\mid I\rangle ,
\]
with the actual dual phases understood. In stable rank bases U_a takes the rank-s line to the corresponding rotated-free |s,\sigma> low vector times b_s, where b_s→1 and their uniform finite attenuation bound was already proved in charged-high-pair-cofinal-pressure.md. Thus U_a→U, an isometry onto W, on every fixed actual low block, with no missing unequal-offset phase. This *same* cofinal symbol map, not a new identification of volume states, is used here.

Let C_z=(J_j cross J_k)_z acting on the low pair. Evaluate the actual Q/a on the chosen polar high magnetic row. The J_a^z contribution is exactly C_z U_a. The other contribution is the J_a^+ bra from m_a=a-1, coefficient sqrt(2a)/(2a), followed by the appropriate low lowering cross component; J_a^- bra at a is zero. By the exact maximally mixed high one-leg marginal, every conditional low row at any fixed high magnetic m and fixed second high magnetic index has norm <=||I||/sqrt(d_a), uniformly in the normalized superposition. After multiplying by sqrt(d_max) the remaining off-polar term is bounded by C(j+1)(k+1)/sqrt a on this finite block, and vanishes. Hence
\[
               U_a(Q/a) \longrightarrow C_z U
 \quad\Longrightarrow\quad
               Q/a\longrightarrow U^\dagger C_z U               \tag{7}
\]
as genuine finite tag matrices. On fixed low blocks the inverse of U_a is bounded for sufficiently large a, since the exact b_s approach one. This proof uses only the actual extremal conditional map and one-step SU(2) generator; no quantum-to-classical factorization of high magnetic components.

The surviving low operator is
\[
 C_z={i\over2}(J_j^+J_k^- - J_j^-J_k^+).
\]
Its magnetic-total sector is preserved. On the actual allowed interval \(\max(-j,\sigma-k)\le m\le\min(j,\sigma+k)\), the adjacent off-diagonal modulus is
\[
  {1\over2}
       \sqrt{(j-m)(j+m+1)(k+\sigma-m)(k-\sigma+m+1)} .
\]
Every interior link is strictly positive and the endpoint raising/lowering terminates exactly; phases can be conjugated by a diagonal unitary to a real Jacobi matrix with zero diagonal. The eigenvalues are simple by the three-term recurrence (a vector is determined by its first component and the eigenvalue), symmetric under alternate-sign conjugation, and zero occurs exactly when the matrix dimension is odd (its determinant recurrence proves invertibility in even dimension; odd size plus symmetry gives a zero and simplicity makes it unique). For dimension one the entire volume is zero, as for any single magnetic component at extremal charge. In the actual j=k=1,\sigma=0 block both adjacent moduli equal one, so its eigenvalues are 0,±sqrt2. Consequently the canonical finite **quantum** volume limit is
\[
        V_t/\sqrt J \ \longrightarrow\
         \kappa_t \sqrt{c_t}\, |U^\dagger C_z U|^{1/2}              \tag{8}
\]
on every fixed stable label block. Continuous finite-dimensional functional calculus suffices even at zero eigenvalues; none are discarded.

For any bounded continuous function f, the readout f(V_t/sqrt J) has a corresponding bounded block limit f of (8). The same is true for actual bounded ordinary area/colour functions and scaled flux functions, and for finite products of their color-block operators. Along a convergent principal subsequence of §1, their joint bounded readouts converge to the corresponding functionals of D_infty: first restrict to fixed ordinary K, where (7)-(8) are finite matrix convergence, then use the uniform actual trace tightness and trace-norm density convergence. This gives the physical family of limiting stationary quantum-volume laws without presupposing uniqueness of the cofinal principal state or positive volume probability in every one of them.

## 4. Nontrivial quantum geometry despite macro degeneration

The actual independent spin-one decoration proof already gave \(\rho_h\ge(1+\kappa)b_h\) with uniform kappa>0. Therefore every positive principal half state has the previously derived uniform nonbivalent probability >=kappa/[4(1+kappa)]. This true fixed quantum-scale geometry survives in the limiting densities; the bounded nonbivalent area-count detector and J²-scale squared-flux detector of principal-flux-geometry.md remain jointly positive with their established all-even/adjacent-depth lower bounds. It is consistent with (5)-(6): the ordinary legs are tight but need not be zero, so quantum structure exists on a vanishing relative classical scale.

There is now also a uniform full-transfer **quantum-volume production** lower, sharper than the prior implication from a coarse pressure upper. In fixed-small-volume-return.md the actual selected shared reflected Kraus history gave the true full mixing between the bivalent source and the physical spin-one two-tet volume target
\[
                   g_V\ge c J^{-48}
\]
where the target's actual signed triples are >=c'J and its volumes are on sqrt J scale. By the exact whole pressure (1) this gives \(g_V/\rho_J\ge c''>0\). The true single-band event-supported normalized overlap and its squared projected amplitude are thus bounded below uniformly; no intermediate spin/radial measurement was imposed. The target's cofinal tag readout is precisely the nontrivial example of (7)-(8). This proves actual quantum-volume transmission at the leading pressure scale, NOT that every stationary principal state occupies the volume event. A positive local transition alone cannot establish irreducibility or force that stationary quantum volume. Macro-volume events remain suppressed for all principal and all ordinary normalized propagations as next shown.

## 5. Whole unmeasured propagation for every integer depth and the mesoscopic positive projector

Let E_{J,macro} be any actual color or volume output event on at least one specified tetra separated from the above macrodegenerate regime, e.g. ordinary area >=epsilon J or |Q|>=epsilon J³ (or AL V>=epsilon J^{3/2}), with epsilon>0 fixed. By (6), for all large J it annihilates the actual low projection P_{J,J^lambda} for the chosen small lambda<1. Thus from the proved full norm tail and \|S_J\|=1,
\[
 \sup_{d\ge1}\|E_{J,macro}S_J^d\|\to0,\qquad
 \sup_{d\ge1}\|S_J^dE_{J,macro}\|\to0 .
\]
The rate is the same inverse power up to logs; these are genuine unmeasured original powers with all intermediate radials/ordinary labels, not repeated projected dynamics. They hold on arbitrary physical input families, including previously high-input principal competitors. The analogous half-event left multiplication is controlled by the same cap tail, since it vanishes on the low-low half block. Thus no appreciable amplitude carried by a nondegenerate macrogeometry can propagate at the whole pressure in this specified h-family, even in a depth limit growing arbitrarily fast with J. If an already tiny nonunitary output is separately normalized by its own norm, the assertion is about its original suppressed total amplitude, not a conditional probability after that renormalization.

A precise longer-depth statement follows from the **actual compact** limiting S_infty. Let P_infty^+,P_infty^- denote its finite-rank spectral projections at +1 and -1, with a possibly empty negative endpoint. Since a compact self-adjoint operator has only 0 as an accumulation point, there is a fixed g>0 separating the rest of its spectrum from both unit endpoints. Actual S_J=Perron-normalized full transfer satisfies ||S_J-S_infty||<=epsilon_J after the stable identification. For sufficiently large J the corresponding true spectral clusters P_J^\pm around ±1 obey
\[
          ||P_J^\pm-P_\infty^\pm||\le C_g\epsilon_J
\]
by the ordinary resolvent identity on circles of a fixed radius within the gap. Every eigenvalue in a positive cluster differs from +1 by <=epsilon_J, and analogously at the negative cluster; outside both clusters the actual modulus is <=1-g/2 after reducing g.

Define the complete adjacent average \(L_{J,d}=(S_J^{2d}+S_J^{2d+1})/2\). On the positive cluster its scalar multiplier differs from one by at most (2d+1)epsilon_J (elementary telescope for 0<=t<=1). On the negative cluster the multiplier modulus is at most epsilon_J/2 because of its factor (1+t)/2. The rest has modulus <=(1-g/2)^{2d}. This yields
\[
 ||L_{J,d}-P_\infty^+||\le
    C_g\epsilon_J+(2d+1)\epsilon_J+(1-g/2)^{2d}. 
\]
Every sequence of true depths tending to infinity with d epsilon_J->0 therefore converges to the full limiting positive principal projector. This does not require finite-J principal degeneracy to remain exact. At arbitrarily large depths one still has the uniform confinement estimate
\[
 ||(I-P_\infty^+)L_{J,d}||\le
         C_g\epsilon_J+(1-g/2)^{2d},
\]
but no assertion that the positive cluster's internal amplitude fails to split at inverse perturbation scales. All actual powers are CP in the reflection algebra, so the limiting adjacent projector is genuinely positive at every matrix amplification on its physical support.

There are also genuine stationary multi-observable conclusions. For bounded physical half observable F write Z_F=Y_J^{1/2}F Y_J^{1/2}, with the project's true Perron equilibrium sandwich. A macro-event projector P has \(\|Z_P\|_2^2=\operatorname{Tr}(P Y_J P Y_J)\le\operatorname{Tr}(P D_J)\); this vanishes at the controlled rate. Thus all correlations \(\langle Z_F,S_J^d Z_P\rangle\), with ||F||<=1 and arbitrary unmeasured integer depth, vanish uniformly by contraction, and so do correlations of two such macro detectors. This is a statement about the actual stationary physical readouts, not selected geometry evolution.

For bounded cofinal readouts from §3 one can pass to the quantum-geometry correlations along any converging principal subsequence. Indeed HS convergence of positive Y_J implies S4 convergence of Y_J^{1/2}: finite spectral projection of Y_infty controls both-sided S4 tails by ||(I-P)Y_J(I-P)||_2, and on the fixed finite part ordinary continuous square-root op convergence suffices. Strong convergence on finite low blocks plus uniform boundedness of the readouts then gives HS convergence of their sandwiches by Schatten Holder and finite-rank approximation. The true correlations converge at every fixed depth to the corresponding S_infty values, and their adjacent averages at the preceding mesoscopic depths converge to \(\langle Z_F,P_\infty^+ Z_G\rangle\). This is the actual charged quantum stationary dynamics on the pressure scale, with all stated degeneracies and possible limiting principal choices retained.

## Scope

The underlying exact repeated band is a chain of the real interior-edge subintervals joined to the fixed 24-triangle link sphere, as in compact-physical-transfer-arbitrary-interior-depth.md. No insertion of a cap projector, face measurement, or artificial update between layers is used. These results do not automatically apply the same conserved h-family or its per-band normalization to a different growing 4D Freudenthal mesh, nor identify the integer depth with physical proper time or rescue/cancel general continuum GR. A valid comparison to an actual other mesh must show its true regular cuts and face weights and the corresponding external h data; the separate continuum all-spin Freudenthal summability estimate alone does not establish that comparison. Lean checks the finite cleared flux identity and bound, actual magnetic interval and Jacobi ladder positivity, simple adjacent multiplier arithmetic and fractional-moment budget. Representation-theoretic polar limits, compact spectral comparison, physical stationary density and all operator-norm/depth statements are analytic consequences of the independently established original full pressure proof and its stable charged limit.
