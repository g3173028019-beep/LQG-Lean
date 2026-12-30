[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Fixed-four-valence high constituent spin: exact original ALM vacuum solutions with uniformly large positive volume expectation

The previous all-loop theorem for many fundamental old germs showed that positive-volume spectral support need not imply positive large-valence expectation, and in the ordinary analytic fixed-ray graph tower the symmetry-weight escape cannot rescue it. We now change the **state labels and old valence family**, not the operator: use an actual four-valent old node with constituent edge spins (k,k,1/2,1/2), k a large integer or half-integer, with the same original nonsymmetric ALM vacuum constraint [arXiv:1506.00299v1](https://arxiv.org/html/1506.00299v1), fixed fundamental new-loop spin l=1/2, uniform angle integer lambda_IJ=1, fixed nonzero real beta and Lorentz signature. Each of the first two large spins is carried by a single genuine edge, **not** by k-dependent numbers of fundamental strands. We prove there are exact finite root+one-loop physical states whose normalized expected AL volume is bounded above and below by positive constants times sqrt(k). In particular their nonzero-volume probability is uniformly bounded away from zero. This is a genuine positive constituent-spin result, independent of the earlier high-valence suppression. Its own precise limits are nonvanishing relative volume fluctuations and imperfect bare-pair Wilson transmission; it is not a sharp semiclassical GR metric or full duality statement.

## 1. The two genuine fixed-valence graph blocks

Take four noncoplanar tetrahedral old tangent rays with the standard signed AL triple orientations, denoting their old generators A,B,C,D. Let A,B each be an ordinary single spin-k edge and C,D single spin-half edges. The two large-edge total pair is denoted T=A+B and K=k(k+1). The bare C,D pair has spin s=0 or 1. In the ordinary old gauge-invariant intertwiner space H0, the paired A,B spin equals s; for k≥1 there are precisely two channels, s=0 and s=1. The grouped-volume identity previously proved with abstract A,B generators (not requiring fundamental constituents) gives
    Q²=4K I,  V0=v_k I,  v_k=nu [4K]^(1/4)
on H0. The earlier proof Q=4 A·(B×C) on the Gauss invariant, and odd bare-pair exchange of Q, applies unchanged, since it uses only the actual representation and oriented tangent groups. The old graph has genuine valence four and E(v)=choose(4,3) in source IV.10. Its coefficient and the original positive Lorentz averaging coefficient kappa(4) are fixed, independent of k.

Add exactly the published special loop between A,B, spin half. Use X for its dual endpoint at A and S for its ordinary endpoint at B, both ordinary half representations after the invariant epsilon identification. The actual shifted tangent groups are A+X and B+S, each of spin j_A,j_B=k±1/2. The bare C,D are untouched. The full invariant six-germ intertwiner space H1 has dimension six for k≥1: pair A,B total t=0,1,2 and the four small spins C,D,X,S have corresponding multiplicities 2,3,1. In the grouped-spin decomposition, the two equal j_A=j_B blocks have both bare s=0,1, for four dimensions altogether, and the two unequal blocks have only bare s=1, for two dimensions altogether. Let P be the projection onto the equal blocks and Z=I−P. By the same abstract AL spectrum theorem, V1 is exactly the positive scalar v_(k+1/2) or v_(k−1/2) on each equal block, and zero on Z. This volume identification does not say the Lorentzian term preserves either group Casimir, since an old spin-k factor cannot be freely exchanged with a fundamental endpoint. Our previous exact group-permutation proof of L annihilating the unequal blocks must **not** be reused here. The next section controls the genuine angle-last L without that assumption.

Let t_k∈Z be the normalized channel with j_A=k+1/2, j_B=k−1/2, coupled to the bare triplet and total Gauss invariant. Its different group spins make it exactly V=0. It is a genuine graph tensor on the chosen source output loop, not an auxiliary Hamiltonian basis with artificial old-edge restrictions.

## 2. The true six-germ Lorentzian term is asymptotically block-invertible on its positive-volume range

Use the original Eq IV.13
    L1 = c_beta kappa(6) sum_{i≠j} B_inv Y_ij B_inv Theta_ij ,
where B_inv=sqrt(V1^-1) is the source pseudoinverse; c_beta>0 at fixed nonzero beta in Lorentz signature. All sums include the actual six incident germs. Let
    B_k = sqrt(v_k) B_inv = P+O(1/k).
The equality is an operator norm statement: V1 is the explicit scalar v_(k±1/2) on P and zero on Z, and v_(k±1/2)/v_k=1+O(1/k). In particular B_k has exactly range P. This follows from (k±1/2)(k±1/2+1)/[k(k+1)]=1+O(1/k), with a positive scalar fourth root. Set
    Lbar_k = [v_k/(c_beta kappa(6) k)] L1
           = sum_{i≠j} B_k (Y_ij/k) B_k Theta_ij .
We show that its leading term is a uniformly positive Hermitian operator on P, with the P-to-Z input block O(1/k). All individual pair functions and matrix multiplications below are the **source** definitions, including the angle on the far right.

For every pair i,j let D_ij=J_i·J_j. Then Y_ij²=C_i C_j-D_ij²-D_ij, from the exact ordered SU(2) cross-square identity, and Theta_ij=pi+acos(D_ij/sqrt(C_i C_j)) for the fixed lambda=1. Use three classes of pairs:

(a) The actual old large-large pair A,B. In H1 their total bare spin t is 0,1,2 regardless of which grouped-spin block is considered. Put delta=t(t+1)/2∈{0,1,3}. Then D_AB=-K+delta and
    Y_AB²=K(2delta+1)-delta(delta+1).
Hence Y_AB/k is bounded uniformly (and uniformly positive for all sufficiently large k). Moreover Theta_AB=2pi−acos(1−delta/K)=2pi I+O(1/k) in norm. The elementary bound acos(1−x)≤(pi/sqrt(2)) sqrt(x) for x∈[0,2] follows from 1−cos y=2 sin²(y/2)≥2(y/pi)^2; in particular the fixed finite delta gives the stated rate. Thus the two ordered AB pair terms of Lbar are
    4pi P (Y_AB/k) P + O(1/k).
The leading term is manifestly Hermitian positive semidefinite on P and has zero PZ block. This statement does not require Y_AB to commute with P.

(b) The eight unordered mixed large/small pairs A or B with J one of C,D,X,S. For a genuine spin-k and fundamental pair, its only pair dot eigenvalues are k/2 and −(k+1)/2. Consequently exact squared cross lengths are respectively
    Y_+² = k²/2+k/4,
    Y_-² = k²/2+3k/4+1/4.
Hence Y/k=(1/sqrt(2)) I+O(1/k) uniformly in pair and channel. The actual angle, having just two eigenvalues on each such pair, is exactly affine in its dot:
    Theta_AJ = alpha_k I + b_k D_AJ/k ,
and likewise for B,J. Here alpha_k and b_k are common to all these eight pairs, since their individual constituent spins are the same; alpha_k=3pi/2+O(1/k) is bounded below by a strictly positive number and b_k is bounded. For example the two cosine inputs are sqrt(k/(k+1))/sqrt(3) and −sqrt((k+1)/k)/sqrt(3), both in a fixed compact subset of (-1,1) for k≥1, and the gap of the scaled dot eigenvalues tends to 1. No angular momentum orientation assumption for the states is needed.

The Gauss identity on H1 gives
    sum_{J in {C,D,X,S}} (D_AJ+D_BJ) = −(A+B)²,
whose norm is at most 6, because the old pair spin t≤2. Hence the sum of the eight actual mixed angles is
    8 alpha_k I + O(1/k).
For each mixed pair,
    B_k (Y/k) B_k Theta = (1/sqrt(2)) P Theta + O(1/k)
in full H1 operator norm, since B_k≈P, Y/k≈scalar and Theta uniformly bounded. Summing, including the two orderings, gives
    (16 alpha_k/sqrt(2)) P + O(1/k).
It is essential to sum all of the mixed pairs before claiming this scalar leading block; individual Θ terms generally have nonzero PZ matrix elements. The cancellation is the actual Gauss condition, not a changed angle ordering.

(c) The six unordered pairs among the four small constituent half spins. Both Y and Theta are uniformly bounded, B_k bounded, so their entire normalized contribution is O(1/k).

All together,
    Lbar_k = H_k + R_k,
    H_k = 4pi P(Y_AB/k)P + (16 alpha_k/sqrt(2)) P,
    ||R_k|| ≤ C/k .
The leading H_k is uniformly bounded and satisfies H_k≥h_0 P with h_0>0 independent of k. Moreover the full Lbar has **exact** range in P from its leftmost B_k, so it takes Z to P with norm O(1/k). On the positive-volume subspace P, the block P Lbar P is therefore invertible for all sufficiently large k, with inverse bounded uniformly (Neumann perturbation of H_k|P). This proves the needed genuinely source-ordered inverse even though L1 itself is not symmetric and does not exactly preserve the group spin projections.

Define
    u_k = − (P Lbar_k P |P)^(-1) P Lbar_k Z t_k ,
    t'_k = t_k+u_k .
Then u_k∈P, ||u_k||=O(1/k), and **exactly** L1 t'_k=0. The equality follows from the algebraic block definition; the approximations were used only for invertibility and norm control. The whole L1 commutes with the algebraic interchange of the two bare spins C,D: V is their exchange-even absolute signed volume, the two constituent spins are identical, and the uniform pair sum permutes its terms. P and Z also commute with this interchange. Since the chosen t_k is bare triplet, the exact correction u_k is likewise triplet. Top volume is no longer assumed exactly zero; only u_k has positive volume, with squared norm O(k^-2).

## 3. Exact noncoplanar volume-commutator witness with size uniformly O(sqrt(k)) from below

Let r_k be the normalized old A--B spin-k singlet times the bare C--D singlet. We use the complete arbitrary-k shifted-volume calculation of alm2015-unbounded-collective-spin-original-vacuum-solutions.md. Its auxiliary algebra depends on the group generators k,k,1/2,1/2; in the present state A and B are single spin-k old edges, and they have exactly those same irreducible generators. The calculation therefore applies literally to the actual source h_s[h_s^-1,V] short-segment insertion. In particular it is not extrapolated from the high number of constituent germs or from a valence normalization. The actual selected loop here has third-germ choices just C,D on the old graph; all four old triples are noncoplanar. The two signed contributions give the trace-free auxiliary matrix of V_D−V_C. There is no tangent-degenerate third-germ ambiguity in this four-valent parent.

In the active auxiliary total spin-half space of the V_C term, let R=64 Q_C². On the h=C+aux spin-zero block R_0=16K on the old AB-zero channel. On the h=1 even AB-spin block the two-by-two matrix, previously derived from the exact arbitrary-k reduced SU(2) transition coefficients and certified k=1 magnetic coefficients, is
    R_e = [[400K, −80 sqrt(2K) sqrt(4K−3)],
           [−80 sqrt(2K) sqrt(4K−3),176(4K−3)]] .
The actual normalized root r_k⊗singlet(aux,spectator) has h=0 and h=1 AB-zero components 1/2 and sqrt(3)/2. The normalized target t_k has even-sector overlap q on the h=1 AB-zero channel, −sqrt(3)q on the h=0 AB-zero channel, and −sqrt((4K−3)/(2K)) q on h=1 AB-spin2. These are the true finite recoupling relations of the preceding computation. Thus with f(x)=x^(1/4),
    <t_k,V_C(r_k⊗singlet)>
      = nu 64^(-1/4) (sqrt(3)/2) q
        [ f(R_e)_00 − f(16K) − sqrt((4K−3)/(2K)) f(R_e)_20 ] .
The loop trace part is irrelevant here (bare triplet, AB-even), and the transpose of the dual endpoint has already been identified by the invariant epsilon. The source normalization constants associated with a fixed valence four, fixed fundamental loop and averaged spin-network pairing are nonzero constants independent of k.

We strengthen the preceding nonzero result to a uniform lower size. In the two-by-two matrix R_e−100K I, the first principal minor is 300K>0. With u=4K=n(n+2) for doubled spin n≥2, the two diagonal entries are 75u and 151u−528, and the squared off-diagonal is 3200u(u−3). The determinant is u(8125u−30000)>0 for u≥8. These exact polynomial facts are checked universally in Lean. Hence R_e>100K I, so f(R_e)_00−f(16K) ≥ (100^(1/4)−2) K^(1/4)>0. Its off-diagonal f(R_e)_20 is strictly negative, by the slope-positive interpolation formula for a monotone function of a two-by-two positive Hermitian matrix with two distinct eigenvalues and the negative R_e off-diagonal. Thus the final bracket has a lower bound c K^(1/4) with constant c>0.

We also require q not to disappear in this limit; its size can be computed exactly without a numerical high-k sampling. In the coupling of old AB spin t and the new loop-end pair spin l_e to total1 (closing the bare triplet), use the four channels (t,l_e)=(0,1),(2,1),(1,1),(1,0). The grouped-spin Casimir difference on the target is
    F = (A+X)² − (B+S)² = T·(X−S)+(A−B)·(X+S) ,
and its eigenvalue on t_k is 2k+1. The even channels t=0,2 with l_e=1 connect under F only to the single central (1,1) channel: the T·(X−S) term cannot change t and would give l_e=0, which cannot couple even t to total1. The (1,0) channel likewise connects only to (1,1), via T·(X−S); both terms have zero block diagonals by their vector/exchange properties. Therefore F is a star-shaped Hermitian matrix with one central and three leaf channels. A normalized eigenvector with nonzero eigenvalue has exactly half of its squared norm on the central channel: if its center amplitude is c and the leaf-to-center vector is a, the leaf vector is a c/(2k+1), and ||a||=2k+1 from the eigen equation. In particular |c|=1/sqrt(2).

The F matrix element between the AB-zero, loop-spin-one leaf and the central channel is the norm of (A−B)·(X+S) there, exactly sqrt(8K/3). Indeed the AB singlet gives <(A_i−B_i)(A_j−B_j)>=(4K/3)delta_ij, and the loop-end spin-one Casimir is 2. The scalar product goes entirely into the unique AB-spin1, loop-spin1, total-spin1 channel. Thus the magnitude of the target's AB-zero/loop-triplet leaf coefficient is sqrt(4K/3)/(2k+1). Recoupling those four small half factors into the two h channels gives relative coefficients −sqrt(3)/2 and 1/2 up to common phase (the exact four-half-spin overlaps already certified in the preceding arbitrary-k packet), so
    |q|² = K/[3(4K+1)] .
In particular |q|²≥2/27 for K≥2; the cleared-denominator inequality is Lean checked. Combining these facts yields
    |<t_k,V_C(r_k⊗singlet)>| ≥ c sqrt(k)
for all k≥1 with constants independent of k. Bare exchange sends V_C to V_D; r_k is bare singlet (odd), t_k bare triplet (even). Thus the actual oriented noncoplanar source commutator difference doubles this witness in magnitude rather than cancelling it. We have proved the quantitative bound
    |<t_k,E_up r_k>| ≥ c_E sqrt(k) .
This is an actual graph-changing volume-commutator result in the original operator on two single large-spin edges.

The corresponding operator norm of the entire fixed wedge forward block H0→H1 obeys ||E_up||≤C_E sqrt(k). The shifted active total spin-half matrices above cover the entire possible active coupling space; their R entries are O(K), including the h=0 sector, so the absolute volume norm is O(K^(1/4))=O(sqrt(k)). Equivalently the general signed cubic commutator bound with AB total spin at most two gives the same result. Multiplication/trace of the fixed fundamental auxiliary matrices does not add a k-dependent norm. Since the old valence is exactly four, the source n_reg/E(v) is a constant. This is crucially different from the many-fundamental old-valence family.

The corrected top state t'_k=t_k+u_k has ||u_k||=O(1/k). Consequently the change in this overlap satisfies
    |<u_k,E_up r_k>| ≤ C k^(-1/2) .
For all sufficiently large k the nonzero lower bound therefore survives with (say) half its constant. Let d_k=E_down t'_k into the old graph. The single non-overlapping source loop has the chosen parent old graph, old constituent spins unchanged by the short-segment contraction, and all parent intertwiners belong to H0. On the rigid core below the source vertex-space pairing has the actual orthogonal graph interpretation, with no unidentified edge-orbit symmetrization canceling the witness. Hence
    c_d sqrt(k) ≤ ||d_k|| ≤ C_d sqrt(k) .
Furthermore d_k is bare singlet exactly: for this specific old wedge the source E_down is odd under bare C,D interchange, and t'_k is bare triplet.

## 4. Exact physical retuning and uniform positive mean volume

On the old two-channel space H0, V0=v_k I, so original L0 is
    L0 = [c_beta kappa(4)/v_k] sum_{i!=j} Y_ij Theta_ij .
All pair Y/Theta functions commute within each actual pair, so each product is positive. From the same mixed large/small eigenvalues used above, a single such pair has Y≥c k, Theta≥c>0 uniformly for k≥1; this gives a lower bound for the whole sum. Every pair has Y≤C k in this gauge-invariant two-channel block (large-large as above with t=0 or1, the other pairs smaller). Thus
    c_L sqrt(k) I ≤ L0 ≤ C_L sqrt(k) I
in the ordinary old invariant Hilbert norm. In particular L0 is Hermitian, strictly positive, and preserves bare exchange.

Define the finite actual graph wave
    z_k = t'_k − L0^(-1) d_k .
It lies in the original finite spin-network constraint core. Since E_down on the old graph vanishes (it has no special loop) and L1 t'_k=0 by exact upper-block retuning, the identity C_v z_k=0 follows immediately. There is no infinite recursion, modified quantum constraint or expectation-value cancellation. The entire root correction lies in the bare singlet channel because d_k does and L0 commutes with its exchange.

Let R_k=||L0^(-1)d_k||². The norm bounds in Section 3 and the L0 inequalities give constants 0<R_*≤R_k≤R^*<∞ independent of large k. Meanwhile ||t'_k||²=1+||u_k||²=1+O(k^-2), with t_k zero-volume and u_k in its orthogonal positive-volume subspace. The vertices' source graph norm makes the root and one-loop graphs orthogonal. For the normalized physical local state psi_k=z_k/||z_k||, the probability of its ordinary-root volume eigenvalue v_k is
    rho_k = R_k/(R_k+1+||u_k||²) .
Therefore there are constants 0<rho_*≤rho_k≤rho^*<1 independent of large k. The scalar probability inequality is checked separately with cleared denominators in Lean. The zero-volume top component has probability zeta_k=1/(R_k+1+||u_k||²), likewise uniformly positive. The positive-volume top correction has total probability O(k^-2).

Since AL volume is graph and color preserving, with eigenvalue v_k on the entire actual old block and v_(k±1/2) on the small corrected part on the one-loop graph, we get
    c_V sqrt(k) ≤ <psi_k,V psi_k> ≤ C_V sqrt(k)
for all sufficiently large k. In fact <V>/v_k has a positive lower bound, and equals rho_k+O(k^-2) with uniform constants. This is an expected volume of positive order in the natural local scale, not only a nonzero spectral support of vanishing weight as in the prior many-fundamental-old-germ construction. The difference is the fixed true old valence and large constituent edge representation: the Euclidean amplitude and the Lorentzian invertible block now grow at the same sqrt(k) scale.

## 5. Genuine all-lapse closed graph and the limits for refinement

The global core can be the earlier explicitly rigid simple ten-vertex four-regular graph, with its Hamiltonian cycle 0–2–1–3–7–9–5–6–4–8–0. Put **one** spin-k ordinary edge on each edge of that cycle and one spin-half ordinary edge on every other old edge. Every vertex then has exactly the required old constituent spins k,k,1/2,1/2. All colors match at both ends of each actual old link; there are no high-multiplicity parallel strands. Embed the four old directions at each vertex tetrahedrally and choose the original higher-contact special loop between the two large-spin rays in a small independent neighborhood. The old core has graph rigidity and distinct neighbor directions, and the previously proved analytic ray-germ rigidity ensures source vertex averaging sees no unwanted stabilizer identification. The finite local graph/intertwiner norm factorization and the source IV.19 node locality allow the normalized product of psi_k at the ten vertices. This is an exact original C(N)=0 state for every lapse, with positive norm and nonzero all-old component surviving the remaining spatial diffeomorphism averaging. Its local expected volume at each distinguished site is of scale sqrt(k) in the true source-prescribed positive norm. This is a different ordinary four-valent color family from the high-valence old fundamental construction, so the previous large-valence suppression cannot be extrapolated here.

There are two important limitations for physical refinement and a semiclassical GR bridge.

First, for the old through cycle between bare spin-half germs, the actual fixed-spin adjoint Wilson local transfer A_p is +1 on the bare singlet root and -1/3 on the *entire* bare-triplet one-loop state t'_k, including its positive-volume correction. Therefore its expectation on psi_k is
    <A_p> = rho_k -(1-rho_k)/3 = (4 rho_k−1)/3 .
In this specific selected one-loop branch it is bounded away from +1, even as k grows without bound. This is a genuine volume-positive physical branch, but not a proof that the old trajectory's Wilson readout can be transmitted perfectly across an inserted knot-free active site. The large-volume proof did not replace the earlier true original constraint singlet/transport obstruction by a different high-spin statement; it uses the opposite bare parity.

Second, the actual normalized volume distribution has a zero-volume probability zeta_k bounded away from zero and a volume-v_k probability rho_k bounded away from zero; the remaining probability O(k^-2) lies at v_(k±1/2). Therefore
    Var(V) ≥ rho_k zeta_k v_k² ,
using the exact spectral-pair variance identity Var(V)=1/2 sum_{i,j} p_i p_j (v_i−v_j)². With <V>≤C sqrt(k) and v_k² comparable to k, the relative RMS volume fluctuations are bounded below by a positive constant. Thus these exact finite states provide scalable mean-positive volume, not already a sharply peaked semiclassical tetrahedron. The bare through spins remain at 1/2, while only two other faces have large area, so this is in addition an anisotropic large-spin limit, not an isotropic fixed-shape Regge refinement. The actual nonzero mean at scale sqrt(k), established with no assumption about external source degeneracy, is the precise positive result. Obtaining small simultaneous metric/Gauss fluctuations, compatible through transport and a proper continuum dynamics remains a further task.

## 6. Verified scope

ALM2015HighConstituentSpinVacuum.lean proves exact arbitrary doubled-spin squared cross-product arithmetic, uniform strengthened two-by-two witness principal-minor positivity, the lower recoupling coefficient size, shifted positive volume ratios' numerator identities, the normalized physical mass cross inequalities, and the exact transfer and variance algebra. The earlier ALM2015CollectiveSpin magnetic family supplies the actual volume-commutator reduced constants and exact spin coupling coefficients from genuine seven- and eight-fundamental tensors. The universal reduced transition scaling and actual stem matrix derivation are the preceding analytic result; the strengthened q norm proof, asymptotic operator-norm bounds on the actual angle-last six-germ Lorentzian term, exact inverse-block retuning, and physical graph averaging are analytic steps here. No claim is made that the continuous real operator asymptotics have been fully encoded as a Lean functional analysis library. We have established an exact high constituent-spin finite positive-volume wave of the original nonsymmetric vacuum C with uniform norm and definite volume-probability control, not a constraint of another model. The symmetric C_sym, original Thiemann Master, full LQG semiclassical states or a proof of nondegenerate continuum GR propagation remain separate open tasks.
