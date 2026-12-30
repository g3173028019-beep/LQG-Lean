[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original ALM 2015 vacuum C: exact physical Wilson refinement with uniformly nonzero volume probability, without the rare-volume mixture

This closes the specific probability gap in the previous high-constituent-spin near-perfect refinement packet. It retains the original nonsymmetric scalar constraint of Assanioussi, Lewandowski and Mäkinen, [arXiv:1506.00299v1](https://arxiv.org/html/1506.00299v1), with fixed fundamental source special loops, nonzero real beta in Lorentz signature and uniform lambda_IJ=1. It uses the same actual high single-edge colors (k,k,1/2,1/2), not the many-old-fundamentals sector. The previous rank argument with m=6k+4 special loops already supplied many normalized exact C_v-zero vectors with an exact singlet on the bare low-spin through pair, but it did not establish their volume probability. **We now prove that every such normalized vector has a probability bounded below independently of k of genuinely nonzero volume for all sufficiently large k, and perfect Wilson transmission remains exact.** The key is the singularly ordered old-high-edge Lorentzian angle term, not an assumed positive volume or a superposition with rare large-volume states. A further many-star average has controlled relative volume variance under an explicit growth condition. It is not a proof of microscopic volume concentration or smooth fixed-size GR refinement.

## 1. Original finite top spaces and exact velocity-free physical kernels

Use the actual 2m−1 inequivalent m-loop children, one unique common (m−1)-loop deletion parent, and genuine fixed rigid four-ray graph stars from alm2015-high-constituent-spin-near-perfect-physical-refinement.md. The source loops have one half-spin endpoint in each of the A,B groups. The original individually large old spins A,B each equal k; their respective loop-only aggregate generators H_A,H_B also have spin k on the chosen block. Multiplicity of that aggregate in m half-spins is M>0. The unaltered face-through pairs C,D have spin half and are in their exact normalized singlet. Gauge invariance gives the top intertwiner space
    T_k = direct sum_{j=0}^{2k} [ C |j,j;0> ⊗ C^M ⊗ C^M ] .
Here j is the coupled total spin of each tangent group. The genuine AL volume on this space is
    V_j=nu [4 j(j+1)]^(1/4),  j≥1;  V_0=0 ,
with nu>0 independent of k and the loop history. Put P_0 for volume zero, P_+=I−P_0, P_ge2 for j≥2, and A= sqrt(V^-1) with the source generalized pseudoinverse convention:
    a_0=0, a_j=nu^(-1/2) [4j(j+1)]^(-1/8) for j≥1.
All positive eigenvalues j are integers. On the full gauge-invariant intermediate spaces of the same underlying spins the only nonzero AL volume occurs at equal group totals j>0 (when the bare pair is singlet or triplet); hence the same constant a_1 bounds ||A||, independent of k. This uses the earlier exact two-group plus two bare fundamentals volume calculation. In particular a pair function between one group and a bare edge can change the bare parity, but its unequal-group intermediate channel has zero AL volume.

The original ordered local Lorentzian contribution is
    L = c_beta kappa(2m+4) sum_{i≠l} A Y_il A Theta_il ,
    Y_il² = C_i C_l − D_il² − D_il,
    Theta_il = pi+acos(D_il/sqrt(C_i C_l)),
    D_il=J_i·J_l, C_i=j_i(j_i+1).
The source constant c_beta and the common valence factor kappa are positive. Divide these two common constants out to write Ltilde. This does not alter its kernel. Permutation symmetry among the fundamental loop endpoints of each ray and exchange of the bare C,D ensure this operator preserves T_k (even though it does not preserve the finer j, and individual terms can leave T_k). The source leftmost A gives Ran Ltilde⊂P_+ T_k. The preceding physical rank proof is unchanged:
    dim (ker Ltilde on child)≥M²,
    rank E_down on all children≤4(2k+1)M²,
    (2m−1)M² −4(2k+1)M²=(4k+3)M²>0.
Consequently the joint finite top C_v solution space is nonzero. We need a bound ruling out concentration of these solutions at V=0.

## 2. Only the genuine old-old large-large pair survives above j=1 on zero-volume input

Let z∈P_0 T_k. Each selected group is its own singlet. A constituent vector operator in one group transforms in spin1 under that group's SU(2), hence takes its group j=0 to j=1 (or gives zero). A within-group dot is a scalar with respect to that group and preserves its j. A dot on the two bare edges leaves both group j=0 fixed. Therefore any pair entirely within a single group or entirely bare has A Theta_il z=0, independently of the other ordering details.

For a cross pair with at least one fundamental endpoint, both Y and Theta are affine functions of D_il, since that pair has at most two total spins (and pair functions are spectral). Exact SU(2) coupling to a half gives
    D_il²=−D_il/2+C_other/4 .
A cross pair between one group and a bare edge can only excite one group j=1 and the other j=0 at its theta step; that unequal-group gauge channel has V=0. The constant part also has V=0. Thus A Theta_il z=0. For a cross pair between the two A,B groups, D_il z has equal group j=1 and retains the bare singlet. Its intermediate A is the same scalar a_1 on every multiplicity state, while the constant part is killed. The second affine factor Y produces just a linear combination of D_il z and D_il² z; the displayed quadratic identity reduces this back to the original z and D_il z. After the final A it can have only j=1. This reasoning is within the actual full spin representation, including possible changes of loop aggregate labels at an individual pair; it does not presume that each pair separately commutes with H_A²,H_B².

Exactly one unordered pair remains: the two single old large edges A_old,B_old. It can couple every effective j and its nonlinear spectral angle/cross magnitude is not affine. Both orderings of this same pair in the full sum give equal terms. We have the exact identity
    P_ge2 Ltilde P_0 = 2 P_ge2 A Y_AB A Theta_AB P_0 .
This removes any question of cancellation against the O(k²) many-small-pair sum. The old-old term and A preserve the loop-only aggregate spins and act identically on both loop multiplicity factors, because they use only the old single-edge generators and the total group generators. It thus suffices to study the reduced dimension (2k+1) old/loop aggregate four-spin singlet space with multiplicities suppressed.

## 3. Actual old-old dot forms a strong-convergent Legendre Jacobi matrix

Let K=k(k+1), n=2k and X_k=D_AB/K on the invariant four-spin space. Its old-pair t=0,...,2k spectral eigenvalues are
    x_t=−1+t(t+1)/(2K), so −1≤x_t≤k/(k+1)<1 .
The j-coupled basis has j=0,...,2k, where each old spin is paired with its loop aggregate of the same spin k. We compute the real Jacobi matrix, including its phases, instead of substituting a continuous angle by assumption.

For one group write G=J_old+H_loop and Mvec=J_old−H_loop. In its effective V_k⊗V_k representation, G preserves j, Mvec transforms as a vector and is odd under the algebraic interchange of the two equal-spin factors. The latter has parity (−1)^(2k−j) on spin j. Thus Mvec has only transitions j→j±1. If u_j is its mean upwards square strength
    u_j=(2j+1)^(-1) sum_i Tr_{V_j}(M_i P_{j+1} M_i),
then Mvec²=4K−G² and conjugate matrix-element trace equality give
    (2j+1)u_j+(2j−1)u_{j−1}
      =(2j+1)(4K−j(j+1)).
Using u_0=4K and u_{−1}=0, the exact solution is
    (2j+1)u_j=(j+1)[4K−j(j+2)] .
The numerator factors as (j+1)(2k−j)(2k+j+2), hence is strictly positive for j<2k. This calculation is an exact finite spin identity; the general recurrence solution is checked in Lean.

Within spin j the individual old generator is G/2. The diagonal old-old dot on the group singlet is consequently −j(j+1)/4. For the adjacent off-diagonal, let the normalized invariant coupling of the two spin-j groups be the time-reversal singlet
    Omega_j=(2j+1)^(-1/2) ∑_alpha e_alpha⊗Theta_j e_alpha ,
where Theta_j denotes the standard antiunitary reversing the three spin generators. Since each effective factor is the same V_k⊗V_k and its global time reversal restricts to each spin j, these singlets can be chosen with compatible phases. The second group's coupled old-generator matrix is the same as the first. Contracting the two normalized singlets for each Cartesian component gives minus the square of the Hilbert-Schmidt norm of the adjacent old-generator matrix divided by sqrt[(2j+1)(2j+3)] (up to an overall adjacent basis phase). The old generator's adjacent block is half Mvec. Summing the three components yields absolute off-diagonal magnitude (2j+1)u_j/[4 sqrt((2j+1)(2j+3))]. All further off-diagonals vanish by the vector selection rule. Changing alternate basis phases to make the off-diagonals positive, the exact dimensionless matrix is therefore
    (X_k)_{jj}=−j(j+1)/(4K),
    (X_k)_{j+1,j}=(X_k)_{j,j+1}
       =(j+1)[1−j(j+2)/(4K)] / sqrt((2j+1)(2j+3)).
The j=0 phase is fixed positive. This proves genuinely how the limit arises from the original large constituent spins. The Lean numerator defect is the exact fixed-j numerator of the correction to the limiting adjacent coefficient.

Embed these finite matrices in ell²(N) using zero on the complement of j≤2k. Their norms are ≤1 by the actual old-pair spectral eigenvalues. On every finite-support vector the entries above converge to the Jacobi matrix of multiplication by x on L²([-1,1],dx/2), in the normalized Legendre basis p_j(x)=sqrt(2j+1)P_j(x). Its diagonal is zero and adjacent entries are (j+1)/sqrt((2j+1)(2j+3)), from the exact Legendre three-term recursion. Uniform operator bounds and density imply strong convergence X_k→X. The bounded self-adjoint matrix calculus then gives f(X_k)→f(X) strongly for every continuous f on [-1,1], by uniform polynomial approximation; no uncontrolled differentiations at either endpoint are used.

Specifically the true angle Theta_AB is theta(X_k), theta(x)=pi+acos x. The true normalized Y_AB/K is f_k(X_k), with f_k(x)=sqrt(max(0,1−x²−x/K)). On the physical spectrum no clipping is needed because Y_AB² is positive, and f_k→f(x)=sqrt(1−x²) uniformly (error≤K^(-1/2)). The inverse-volume factor A is just the fixed bounded diagonal a_j on the common sequence space (restricted to each finite sector). Thus for |0>=e_0,
    P_ge2 A (Y_AB/K) A Theta_AB e_0
         → P_ge2 A f(X) A theta(X)e_0
in norm, by strong convergence of uniformly bounded factors. This analytic step refers to the actual finite matrices, not merely an asymptotic distribution of their eigenvalues.

## 4. Strict nonvanishing of the high-j output survives the limit

Let w=A theta(X)e_0 in normalized Legendre representation. The constant component is killed by a_0=0. Since theta(x)=3pi/2−arcsin x and A is diagonal in the parity eigenbasis, w is odd. Its j=1 coefficient is nonzero: the integral of x arcsin x over [-1,1] is strictly positive and a_1>0. The vector w is L² because A is bounded and theta continuous.

Suppose P_ge2 A f(X)w were zero. Since every a_j>0 for j≥1, f(x)w(x) would lie in the span of the constant and x. This product is odd, so it would equal b x almost everywhere. If b≠0, w(x)=b x/sqrt(1−x²) almost everywhere, which is not L²: its square has a logarithmically nonintegrable tail at |x|=1. If b=0 then f(x)>0 almost everywhere implies w=0, contradicting its nonzero j=1 coefficient. Thus the limiting output has strictly positive norm. There exist constants c_0>0 and k_0 such that for k≥k_0,
    || P_ge2 A Y_AB A Theta_AB e_0 || ≥ c_0 K .
The same bound holds for every normalized zero-volume vector including arbitrary loop multiplicities, because all three operators in this expression act as the identical reduced matrix tensor the identity on those multiplicities. Section 2 gives the actual full source lower bound
    || P_ge2 Ltilde z || ≥ 2 c_0 K ||z||  for z∈P_0 T_k .
This is the decisive new result: the actual source ordered Lorentzian operator does not annihilate any nonzero zero-volume vector in the chosen bare-singlet block for large k, and its high-j component is quantitatively nonvanishing on the natural k² scale. We did not infer this from its positive outer range alone.

## 5. Uniform quantum probability bound and exact physical Wilson refinement

The entire Ltilde on T_k has norm≤C_0 K with constant independent of k. Indeed A is uniformly bounded on the full intermediate gauge space as above, ||Theta_il||≤2pi. The one old-old pair has ||Y||=O(K), the O(m)=O(k) mixed old-half pairs each have ||Y||=O(k), and the O(m²)=O(k²) half-half pairs have ||Y||=O(1), all by the exact pair cross-square spectral identity. These are *all* original ordered pair terms, whether within a ray or across distinct directions. The common source valence factor was divided out and is identical for this block. The estimate remains true on each of the orthogonal actual histories and their direct sum.

For any normalized Ltilde-kernel vector psi in the chosen top subspace, write z=P_0 psi and u=P_+ psi. Project the equation Ltilde z=−Ltilde u to j≥2 and use both exact bounds:
    2 c_0 K ||z|| ≤ ||P_ge2 Ltilde u|| ≤ C_0 K ||u|| .
Squaring and using orthogonality gives for the **actual volume spectral probability**
    p_k=Pr_psi(V>0)=||u||²,
    p_k ≥ r/(1+r)=:delta>0, r=(2c_0/C_0)² .
This also holds for superpositions across the selected histories, with the same constants. The preceding exact rank-nullity proof gives a nonzero simultaneous E_down and Ltilde kernel there, so choose any normalized exact C_v-zero vector phi_k in it. It obeys the same probability bound. Since the smallest positive eigenvalue is V_1=nu*8^(1/4), independent of k,
    Pr_{phi_k}(V≥V_1) ≥ delta,    <V>_{phi_k}≥delta V_1 .
Unlike the previous rare admixture construction with e_k→0, the probability here is uniformly nonzero without any mixing and the through pair is still **exactly a singlet**. The local positive-volume event is real source AL volume, not a replacement positive operator. The result says neither p_k→1 nor that individual spins j concentrate around a growing classical volume.

Use the actual 10→18 graph with the eight-site high-spin cycle and the low-spin path 0--10--16--13--2 of the preceding packet. At each inserted vertex put phi_k in its local bare low-spin pair singlet, using the other two actual old edges each carrying spin k. The all-lapse original C_v locality and positive source graph-orbit tensor product norm furnish the same genuine physical isometry I_k on the entire chosen coarse physical space. Every inserted vertex has the uniform positive-volume probability just proved; all retained/external old area readouts stay unchanged. For the actual normalized adjoint Wilson along the closed old path 0--2--9--5--0 and its corresponding fine path, the genuine fixed half-spin matrix-element flux identity proved earlier gives
    I_k* W_f I_k = (1·1·1) W_c = W_c
**exactly at every sufficiently large k**, on all coarse physical matrix elements. No k-dependent transmission loss or rare-volume branch remains. The probability that all three inserted route sites have nonzero volume is at least delta³, and that all eight added stars have nonzero volume is at least delta^8, by independence of local normalized intertwiner and history factors on the rigid spin-network graph. The individual volume probability is not claimed to approach one.

## 6. Typical coarse block volume in independent repeated genuine insertions

There is a useful stronger averaged statement wherever the same already-constructed rigid physical insertions are repeated at independent distinguishable stars. For N newly inserted stars tensoring the normalized phi_k, the actual commuting local volume spectral measurements form independent variables V_i (refining a fixed-color graph, with local original C_v solutions and unit orbit normalization). They obey
    0≤V_i≤B_k=nu [4(2k)(2k+1)]^(1/4)=O(sqrt(k)),
    a_i=E V_i≥a_*=delta V_1,
    E V_i²≤B_k a_i.
No identical history amplitudes or identical means are needed. Define S_N=∑_i V_i and A_N=∑_i a_i. Then
    Var(S_N)/A_N²
      = ∑ Var(V_i)/A_N² ≤ B_k/A_N
      ≤ B_k/(N a_*) .
Hence if N/sqrt(k)→∞ the actual total inserted volume relative to its own mean tends to 1 in probability, and is extensive from below. At any such N there is no path transmission loss from any through pair: every factor equals 1 exactly. In addition the count X_N of vertices with V_i≥V_1 satisfies E X_N≥N delta and Var(X_N)≤N/4. Chebyshev gives
    Pr(X_N<N delta/2) ≤ 1/(N delta²).
Thus with probability tending to one a fixed positive fraction of independently repeated genuine physical insertions have nonzero volume, at the same time as exact preserved closed-path coarse Wilson matrix elements. This is not just a bounded mean trick. These statements apply to the product local physical construction where the stars are independently factorized, not arbitrary nonlocal physical states or coarse/fine superpositions. The single 18-vertex graph result above imposes no large-N graph assumption. Repeating the gadget changes internal high-spin areas and number of stars; the block concentration is not a proof of a smooth fixed-physical-size continuum metric. No vanishing relative single-star fluctuations, universal ALM regulator covariance, or finite-clock GR evolution is inferred.

## 7. Verification division

Lean leaf ALM2015PerfectWilsonVolumeProbability.lean checks arbitrary integer spin strength recurrence and positive adjacent numerator, the exact numerator correction to the Legendre Jacobi coefficient, mixed pair polynomial reduction, exact repeated singlet transfer, the squared volume probability inequality, and the elementary block variance bound. Previously checked ALM2015HighSpinPerfectTransferTower supplies the true history/deletion rank arithmetic and real graph high-spin cycle, ALM2015PhysicalRefinementWilson supplies the actual Wilson contraction. The representation-theoretic matrix identification, bounded strong convergence/Legendre spectral limit, strict L² nonvanishing, and finite physical-state assembly are analytical proofs in this note; they are not falsely asserted as Lean theorems about the full physical Hilbert space. This result is for the actual 2015 original C, not later dust Hamiltonians, and is independent of unresolved degenerate-triple Euclidean prescription choices because the entire allowed parent rank was retained.
