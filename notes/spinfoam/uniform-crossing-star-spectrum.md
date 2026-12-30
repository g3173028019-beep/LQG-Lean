[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Uniform all-spin actual crossing lower, and unmeasured coarse-to-large-area positive-spectrum channel

We establish the simultaneous two-large-spin physical crossing lower used only conditionally in the previous complementary-star result. The proof uses the already established local two-projector CP1 symbol law, but performs the simultaneous large-spin, noncompact restoration, and scalar L2 limit explicitly. It supplies a constant uniform for all sufficiently large equatorial spin a and ALL independent loop spin B, without imposing a ratio or a large gamma limit. Applied to the exact original pointwise-reflected full EPRL transfer of the true curved matched h family, it gives a strict genuine unmeasured half-color coherence into stars whose added spin is arbitrarily large, including B proportional to J. The full positive spectral weight and high-area family trace bounds then follow from the true complete exchanged-color CP compression, not from assuming the one-band cross coefficient is a principal mode. The four local star areas can be macro; most other cap cells remain bivalent, so this is a real coarse-to-large-area channel but not the fully macro Regge metric occupation.

## 1. Full two-cycle true local vertex, independently normalized on each loop

Use precisely the physical crossing vertex X_(a,b) from matched-return-sharp-pressure-coefficient.md: two actual length-three spin cycles of labels a and b sharing the root tet, with their remaining four crossing vacuum spherical links `phi(d)=d/sinh d` intact. The actual local group integration in curvature -1 H3, normalized minimal-K carrier projectors P_x=E_x E_x^dagger, and normalized cups give its vectorized matrix form as the simultaneous SU(2) invariant projection of the integral of its two normalized two-projector factors. All true Lorentz normalization conventions are exactly those in that companion. We will prove, for fixed finite real gamma including ordinary 137/500,
    d_a^(5/2) d_b^(5/2) ||X_(a,b)||_2
      -> c_gamma^2 ||G||_L2 >0  as min(a,b)->infinity,     (1)
where c_gamma=16 pi^2/(1+gamma^2)^2 in the already established local normalization, and G is the genuine simultaneous root-geodesic scalar below. Constants depending on the already fixed Haar normalization are not altered. In particular both large-spin sequences can have ANY ratio, with no uniformity as gamma varies demanded.

Recall the previously proved fixed compact-site two-projector trace-norm law for smooth compactly supported f,g on H3 (proved by the true two successive compact CP1 local Fourier inversions in matched-return-sharp-pressure-coefficient.md):
    d_j E_o^dagger M_f M_g E_o
             - c_gamma Q_j(X_f X_g) -> 0 in trace norm,
    M_f= int f(x) P_x dx,
    X_f(n)= int_R f(exp_o(t n)) dt ,
    Q_j(F)=int F(n) |j,n><j,n| dOmega(n).
Here the coherent angular sphere has probability measure. We use this existing *single-loop* compact law at BOTH independent spin scales. It does not yet imply a joint uncut crossing operator unless the global twirl and tails are controlled.

Resolve the four genuine cross vacuum factors by their positive Poisson square-root representation and partition each of the four loop midpoint normals into smooth nonnegative compact radius cells. On a fixed pair of cells i,k of the a loop let f_i,f_k be the two compact supported weights containing the two physical Poisson factors at each of these sites. Their suprema and required centered derivatives are bounded by C m_i,C m_k, where each m_i is the product of its two actual Poisson factors evaluated at the fixed cell center (uniform comparability and derivative bounds were established previously). Define the already normalized loop matrix
    A_j(i,k)=d_j E_o^dagger M_(f_i) M_(f_k) E_o .
This is d_j^2 times the loop's contribution C_(i,k) that includes its normalized two unit bivalent cups. The actual earlier uniform mixed carrier/site estimates give
    ||A_j(i,k)||_1 <= C m_i m_k a0,
    ||A_j(i,k)||op <= C m_i m_k /d_j,
    a0=phi(d(o,i)) phi(d(o,k)).
These are uniform in the actual spin. The same two inequalities hold for c_gamma Q_j(X_(f_i) X_(f_k)): each line spends O(1) parameter length in a cell, so the symbol sup is <=C m_i m_k, and its support directions must meet both cells. Their measure is <=C min(phi(d(o,i))^2,phi(d(o,k))^2)<=C a0 by the actual geodesic angular aperture; trace norm is <= the symbol L1, and positive coherent identity gives op <= the sup over d_j. The corresponding two estimates for the other loop have b0=phi(d(o,u))phi(d(o,v)). Thus even the local matrix errors between the two versions have uniform bounds of these same types.

At fixed cells and fixed four Poisson rays the compact single-loop law gives E_a=A_a-c_gamma Q_a(F_a) ->0 in trace norm as a->infinity, with F_a(n)=X_(f_i)(n) X_(f_k)(n) (the scalar is independent of the spin a; the notation indicates the loop). Similarly E_b->0 independently as b->infinity. This holds for the true local smooth cell weights including all four physical crossing angular variables. No statement about an uncut matrix has yet been made.

## 2. Simultaneous matrix twirl control, exact physical scalar L2 restoration

Let Tw denote simultaneous compact SU(2) conjugation average on the tensor of the two magnetic matrices. The earlier true Schur estimate for any matrix M in V_j says
    int |Tr(M^dagger U M U^dagger)| dU <= ||M||_1^2/d_j,
    sup |Tr(M^dagger U M U^dagger)| <=||M||_1 ||M||op.
The first follows by the singular expansion into genuine compact matrix coefficients and their L2 Schur norms; the second is ordinary HS Cauchy. Orthogonal twirling has the exact pairing identity
    ||Tw(A tensor B)||_2^2
       = int Tr(A^dagger U_a A U_a^dagger)
                    Tr(B^dagger U_b B U_b^dagger) dU .
Using the integrated bound on either loop and the supremum on the other gives the TWO estimates
    sqrt(d_a d_b) ||Tw(A tensor B)||_2
      <= C (prod m) min(a0 sqrt(b0), sqrt(a0) b0)
      <= C (prod m) (a0 b0)^(3/4).                       (2)
Likewise each mixed error Tw(E_a tensor A_b) and Tw(c_gamma Q_a(F_a) tensor E_b) has the SAME uniform envelope by the preceding norm bounds. At fixed cells/rays, taking the integrated estimate on its small-error loop gives a factor ||E_a||_1 or ||E_b||_1 times a bounded normalized other-loop quantity, which tends to zero when min(a,b)->infinity. Thus
    sqrt(d_a d_b)||Tw(A_a tensor A_b)
       - c_gamma^2 Tw(Q_a(F_a) tensor Q_b(F_b))||_2 ->0
pointwise on that genuine decomposition, with the uniform global majorant (2). This removes a potential joint-limit gap: the trace-norm smallness of a loop error is enough, with the dimension factors controlled by the common twirl, rather than multiplying two unjustified global HS estimates whose envelope could have failed at the root cut.

Integrate the four Poisson angular variables in the majorant (2). The product of the four-site m factors reproduces exactly the four vacuum spherical links evaluated at the actual corresponding cell centers, by their Poisson factorization. Its weighted root spokes have exponent 3/4 and cross spokes have exponent one. The minimum of the true nonempty proper five-site cut weights is 11/4>2, independently of all spins (the finite cut verification and hyperbolic approximate-tree unit-net summability are the already established proof of the same majorant in matched-return-sharp-pressure-coefficient.md). Thus this real scalar envelope is summable over the infinite cells and angular rays. Dominated convergence is valid along ANY sequence with min(a,b)->infinity, giving the joint globally uncut HS approximation. No matching assumption on the two large spin ratios was used, and no raw virtual-term sum is interchanged with the physical group integrals.

There is also a separate necessary scalar L2 check for the joint symbol G. We provide it explicitly, since the geometric integral along coincident lines can fail to be bounded pointwise. At fixed cells/rays, A(n)=X_(f_i)(n)X_(f_k)(n) and B(m)=X_(f_u)(m)X_(f_v)(m) are real nonnegative with
    ||A||_infty <= C m_i m_k,   ||A||_1 <= C m_i m_k a0,
and similarly B with b0. For their positive simultaneous angular twirl
    H(n,m)=int A(k^-1 n) B(k^-1 m) dk
we have
    ||H||_infty <= C (prod m) min(a0,b0),
    ||H||_1 <= C (prod m) a0 b0.
The first follows by taking the sup of either factor and using the normalized compact average of the other, and the second follows by angular measure invariance and the scalar product L1 identity. The elementary positive-symbol inequality ||H||_2^2 <=||H||_infty||H||_1 therefore implies
    ||H||_2 <= C (prod m) (a0 b0)^(3/4).                  (3)
In particular EXACTLY the same genuine noncompact envelope controls the scalar L2 series. The four Poisson integrations and complete cell restoration are absolutely summable in L2(S²×S²) by the same weighted-cut argument. Because the integrands are positive they also give the direct physical geometric symbol almost everywhere by Tonelli:
    G(n,m)=int_{R^4} product_(u,v=1,2)
               phi(d(exp_o(t_u n),exp_o(s_v m))) dt_1 dt_2 ds_1 ds_2 .
It is simultaneously rotation invariant, so depends on n·m. The previous joint-limit candidate used this geometric integral; (3) supplies its explicit L2 restoration in exactly the norm needed for (1), without demanding a uniform pointwise bound or falsely treating coincident geodesics as uniformly separated. Coincident or opposite directions are measure zero and any nonintegrable pointwise value there does not invalidate the L2 measure. In fact G>0 almost everywhere and has a uniform positive lower: restrict all four real parameters to [-1,1]. Every distance is at most two by the root triangle inequality, giving G>=16 phi(2)^4>0 there wherever G is defined, so ||G||_L2>0.

By compact coherent covariance, Tw(Q_a(A) tensor Q_b(B)) is exactly Q_(a,b)(H). Thus the actual summed compact symbols are Q_(a,b)(G), with the identical d_a^2 d_b^2 normalization and c_gamma^2 as earlier. We have proved
    sqrt(d_a d_b) ||d_a^2 d_b^2 X_(a,b)-c_gamma^2 Q_(a,b)(G)||_2 ->0.    (4)
This is on the true full noncompact integrated vector, not one selected magnetic component. The exact operator weight factors d_a^2 d_b^2 include the physical normalization by the two genuine loops' cup factors. No additional multiplicity for a selected root tag is being used.

## 3. Joint approximate identity and an all-secondary-spin positive lower

The exact coherent projector pairing is
    Tr(P_(j,n) P_(j,n')) = [(1+n·n')/2]^(2j).
With probability angular measure the kernel K_j(n,n')=d_j[(1+n·n')/2]^(2j) has mass one in BOTH variables. Thus it is a symmetric Markov kernel and contracts L2 by Jensen, independent of the spin. Outside every fixed angular neighborhood its mass tends to zero exponentially up to the polynomial d_j. It therefore tends strongly to the identity in L2: first on continuous functions by uniform continuity and the mass localization, then on general L2 by density and contraction. The product K_a tensor K_b has the same strong convergence along min(a,b)->infinity (for a finite sum of product continuous functions it follows separately, then by density and the product contraction). It is not necessary for G to be bounded or smooth.

With the finite-dimensional coherent quantization Q_(a,b), the exact normalized HS identity is
    d_a d_b ||Q_(a,b)(G)||_2^2 = <G,(K_a tensor K_b)G>_L2 .
It follows from the actual trace of two rank-one coherent projectors; Fubini is valid for G in L2 by the Markov-kernel bound (or first on bounded truncations and then by the same contraction). Thus the left side tends to ||G||_L2^2 as min(a,b)->infinity. Combining with (4) proves (1) as a genuine analytical consequence of the established compact local two-projector law and true uncut bounds. This completes the previously used simultaneous two-high-loop analytic input at fixed gamma: the new joint argument controls both scales and the possible scalar singular symbol. It does not assert that the underlying compact local CP1 law or noncompact vertex integration is already verified end-to-end in Lean.

This gives an eventual lower with both spins large and arbitrary ratio. For each fixed finite b, the separately proved strict positive operator-valued symbol in matched-return-sharp-pressure-coefficient.md gives the genuine large-a fixed-b asymptotic
    d_a^5 ||X_(a,b)||_2^2 -> B_(b,gamma)>0 ,
including b=0 (the real triangle). Combine the simultaneous large limit with these finitely many small b cases: choose a threshold N and a positive constant for min(a,b)>=N, then take the maximum of the finitely many a thresholds for 0<=b<N and minimum of their strictly positive scaled coefficients (with d_b included). This gives a SINGLE uniform bound, for every fixed real finite gamma:
    ||X_(a,b)||_2 >= c_gamma (d_a d_b)^(-5/2)
       for ALL sufficiently large a and EVERY b>=0.       (5)
The set 0<=b<N consists of finitely many half-integers. Together with the earlier independently proved uniform upper, the true unequal-scale crossing norm now has this two-sided order uniformly in b as a grows. No assumption about actual high-spin rates between the two loops, no sharp booster truncation, and no small/large gamma substitution is needed. The lower constant may depend on the fixed finite gamma.

## 4. Strict source-free unmeasured coherence from bounded reference area to arbitrarily large star area

Apply (5) to the genuine pointwise-mirror matched curved h family at ordinary finite real gamma. Keep the actual unique bivalent input x0 and two actual complementary interior rank-two stars 5/9, with all their four edges carrying the SAME positive integer B (no bound on B relative to J). The exact whole cross-coherence square identity in complementary-interior-star-coherence.md holds for any finite B at fixed J: the unchanged exterior edges, which force all six shared radials to equal r, and the isolated passive matched cut cell do not depend on B. It includes the entire internally coherent half sums. The rank-two vertex's allowed interior radial r_x is a finite interval at each B,r, with no hidden extra cutoff. No other finite-radial signs survive the exchanged shared tag product.

In the r=0 shared datum, the actual sole interior radial at that star is forced to equal B, all side tags are unique, and four active local crossing vectors X_(a_e,B) occur. All eight other half cells are real ordinary U_(a_e) triangles. By (5) and the known triangle lower, their complete product norm is >=c J^-30 d_B^-10, uniformly for every integer B as the matched a_e grow at J. The actual exterior split matching weights cost J^6, the four added star edges each sqrt(d_B), and the single active star radial contributes d_B. Thus the actual complete half value has norm >=c J^-24 d_B^-7, uniformly B. Let w_(5,B) be its genuine normalized real output direction and w_(9,B) its transported partner. Denote by z_B=w_(5,B) tensor conjugate(w_(9,B)) the physical unequal-half ordinary unit exterior ket.

The previously established square identity over the ENTIRE original shared index set, not monotonicity of an individual signed original history, now gives the unconditional joint-area result
    mu_B = <z_B,T_h x0> >= c_gamma J^-48 d_B^-14 >0      (6)
for all sufficiently large J and all positive integer B. This is the genuine complete unmeasured one-way band coefficient with no internal measurement or radial/booster cutoff. The constants are uniform on the fixed compact matched equator ratio family at fixed gamma. In particular B proportional to J is an actual large-area response, not a perturbation confined to fixed microscopic loop spins. This establishes the previously only conditional large-B extension of the original complementary-star coherence with a fully justified joint limit (1)-(5).

The exchanged-half small compression proof of small-asymmetric-star-perron.md also holds for arbitrary B in the two actual half-color block families {0,B}, retaining the entire genuine tag spaces at unequal spins (each active dimension=min(d_a,d_B)). Its CP factorization did not assume a bound on B, though its particularly efficient uniform radial tail and scale were for bounded residual sizes. More generally take the genuine countable union over ALL positive integer B and bivalent: transport its two actual complementary half-color families as before. The full original H5×H9 compression is bounded and compact as a compression of the ordinary true T_h. Every finite subset of the half-color families has the exact CP exchanged-tag formula for arbitrary input operators, by the same passive-cut isolation. Increasing those finite color projections gives strong HS convergence of the finite compressed restrictions to the full countable actual family: the projections converge strongly on the half spaces, their left/right compression converges in HS for each HS input, and the original ordinary operator is bounded. Finite matrix amplifications of this convergence hold componentwise; their positive cones are closed. Thus this complete countable-star compression remains CP and self-adjoint after physical transport, with positive spectral end. We do NOT assert individual infinite assembled Kraus matrices are bounded without the earlier genuine full norm bound, or that the whole ordinary transfer preserves the star family. The complete nonmacro and macro complements are still present in the unmeasured full T.

For the finite two-color compression {0,B} the previously proved strict excited principal weight argument combines with (6): its beta_B=mu_B/rho_W(B)>0 forces every normalized positive principal's true unequal-half excited block weight >= beta_B^4/1024. If d_B<=cJ/4 under the earlier actual bounded-residual hypothesis, rho_W(B)<=C B^231 J^-48 (replace B by dimension bound d_B). Then beta_B>=c d_B^-245 and the occupied block weight is >=c d_B^-980. In particular one may take B a sufficiently small fixed positive fraction of J to obtain a genuine MACRO STAR color block with quantitatively nonzero positive-principal weight in this ACTUAL original finite color compression. The powers are conservative and not recommended as sharp estimates. This does not say the global original principal lies in these compressions; the full norm may be larger.

## 5. Genuine high-area events and positive spectrum of the entire original full unmeasured transfer

The distinct z_B for different B have orthogonal actual external color support. For integer K>=1 let P_K^star be the orthogonal test onto their span at B in [K,2K], or use the larger projector retaining the entire associated actual color blocks instead of their selected shape rays. From (6) the complete original unmeasured outgoing state from x0 satisfies
    ||P_K^star T_h x0||^2 >= sum_(B=K)^(2K) |mu_B|^2
         >= c J^-96 K^-27.                              (7)
Here d_B<=5K, there are at least K distinct true colors, and each squared coefficient is bounded below uniformly as d_B^-28. The physical normalized two-band outcome (squared outgoing amplitude divided by its full actual norm) is consequently
    Prob{these unequal-half large-area star configurations}
       >= c J^-96 K^-27 /rho_h^2.                       (8)
The observation in (8) is an ordinary exterior color/shape measurement of the complete state, not repeated middle measurements; all other actual output configurations still contribute to the denominator. It is valid even when K(J) grows comparably to J or faster. In the actual projected color state each of four edges at the chosen star carries the ordinary area quantum sqrt(B(B+1)) times 8 pi |gamma| ell_P^2; thus the indicated event genuinely changes macroscopic local face areas when B~J. It does not make all 36 slice labels macro or claim a metric matching interpolation.

There is also a genuine positive SPECTRAL statement for the complete original T_h. For each B, the exact actual exchanged-color CP compression {0,B}, with its full physical radial sum, gives <z_B,T_h z_B>>=0. Since the original full T_h is self-adjoint, ||T_h z_B||>=mu_B. This applies to the COMPLETE global T_h, regardless of its coupling to other colors. As in the previous small-star theorem for the physical normalized S=T_h/rho_h, its spectral measure on [-1,1] has nonnegative first moment and second moment >=(mu_B/rho_h)^2. The positive first moment must then be >=(mu_B/rho_h)^2/2 (negative mean cannot outweigh it, and lambda^2<=|lambda|). Thus
    ||1_[q_B,1](S) z_B||^2 >=q_B,
    q_B=(mu_B/rho_h)^2/4.
This is a genuinely positive spectral interval bound, not merely modulus spectral weight. For every B in [K,2K] choose the single uniform value
    q_(J,K)= (c J^-48 K^-14/rho_h)^2/4 >0
with c below the bound (6), so q_(J,K)<=1. The same positive-first-moment argument gives >=q_(J,K) spectral mass at this threshold for EACH of the orthogonal z_B. Therefore
    Tr[ P_K^star 1_[q_(J,K),1](S) ]
        >= c J^-96 K^-27/rho_h^2.                       (9)
The actual global positive spectrum above the energy threshold rho_h q_(J,K) has nonzero overlapping weights with this large-area family. The true spectral threshold is strictly positive for each h and K; compactness ensures the interval projection has finite rank. This is not a claim of K independent positive eigenmodes: the trace may be much smaller than one, and a single eigenmode can have several color components.

For K proportional to J, (6) gives mu_B >=c J^-62 on each actual unequal-half macro star state. If one uses only the currently available global all-scale rho_h upper (C J^5 times fixed logs), (9) is a tiny but polynomial lower, c J^-133 up to those logarithms, on positive eigenvalues at least c J^-129 up to logarithms. We explicitly do not identify the threshold or its spectrum with the global pressure edge. The previously established exact binary dephasing top tests still need the actual full pressure and positive principal cross-color distribution of the genuinely fully macro Regge corner. This packet resolves a real large-area generation and full positive-spectrum question in the SAME complete T, rather than only B=1 excitation or an unobserved model of independent stars.

Verification: UniformCrossingStarSpectrum.lean checks exact finite positive weighted Jensen and bistochastic L2 contraction, the scalar positive twirl L1/L-infinity L2 domination and paired envelopes, the finite exceptional fixed-slot lemma and promotion to uniform first-spin lower from joint/fixed-spin limits, and genuine disjoint spectral/event weight sums. It passed pinned native Lean 4.37.1 with no sorry/custom axioms. The compact two-projector CP1 asymptotic, true cell norm and H3 summability ingredients are taken explicitly from the previously proved full crossing and matched-return analytical results; the simultaneous restoration, scalar L2 measure argument and all-B promotion are supplied in sections 1-3. The complete physical star CP identities and radial forcing remain those in the previous exact original half graph proofs. No new full numerical group integration or global principal-occupation claim is made.
