[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine small asymmetric color block: complete CP compressed dynamics, strict Perron occupation, and source-free full positive spectral weight

This is a more concrete result on the ORIGINAL complete ordinary 24-cell Lorentzian EPRL transfer, not a separate finite toy operator. We extend the real complementary-interior-star coherence factorization from one prepared bivalent input to arbitrary states of a physically specified small color block. The exact full-Foam matrix compression has dimension 6724 (for the fixed integer star spin B=1), retains EVERY actual compatible shape tag and EVERY unobserved radial/group history, and is a compact self-adjoint CP map after transporting its distinct half-color spaces. Its actual positive principal subspace must occupy the unequal-half excited color block with a strictly positive J-uniform lower. Its shared-radial cutoff has controlled J^-48 K^-45 tail while keeping the full internal coherent sums. We then deduce strictly positive spectral weight of a particular genuine asymmetric-color exterior ket in the FULL original unmeasured operator at a quantitative positive energy threshold. This does not identify that spectral weight with the global top or with the fully macro Regge color pair, and it does not assert full model equivalence to the compressed block.

## 1. The actual 6724-dimensional color compression of the ordinary transfer

Retain exactly the pointwise mirror R disk and its other half S, the original true h matched family of the real curved Regge metric at ordinary fixed gamma (including 137/500), and the previously defined integer-rounded h. The actual matched bivalent half input u0 belongs to one fixed shared seam s. For fixed positive integer B (we specialize to B=1 for the finite small block) recall the two actual internal rank-two star colorings:
    star5 edges: (1,5),(4,5),(5,7),(5,13);
    star9 edges: (1,9),(8,9),(9,11),(9,13).
All matched edges keep their true common equator colors a_e; every nonmatching edge not in the chosen star is zero. Every shared seam spin remains the same s. Each of the four active half cap tetra carries genuine spin labels (a_e,a_e,B,B); retain its entire Gauss-invariant tag space, not only a crossing-generated vector. For all large J, a_e>=B. The exact pair-coupling intersection then has dim=2B+1 at each active tetra; the other eight half cap tags are bivalent and unique. Thus for integer B=1 each entire excited half-color block H_5^e,H_9^e has dimension 3^4=81. Define the genuine physical HALF color subspaces
    H_5=C u0 direct_sum H_5^e,
    H_9=C u0 direct_sum H_9^e.
Each has dimension 82. The unitary J:H_5->H_9 is the genuine k=g c relabeling of the half disk used in complementary-interior-star-coherence.md, identity on u0, and the full slot-transport unitary on the excited tag spaces.

Inside the whole original Hilbert space S_2(H_s), choose the literal rectangular COLOR block
    W = H_5 tensor conjugate(H_9) = HS(H_9,H_5).           (1)
This has dimension 82^2=6724. In the ordinary physical cap counting basis it is the DIRECT SUM of four ORIGINAL full spin-label blocks: bivalent/bivalent; star5/bivalent; bivalent/star9; star5/star9. In every block all actual spin-intertwiner tags are retained. Thus this is not a projection to a one-dimensional coherent shape, or an artificial triangulation. Projection P_W on the full ordinary Hilbert space is exactly the usual finite-dimensional external label compression. We study its actual matrix P_W T_h P_W, with NO cutoff on original internal radial spins, actual side identities, virtual labels or Lorentz integrations. Its powers are of course compressed powers, which we do not identify with the original unmeasured full powers.

In the whole actual phase-adjusted mirror channel Phi=F T_h F, the bivalent and all selected star full input/output labels have the same seam s, and F is a scalar there. Therefore the actual physical compression of T_h and Phi are unitarily the same on W. We transport the right half by J, so that X in S_2(H_5) corresponds to X J^dagger in W. The next sections prove that in THIS actual transported cone the original whole matrix compression is CP and has an excited principal component. Its transported positive density is generally an ordinary asymmetric physical cap vector, not necessarily positive in the original untransported whole mirror cone.

## 2. Exact complete half factorization for arbitrary input and output in the small color family

The one-step proof of complementary-interior-star-coherence.md initially fixed u0 as incoming half ket. The same exact isolation holds for every matrix entry between ANY two half color patterns in H_5, now allowing star5 on both incoming and outgoing cap with arbitrary entangled shape tags.

In R the twelve actual flags and all 21 sides are as previously listed. Removing the seven matched edges and the four star5 edges leaves a connected graph on all nine remaining vertices (including every shared seam vertex). Every edge of this graph has BOTH slice colors zero for every pair of half-colors in H_5. Hence the genuine side Gauss constraint forces a single common radial r on all those nine vertices and all six shared seam vertices. If both half-colors are bivalent, the graph also connects vertex5 and its radial is r. Otherwise the radial at vertex5 obeys its actual finite side inequalities (its difference from r is at most 2B, including the incoming/outgoing B,B case). That radial and EVERY true internal side tag are completely summed at this fixed shared datum. Star side tags when both external sides have B need not be bivalent or trivalent; we do NOT discard their actual four-valent tag multiplicity.

The two matched seam edges (4,7),(8,11) carry identical true a color. Their cut-side invariant tags alpha,beta belong to the SAME four-leg side space (a,a,r,r). The other four cut sides are the genuine unique vacuum-exterior radial cups. The actual passive cut cell (8,9,11) on matched edge (8,11) is unaffected by either star5 incoming or outgoing color. Both its other side tetrahedra are the forced bivalent radial cups (r,r). Its two cap tags are the unique bivalent caps, so its entire true integrated amplitude is a fixed real scalar G_r(beta), independent of incoming/outgoing star5 colors and shape tags. There is no coupling through any other free internal side tag because the two nonmatched sides of this passive cell each have a one-dimensional physical invariant space.

Thus the H_5-to-H_5 compression of the COMPLETE half amplitude at the shared datum (r,alpha,beta) has exact matrix factorization
    A^5_(r,alpha,beta)=F_r(alpha) G_r(beta),              (2)
where F_r(alpha) is now a FULL MATRIX on H_5, not just a vector from one fixed incoming ray. All choices of star5 incoming/outgoing color (0 or B), every cap shape entry, the entire finite radial at 5, all internal intertwiners, all original remaining orientation signs and weights, are included in F_r. The passive factor is independent of that sum.

Apply the exact same half relabeling k=g c used in the previous coherence proof. It exchanges two matched cut edges and exchanges the two interior stars, preserving the true fixed equator h data and matched colors. Because every external color is integer, the actual side parity law makes every contributing radial spin carry the same integer/half-odd parity; this remains true when both caps at the star carry B. In canonical local order the complement swaps D,E, costing epsilon_r per actual cell; twelve cells give epsilon_r^12=1. The four inactive cut cup reversals give epsilon_r^4=1. Internal slot permutations cancel across both occurrences of each genuine internal identity, even when the star side tag now has higher rank (we use the full identity). The two matched cut tag bases are chosen by true exchanged slot transport, and all external cap tags are carried by J. The internal magnetic orientation factors in the pointwise mirror formula depend on integer external colors and interior radial parity with the same rank-degree pattern; k preserves them. Thus the identical no-residual-sign audit from the previous packet applies for all entries, not just u0 input. In the physical real transported conventions,
    J^dagger A^9_(r,alpha,beta) J=F_r(beta) G_r(alpha).   (3)
This includes the entire coherent internal half radial sum at vertex9, which is just the relabeling of vertex5. The full external composition of F and G never treats these two internal sums as independent actual Kraus labels.

The original fixed shared-index formula on W now yields for arbitrary complex input X in S_2(H_5)
    Psi(X) := [P_5 Phi(X J^dagger) P_9] J
      = sum_(r,alpha,beta)
             F_r(alpha) G_r(beta) X
             (F_r(beta) G_r(alpha))^dagger
      = sum_r C_r X C_r^dagger,                         (4)
where P_5 and P_9 are the ordinary half-color orthogonal projections onto H_5 and H_9, so X->P_5 X P_9 is the orthogonal Hilbert-space projection P_W, and
    C_r = sum_alpha G_r(alpha) F_r(alpha).
The last equality is finite at fixed r by the identical matched cut tag space and the real G. The true externally fixed color/shape half-index square summability justifies the shared scalar/tag rearrangements, and the radial tail below controls the whole finite matrix norm. Thus (4) is an honest CP formula for the actual entire transported small compression, with all internal coherent histories of the original model. It is not obtained by declaring a radial-zero summand CP. By the original ordinary full self-adjointness, orthogonal physical compression and this unitary transport, Psi is itself self-adjoint on the genuine 82-dimensional HS algebra. Hence its Hilbert-space norm is its positive edge, and its positive principal eigenoperator exists.

In particular (4) is stronger than an entrywise positive transition: it acts on arbitrary entangled complex cap ket coefficients in the ENTIRE 6724-dimensional color compression. For example the expectation of the original full T on any ket of the form x tensor conjugate(J x) with x in H_5 is nonnegative by the proved CP structure. This assertion is about those physical unequal-half color combinations, not about the Hilbert operator spectrum of all T.

## 3. Genuine shared-radial tail control and the complete small pressure scale

We apply the previous bounded-residual theorem matched-equator-bounded-residual-optimal-rate.md to the same full original operator. On W every unmatched external edge color has dimension <=2B+1 (B=1 gives dimension<=3) and all matched colors remain a_e comparable to J. Both original external cap colors of every matrix entry lie in that actual nonmacro bounded-residual tube. Its independent all-physical side-contracted estimates give an absolute radial shell summation bound proportional to J^-48 sum_{R>=1} R^-46 for fixed B, where R is the minimum true radial dimension. The connected unmatched graph constraints bound the spread of all fourteen radial dimensions by 26(2B+1). The constants depend on fixed B, actual h ratio cone and ordinary finite gamma. These were bounds after actual integrated vertices and finite normalized side contractions, not assertions about absolute addition of prematurely expanded virtual terms.

Let Psi_K retain shared physical radial dimensions d_r<=K in (4), and retain the ENTIRE allowed interior sums for each r including the possible r_5 or r_9 exception. Since every contributing shared index here has a common r on its seam, both original half radials have the common value there. If d_r>K then the minimum true radial dimension in the full band is at least K-26(2B+1). Choose K>52(2B+1) to compare this with K/2. Restricting the previously established positive norm majorant to this subset of true radial shell data gives
    ||Psi-Psi_K|| <= C_(B,gamma) J^-48 K^-45,             (5)
by integral comparison of sum_{R>=K/2} R^-46. This is a uniform actual shared-cutoff tail for the original complete physical small-color matrix, keeping the same complete group integrations and internal coherent half sums. It is not a cutoff on individual internal labels interpreted as independent Kraus terms.

The original cap-reversal self-adjointness preserves this common shared-radial cutoff; thus Psi_K is also self-adjoint, in addition to obvious CP from (4). The bivalent-to-bivalent scalar D_h is the same exact full one-band matched comparator. At large J, D_h comparable to J^-48 by matched-return-sharp-pressure-coefficient.md. Consequently
    c_gamma J^-48 <= rho_W:=||Psi|| <= C_(B,gamma) J^-48.  (6)
The upper is directly the full bounded-residual compression norm bound (our actual W is a subspace of that physical tube). Analogous lower from the r=0 contribution and upper by the same full absolute majorant hold for every Psi_K containing shared r=0. We do not require computing these constants numerically to prove the strictly positive asymptotic ratio in the next section. Equation (5) shows that this concrete 6724-dimensional matrix can be approximated using a shared radial cutoff whose relative tail is algebraically decaying with K independently of J in its matched large-h regime, unlike the full 7.24e56-dimensional macro target's enormous aggregate-budget test. No actual numerical finite Lorentz matrix diagonalization is claimed here; the complete original small block and its spectral conclusions can already be established analytically.

## 4. A strict occupied unequal-half excited block of EVERY actual positive principal of this compression

Set B=1, so H_5=C u0 direct_sum H_5^e. Write Q_e for the orthogonal 81-dimensional excited half-color projection. Let Y>=0, ||Y||_2=1, Psi(Y)=rho_W Y be ANY normalized positive principal operator of the actual complete small compression. There is no assumption of simplicity. Write
    y=<u0,Y u0>,   q=||Q_e Y Q_e||_2.
Both are nonnegative, y<=1. Positivity of Y gives the block-Gram inequality
    ||Q_e Y |u0><u0|||_2^2 <= y q
as follows by the positive 2x2 block contraction factorization and HS Cauchy (the scalar y is the HS norm of its one-dimensional diagonal block). The HS norm decomposition therefore yields
    1= y^2+2||Q_e Y |u0><u0|||_2^2+q^2 <=(y+q)^2 .
In particular y+q>=1 and
    ||Y-y X0||_2^2 =1-y^2 <=2q,
where X0=|u0><u0|.

Take the actual real normalized excited shape w in H_5^e generated from u0 at shared r=0 as in the proven unmeasured coherence packet, and X_e=|w><w|. It is a unit HS test in the entire excited color block. From (4) and the exact r=0 forced interior routing previously proved, the genuine offdiag scalar
    mu=<X_e,Psi(X0)>_2 >= c_(B,gamma) J^-48 >0           (7)
for all sufficiently large J at fixed B. This is the ordinary complete matrix compression coefficient, not a partial radial lower on a sign-indefinite sum. In fact every cutoff Psi_K containing r=0 has the same lower because the C_r total sum is CP. Put beta=mu/rho_W. It satisfies 0<beta<=1 and is uniformly bounded below by c_(B,gamma)/C_(B,gamma) using (6).

Test the actual positive principal equation in X_e:
    rho_W <X_e,Y>_2
       = y mu + <X_e,Psi(Y-yX0)>_2
       >= y mu -rho_W ||Y-y X0||_2.
Since X_e lies in the excited block, 0<=<X_e,Y>_2<=q. Thus
    q >= beta y - sqrt(2q) >= beta(1-q)-sqrt(2q).         (8)
This elementary exact inequality already forces a quantitative positive excited color weight:
    q >= beta^2/32.                                     (9)
Indeed if q<beta^2/32 then sqrt(2q)<beta/4, beta q<=q<beta/32 and the right side of (8) exceeds (23/32)beta while q<beta/32, impossible. The native compressed_perron_excited_floor checks this cleared scalar argument without square roots by using e^2<=2q.

Consequently under the actual unitary transport from S_2(H_5) back to the ordinary physical W, EVERY such positive principal vector has squared Hilbert mass at least
    ||Q_e Y Q_e||_2^2 >= beta^4/1024 >0
on the SINGLE genuine unequal-half full color block star5-B on R and star9-B on the other reflected half. Both halves keep the entire 81-dimensional tag spaces. The lower holds uniformly in large J for fixed B using (6)-(7). It also holds with the analogous uniform constant for every truncated Psi_K containing r=0; these are still complete internally summed physical matrices. Norm convergence (5) in the fixed 6724-dimensional space allows a positive principal subsequential limit, with the same conclusion. No assumption on exact rank, top simplicity, or convergence of individually normalized eigenvectors is used.

This is an actual strict positive-principal color occupation theorem for a concrete small original physical color compression, rather than merely applying a spectral diagnostic. The eigenvector is of the complete compressed matrix P_W T_h P_W and belongs to the ordinary cap Hilbert space. The positivity cone is the transported small asymmetric HS cone, not a claim that this vector is a positive observable on the original whole mirror algebra. Its top edge supplies a real variational lower rho_h>=rho_W for the ordinary full T_h, but compression need not commute with T_h. Therefore we DO NOT call this the global source-free principal projector. Its specific nonzero excited occupancy also is not the fully macro Regge target (every unmatched edge remains bounded here). This is the precisely scoped small-color spectral problem solved without a hypothetical finite replacement of ordinary radial dynamics.

## 5. A genuine full unmeasured positive spectral weight for the same actual asymmetric ket

The compressed-block CP structure gives a new statement about the ORIGINAL ordinary global T_h itself, without imposing W at ANY intermediate step. Let z=w tensor conjugate(Jw) denote the physical asymmetric unit ket used in (7); let x0 be the actual full bivalent input. On these external kets the true compression equals the corresponding full T_h matrix entries. Since the matched phase is common, and X_e is positive in the transported algebra,
    <z,T_h z>=<X_e,Psi(X_e)>_2>=0,
    |<z,T_h x0>|=mu>=c_gamma J^-48.
Thus ||T_h z||>=mu by actual full self-adjointness. Unlike the previous one-step offdiag result, we have now established the sign of this particular actual full diagonal matrix element as well, by the genuine complete exchanged-tag CP structure. We do NOT need strict positivity of that diagonal.

Let S=T_h/rho_h be the original entire self-adjoint contraction and let nu_z be the normalized positive spectral measure of this actual ket on [-1,1]. Write b0=mu/rho_h>0. The true full first and second moments obey
    int lambda dnu_z >=0,        int lambda^2 dnu_z >= b0^2.
Let P1=int_{lambda>0}lambda dnu_z and N1=int_{lambda<0}(-lambda) dnu_z. Then P1>=N1 and, since |lambda|<=1,
    b0^2 <=int lambda^2 dnu_z <=P1+N1<=2 P1.
For q0=b0^2/4, P1<=q0+nu_z([q0,1]). Therefore
    || 1_{[q0,1]}(S) z ||^2 = nu_z([q0,1]) >= b0^2/4.    (10)
This is a quantitative NONZERO POSITIVE spectral-weight statement about the true actual source-free full transfer, not just its absolute spectrum or compressed positive mode. It identifies actual full positive eigenvalues at least rho_h q0=mu^2/(4rho_h) carrying an asymmetric half-color shape component. The original full operator is compact, so this positive threshold projection has finite rank at fixed h. The proof does not assume the positive spectral top actually appears in this projection's occupied components; q0 may be small.

As an intentionally weak but entirely physical uniform consequence, the established unflagged all-scale full norm upper for comparable h gives rho_h<=C J^5 (a polynomial-log factor can be carried as needed from its full dyadic shell bound). Together with mu>=c J^-48 this yields actual positive full spectrum weight >=c J^-106 up to the corresponding logarithms, on eigenvalues at least c J^-101 up to logarithms. These estimates are not claims about the sharp full norm, and they are far below the positive spectral edge in general. Formula (10) with the actual unknown rho_h is the meaningful exact bound. This gives a genuine finite-positive-pressure channel in the original full unmeasured spectral distribution of the introduced asymmetric geometric excitation.

Every original even/adjacent-depth return of z correspondingly satisfies
    <z, (S^(2k)+S^(2k+1))/2 z>
         >= (b0^2/4) q0^(2k) (1+q0)/2 .
The original positive spectral evolution here leaves W completely unrestricted at all intermediate slices. It is consequently more than a statement about powers of the small CP compression or just the one-step nonzero coefficient. It may still vanish as k grows. Determining whether the ORIGINAL GLOBAL positive principal projector (at eigenvalue exactly rho_h) occupies either this asymmetric color block or the fully macroscopic curved Regge color pair remains outstanding.

## Verification

SmallAsymmetricStarPerron.lean proves arbitrary input exchanged shared-tag Kraus factorization into one congruence (with the entire internal sums retained in the matrix F), positivity of that full small-color map on every positive matrix, the quantitative q>=beta^2/32 Perron scalar bound, and the finite spectral positive-threshold moment statement, extended to the actual Hilbert spectral measure in the analysis. Its targeted native stock Lean 4.37.1 check passed with no sorry or extra axioms. The companion replay verifies the actual passive cut isolation and inactive graph for all four incoming/outgoing combinations (bivalent or star5; likewise star9), and the exact rank 82^2 at B=1. Actual full group integrals, earlier J and radial shell bounds, CP summability and the original infinite Hilbert spectral calculus are analytical ingredients precisely stated here. The achieved strict principal occupation is on the literal physical small color compression; the original global transfer has the positive spectral weight (10), not a claimed global top occupancy.
