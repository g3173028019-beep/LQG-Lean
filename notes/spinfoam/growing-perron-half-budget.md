[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Growing-h actual Perron half-state: weighted full-cap tail and uniform entropy growth

Use the original pointwise-fixed mirror 24-cell link transfer on any genuine comparable, matched, reflected exterior h family already constructed. Write H=floor(log2 J); all exterior spin dimensions are comparable to J. Let S=Phi/rho_h in its exact actual reflection-phase Hilbert-Schmidt vectorization, with true pressure lower rho_h>=cJ^-48, and let Y>=0 be ANY positive principal HS tuple, S Y=Y, ||Y||_2=1. Such Y exists for the actual compact CP map, possibly with a degenerate principal eigenspace. Its exact stationary half-density is D=direct_sum_s Y_s². We give a uniform growing-h bound on the physical weighted color-budget tail and entropy of this actual state; no uniform channel gap, classical shape concentration, or intermediate measurement is assumed.

## 1. A weighted half-cap budget using the true common seam

In an ordinary half-cap basis state let I=sum of the 15 interior edge floor(log2(2j+1)) and C=sum of the 6 common seam edge logs. Define K=2I+C. This is the actual full slice log-budget of a cap with the SAME color list on both halves, not an altered color weight on the dynamics. For an actual general paired matrix index the common seam has exactly one color list s, and the true full log-budget is

    M_full = I_left+I_right+C = (K_left+K_right)/2.

Thus if both half matrix indices have K>L, the original full state has M_full>L. Let Q_L be the true half-cap orthogonal projection to K<=L, with all physical invariant tags and all s included. The doubly high HS corner (I-Q_L)Y(I-Q_L) is consequently an orthogonal component of the original complete full cap exterior tail, without assuming the two internal color lists match.

## 2. Positivity strengthens the physical half-state tail

The exact absolute cap shell estimate in absolute-spin-pressure-calibration.md gives the true full cutoff P_L at M_full<=L:

    ||(I-P_L)Y||_2 <= ||(I-P_L)S|| <=
      C0 J^45 (1+H+L)^B 2^(-L/9) =: e(H,L),

using S Y=Y and the actual matched lower. This is the full endpoint tail of the genuine eigenstate itself; there is no eigenvector of a truncated operator here. The explicit reflection phase changes only the seam block signs and commutes with these color projections.

Decompose the genuine positive operator Y in its ordinary half space relative to Q_L vs I-Q_L:

    Y = [A B*; B C0],   A=Q_L Y Q_L,   C0=(I-Q_L)Y(I-Q_L).
 
Both diagonal corners are positive Hilbert-Schmidt. Their HS norms a,c are at most one; c<=min(1,e(H,L)) by the true averaged full color budget identity above. Positive block factorization gives B=C0^(1/2) V A^(1/2) for a contraction V on their supports. Schatten Hölder with exponents 4,infinity,4 gives

    ||B||_2² <= ||C0||_2 ||A||_2 = ca.

This finite or infinite positive-block factorization requires no unbounded inverse. It applies also to the whole direct sum, by considering the ordinary positive HS operator on the direct sum of actual half spaces. Since the common seam is a genuine block label, both high cutoffs operate at the same s in each matrix element. Therefore

    Prob_D(K>L) = Tr((I-Q_L) D) = c²+||B||_2²
      <= 2 min(1,e(H,L)).                                    (1)

The important difference versus a one-index-only tail is that K can weight the interior colors twice without overcounting the common seam. The PSD principal property is crucial: for an arbitrary Hermitian subprincipal vector, an off-diagonal high/low corner does not obey this bound.

## 3. The real seam triangles reduce the half rank at fixed K

The six boundary edges of the actual R half disk lie in the following UNIQUE boundary triangles:

    (3,7)  in (1,3,7),    (3,11) in (1,3,11),
    (4,7)  in (4,5,7),    (4,12) in (4,12,13),
    (8,11) in (8,9,11),   (8,12) in (8,12,13).

Each has exactly one seam edge and two internal edges; only (1,3),(12,13) are shared by two such triangles, and every other internal edge occurs at most once. This is the actual poset-link disk of PointwiseMirrorFullTransfer, checked directly in GrowingPerronHalfBudget.lean, not a substitute cubic graph.

For the actual invariant cap tensor at a boundary triangle, the four spins (its exterior puncture, the seam edge and its two interior edges) obey the ordinary compact polygon condition. Thus d_seam<=d_h+d_int1+d_int2, and its log is <=H+log-bin(int1)+log-bin(int2)+O(1). Sum the six true inequalities, using the incidence multiplicities:

    C<=2I+6H+O(1).

On K=2I+C<=L this implies

    I+C <= 3L/4+3H/2+O(1).

At a fixed actual 21-coordinate half log tuple the number of spin choices is <=const*2^(I+C). There are at most (1+L)^21 such tuples. The twelve physical invariant tag ranks are collectively bounded by the product of the twelve fixed exterior half dimensions, <=const*J^12. This ordinary fusion-pair bound does not require the cap to be regular. Hence the actual rank of Q_L obeys

    rank Q_L <= const J^(27/2) (1+L)^21 2^(3L/4).            (2)

The ordinary reflected half cutoff had an exponent I+C and no joint control. Equations (1)-(2) use the real counted seam exactly once, and physical half matrix positivity, to improve the true principal-state localization estimate.

## 4. Uniform growing-h principal entropy

For a fixed sufficiently large B1, put L0=ceil(405H+B1 log2(2+H)). Then J^45 2^(-L0/9) at most a fixed inverse power of (2+H), because J<2^(H+1) and 405=9*45. From (1), for integer u>=0,

    Prob_D(K>L0+u) <= const (1+u)^B 2^(-u/9),

with a constant uniform in J and Y, after absorbing all H-polynomials by B1. Summing this tail gives the actual mean

    E_D[K] <= 405H+O(log(2+H)).                               (3)

In particular at any fixed small alpha<1/9, the positive weighted tail beyond L0 has uniformly finite exponential moment: E_D[2^(alpha (K-L0)_+)]<=C_alpha. This is a growing-h statement about the genuine stationary half-state, not just the fixed-h finite entropy already established in perron-half-density-tail.md.

Dephase only for the following entropy UPPER ESTIMATE, in the ordinary orthonormal physical half spin/tag basis. If p_b are those diagonal probabilities of D, its intrinsic von Neumann entropy satisfies S(D)<=H(p_b); this is the usual entropy increase on taking the diagonal (eigenvalue probabilities majorize diagonal probabilities) (valid for countable trace class by the scalar concavity/spectral decomposition argument). Group the real p_b by the integer K. The Shannon chain rule and (2) give

    H(p_b) <= H(K)+E_D[log rank Q_K]
             <= H(K)+(27/2) log J+(3/4)ln(2) E_D[K]
                        +21 E_D[log(1+K)]+O(1).

For a nonnegative integer variable with mean m, its Shannon entropy is at most log(m+1)+1: compare to the geometric probability law of that same mean, or use nonnegativity of relative entropy. The case m=0 is trivial. Jensen also bounds E log(1+K)<=log(1+m). With (3) and H log 2<=log J the genuine complete principal half density therefore satisfies

    S(D) <= (1269/4) ln J + O(ln(2+ln J)).                    (4)

The coefficient is 27/2+(3/4)*405=1269/4. Constants depend on the fixed matched comparable family, gamma and established shell-margin constants but are uniform over normalized PSD principal directions in that family.

This upper bound is not a computed thermodynamic entropy, entanglement area law, or proof that the principal state is geometrically coherent. Its scale is deliberately conservative and follows from the true established unrestricted pressure lower and noncompact tails. In particular it remains valid absent any uniqueness or uniform spectral gap at growing h. No dephasing is done to the original Kraus map or its stationary density: it is used only as a mathematical upper bound on its actual entropy.

## Verification

GrowingPerronHalfBudget.lean checks the exact real seam triangle incidences, the six compact polygon log-budget summation, the shared-seam true double-high support inequality, cleared half rank budget and entropy exponent. The positive HS block, full cap tail, and countable entropy inequalities are analytic as above. This is a short source-free principal-state consequence of the already proven full unmeasured EPRL transfer, not another geometric boundary variant.
