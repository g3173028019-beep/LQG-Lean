[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Sharp ordinary return coefficient and uniqueness in the actual growing-h bivalent comparator

This advances growing-h-nonmacro-matched-return.md from a lower bound and a conditional matching upper to an evaluated scaling asymptotic within the actual entire **bivalent cap** sector of that true curved fixed-link preparation. Still fix any finite real γ, including ±137/500. All 24 common equator spins grow in the geometric matched-equal pattern, every longitudinal spin and every Lorentz variable are summed or integrated as in the ordinary theory. We derive a direct uniform two-loop HS upper (without assuming the previous joint two-large-spin crossing limit), and a fixed-small-loop operator-valued symbol limit. Combining these with the previously established noncancellation evaluates the normalized rate of the actual sole bivalent-cap matrix element. The full cap space also includes trivalent and four-valent states and may have substantially larger eigenvalues.

## 1. There is exactly ONE bivalent cap configuration here

By a bivalent cap we mean that at each of its 24 tetrahedra precisely two legs are nonzero, the actual fixed h_t and one slice label. The invariant is necessarily the unit bivalent singlet with equal spins. Therefore any possible active slice edge must join two link triangles having exactly the same h label. At the actual fixed tilted link there are precisely twelve equal-area adjacent triangle pairs, all of them the rank-one/rank-three matching already used. Every other adjacent pair has a strictly positive difference of its integer-scaled squared Heron areas (the minimum nonzero value is 4,726,800 in the earlier squared-length-by-3900 convention). This is now checked for *every physical adjacent pair*, not merely the twelve equal cases. At sufficiently large J all unequal labels remain unequal on the geometric rounded h family. Consequently the entire physical cap subspace with this bivalent property consists of the one unit tensor w_h up to a scalar. This uniqueness does NOT apply to arbitrary nonmacro trivalent or four-valent cap states. The preceding positive all-radial matched diagonal is the sole transition within the bivalent subspace, so its sharp rate is an optimality statement for that exact subspace, not a conjectured dominant state of the full operator.

## 2. A true uniform crossing-vector bound, including a large and j fixed

Label the ordinary two-cycle K5 vertex by root C at o, the two intermediate normals x,y of the a loop and z,w of the j loop. The only four-tag space is at C. Vectorize its two genuine invariant pairs, using the standard unitary SU2 dual, as End(V_a tensor V_j) with the ordinary Hilbert–Schmidt norm. Up to a single harmless orientation phase, its amplitude vector X_(a,j) is the invariant projection of
    (1/(d_a d_j)) ∫ φ(x,z)φ(x,w)φ(y,z)φ(y,w)
         [E_o^a† P_x^a P_y^a E_o^a] tensor
         [E_o^j† P_z^j P_w^j E_o^j] dx dy dz dw.
Here E_x is the actual minimal-K carrier isometry, P_x=E_x E_x†, φ=r/sinh r on H³, and the four normalized bivalent cups provide exactly the factor 1/(d_a d_j). This is the magnetic expression of the two genuine cycles; the vacuum edges still equal φ. The invariant projection of End is simultaneous SU2 twirling, an orthogonal projection for the Hilbert–Schmidt norm. A finite-spin orientation phase has no bearing on this norm or the squared pair in the actual transfer.

Split each actual positive vacuum edge by the normalized scalar spherical representation φ(x,z)=∫ p_ω(x)p_ω(z)dω over the ideal sphere, where p is the positive square root Poisson density. Every fixed order centered derivative of p is bounded by a constant times p, uniformly in the ideal direction. Partition the four normal variables by a smooth positive fixed-radius cell partition as in vacuum-triangle-tail.md. For a given cell i each loop node now carries a smooth nonnegative weight f_i (partition times its two crossing Poisson factors); let m_i bound it and all its required centered derivatives, choosing the product of the two Poisson factors at the real cell center times a fixed constant.

For one loop of spin a and its two cells i,k write M_i=∫ f_i(x)P_x dx, M_k similarly, and C_(i,k)=E_o† M_i M_k E_o/d_a. The genuine compact-cell two-ray kernel IBP gives ||M_i||op≤C m_i/d_a uniformly at fixed real γ, with the same bound on any translated cell. The physical Hilbert–Schmidt Cartan envelope gives
    Tr(E_o† M_i E_o)=∫ f_i(x)||T(o,x)||HS² dx ≤C m_i φ(o,i)^2.
Indeed the possible r^-2 singularity of the squared Hilbert–Schmidt envelope is integrable in the actual three-dimensional ball, while at infinity it is bounded by a constant times φ². Positivity of M_i, the HS product inequality and ||M_i M_k||≤||M_i||||M_k|| therefore imply
    ||C_(i,k)||_1 ≤ C d_a^-2 m_i m_k a_0,
    ||C_(i,k)||op ≤ C d_a^-3 m_i m_k,
with a_0=φ(o,i)φ(o,k). Both hold for every label a (including zero by the same spherical bounds). Analogous inequalities hold for the other loop with dimension d_j and spatial factor b_0.

For any matrix B in a physical spin representation V_d, Schur orthogonality applied to its singular vector expansion gives
    ∫_(SU2) |Tr(B† U B U†)| dk ≤ ||B||_1²/d .
Specifically each term of two singular-vector expansions is a product of two matrix coefficients, each having L² norm d^-1/2; apply Cauchy-Schwarz before summing their positive singular values. The supremum of the trace is at most ||B||HS²≤||B||_1||B||op. Because simultaneous SU2 twirling is an orthogonal projection, its squared HS norm on C_a tensor C_j is the integral of the corresponding product of two trace factors. Bound one by its integrated estimate and the other by its supremum, then reverse the roles. The two bounds for the twirled norm are
    C d_a^-5/2 d_j^-5/2 (prod m_i) min(a_0 sqrt(b_0),sqrt(a_0) b_0)
    ≤ C d_a^-5/2 d_j^-5/2 (prod m_i) (a_0 b_0)^(3/4).
There is no dimension factor from the root tag basis.

Restore the four actual independent positive Poisson angular integrals at the cell centers. The resulting weighted graph envelope has four cross φ edges of exponent one and four root-spoke φ edges of exponent 3/4. Every nonempty proper cut has total exponent ≥11/4. To recall the global normal-distance integrability argument for these weights, take a separated unit net in H³. The finite four-point Gromov products with a common root can be made exactly hierarchical by max-min closure: the chain ultrametric defect is bounded by a fixed multiple of hyperbolicity because there are at most four nonroot points. This produces a rooted tree metric within a fixed additive error of every distance in this tuple. Choose approximate branch points along descendant root geodesics at the hierarchical heights; thin triangles give bounded error between any two choices. Discretize tree lengths into unit bins. With fixed rooted tree topology and binned edge lengths ℓ, the number of net tuples is at most C exp(2 Σℓ), by recursively counting centers in each approximate parent sphere (the extra additive errors and finitely many branch topologies are constant). The product exponential part of the φ factors is bounded by const exp(−Σℓ weight(cut_at_ell)) times a fixed polynomial of total length, since tree distance crosses exactly the cuts separating its endpoints. Every edge length is therefore summable with margin at least 3/4 above the hyperbolic area-growth exponent two. This also handles escaping clusters, including translations of all four nodes. Uniform cell comparability of φ justifies the same envelope for the actual smooth cell integrations. The cut check uses only the physical two-plus-two graph: in quarter-units a cut containing a of the first two loop nodes and b of the other two has weight 3(a+b)+4[a(2−b)+b(2−a)]≥11 when nonempty (root excluded).

We have proved the genuinely uniform full-vector estimate
    ||X_(a,j)||HS ≤ C_γ d_a^-5/2 d_j^-5/2
for every a,j, without a joint limiting ratio, independent of the prior joint two-large-spin analytical candidate. This feeds the exact full radial sum and supplies its uniform domination d_j^(14−60)=d_j^-46.

## 3. Fixed internal loop j, large equator a: an operator-valued positive symbol and exact norm coefficient

There is a further actual limit, which removes any ambiguity in the leading measured pressure across equator ratios. Hold j fixed and let a→∞ at fixed real γ. For compact f,g on the two normal cells of the a loop, the true physical CP¹ kernel has the already established local near-ray Fourier phase k_f(z,t). Its leading geodesic symbol for the compressed two-projection integral is
    d_a E_o† M_f M_g E_o − c_γ Q_a(X_f X_g) → 0 in trace norm,
    c_γ=16π²/(1+γ²)^2,
where Q_a(F)=∫ P_(a,n) F(n)dΩ(n), probability coherent-sphere measure, and X_f(n)=∫_R f(exp_o(t n)) dt. The geodesic here passes through the fixed root o; hence the horizontal impact coordinate b in the earlier compact kernel law is zero. For clarity, this compact two-projection formula uses the TWO actual local Fourier inversions: insert E_o v(z)=sqrt(d_a)<z^n,v> in the two-kernel integral, with n=2a. Each of the two other CP¹ integration variables has local measure d²t/(π n²); each kernel contributes d_a and the compression contributes d_a. Thus scaling by d_a leaves d_a^4/n^4→1. At bounded displacement (t,s) the coherent rank-one matrix |z^n><z(s/n)^n| differs in trace norm from the rooted coherent projector by O(|s|/sqrt(n)); the local spinor phases cancel with the kernel conventions. The two-ray stabilizer IBP envelope (1+n|det(z,w)|)^-k gives integrable tails in both successive displacement variables for k>2, just as in vacuum-triangle-asymptotic.md. Applying Fourier inversion twice gives (2π)^4/[π²(1+γ²)^2]=c_γ. This proves the displayed trace-norm symbol limit at compact support. Both d_a E_o† M_f M_g E_o and the symbol have uniform operator norm O(1/d_a) (coherent resolution for the second). Hence their difference also tends to zero in HS norm multiplied by sqrt(d_a), by the elementary HS/trace/op inequality.

Using the same cell decomposition as above, insert this compact asymptotic into the actual crossing vector. With j fixed its loop matrix is finite-dimensional, and after scaling the a loop by d_a² the preceding uniform twirl bound still dominates the error at the required sqrt(d_a) HS scale. The compact symbol supplies the same norm majorants: its operator norm is at most C m_i m_k/d_a, and its trace norm at most C m_i m_k a_0. Indeed the directions of root geodesics meeting a fixed-radius ball at distance r have spherical measure O(e^-2r), and each line's integral of f_i is bounded by C m_i. The product of two such line integrals has measure bounded by the smaller of the two angular apertures, which is at most C φ(o,i)φ(o,k). Thus the dominated cell sum, including all positive Poisson rays, proves convergence in scaled HS of the complete physical vector, not only on compact normal sets.

The resulting operator-valued symbol is
    Y_(j,γ)(n) =
       (c_γ/d_j) ∫ dz dw L_n(z,w)^2 E_o^j† P_z^j P_w^j E_o^j ,
    L_n(z,w)=∫_R φ(d(exp_o(t n),z)) φ(d(exp_o(t n),w)) dt.
In other words
    sqrt(d_a) || d_a² X_(a,j) − Q_a(Y_(j,γ)) ||HS →0,
where Q_a now takes matrix-valued symbols in End(V_j). The symbol is SU2-covariant and continuous. To justify its complete restoration even at fixed finite j, observe that simultaneous twirling of Q_a(F) tensor C_j yields the matrix symbol ∫dk F(k^-1 n) U_j(k) C_j U_j(k)† whose supremum HS norm is bounded by ||C_j||HS ∫|F|. The latter has cell envelope C d_j^-5/2 a_0 sqrt(b_0) prod m_i. After restoring the four crossing vacuum factors, the weighted graph has first-loop root spokes exponent one, second-loop spokes exponent 1/2, and cross exponent one. All cuts have weight ≥10/4>2 (cut formula in quarter units: 4a+2b+4[a(2−b)+b(2−a)]). The same approximate-tree argument gives ABSOLUTE uniform summability of the full matrix symbol; compact truncation limits can therefore be restored continuously.

This symbol is positive definite, not just numerically nonzero. First impose common positive compact truncations χ_R on all four normal variables, identically one on B(o,R). Its truncated symbol can be written
    (c_γ/d_j) ∫_R² dt ds χ_R(ℓ_n(t))χ_R(ℓ_n(s))
              E_o† M_(t,s,R)^2 E_o ,
    M_(t,s,R)=∫ dz χ_R(z) φ(d(ℓ_n(t),z)) φ(d(ℓ_n(s),z)) P_z^j ,
where ℓ_n(t)=exp_o(t n). Indeed the squared line integral in L_n is exactly the two such integrations, and at compact support Fubini gives the displayed positive square. The cutoff symbol is therefore positive, and the uniform summability above preserves positivity in its limit. For strict positivity choose t,s in fixed small neighborhoods of zero and z near o. For the FIXED finite j, E_z† E_o is uniformly close to identity there. The expectation of M_(t,s,R) on any unit vector E_o v is bounded below by a positive constant on those neighborhoods for all large R. Its squared norm is bounded below by the square of this expectation (no invalid operator-square monotonicity). Thus the truncated positive symbol has a uniform positive contribution, preserved in the limit. All of this uses actual vacuum spherical links and minimal-K projector kernels; it is not a hypothesis of positivity of the full spin-foam transition.

Finally for a continuous finite-dimensional matrix symbol Y the coherent overlap kernel gives
    d_a ||Q_a(Y)||HS²
      =∫ dn dm d_a [(1+n·m)/2]^(2a) Tr(Y(n)†Y(m))
        →∫ dn ||Y(n)||HS² ,
because that exact scalar kernel has unit mass in m and is an approximate identity. With the scaled HS convergence above we obtain the exact fixed-j coefficient
    d_a^5 ||X_(a,j)||² → B_(j,γ) := ∫||Y_(j,γ)(n)||HS² dn >0 .
Since Y is covariant the integrand's matrix norm is constant on the sphere, but no closed form of this finite-j constant is assumed. Our uniform all-size bound gives B_(j,γ)≤C d_j^-5. In the j=0 limit this is the earlier positive vacuum-triangle coefficient in the same normalization.

## 4. Sharp full-radial return of the one true bivalent channel and its limitations

The actual matched nonmacro diagonal, with its proven orientation positivity and true complete radial sum, is
    <w_h,T_h w_h> = (prod_e d_(a_e)) Σ_j d_j^14 prod_e ||X_(a_e,j)||²
over the twelve true matching edges. In the physical scaling d_(a_e)/J→α_e>0, all a_e grow. Divide each factor by its proper power and apply dominated convergence in j using the uniform d_j^-46 envelope proved above (not an unverified exchange of a high-spin asymptotic with an infinite sum). This gives the sharp coefficient
    lim_(J→∞) J^48 <w_h,T_h w_h>
       = (prod_e α_e^-4) · C_γ,
    C_γ=Σ_(half-integer j≥0) d_j^14 (B_(j,γ))^12  ∈(0,∞).
Thus the previously positive lower bound for the true full diagonal is also its exact asymptotic rate; changing the common macroscopic boundary area ratios changes this measured leading coefficient by precisely the indicated product within this matched family. The bivalent subspace is one-dimensional, so there is no hidden larger bivalent eigenmode with different labels. Its compressed transfer eigenvalue has this exact rate, and ||T_h|| is at least that scale.

This is genuine normalization-rate evidence for a complete physical growing-h nonmacro channel in a true curved fixed-link boundary family. The ordinary full spectral radius may be much larger, as trivalent and four-valent slice configurations and all their couplings are still present. Also the generic separated equator windows need not contain this special equality pattern. The result cannot convert the existing macro-window upper to a normalized obstruction: their exponents and domains do not yet yield a strict comparison. It neither proves a dominant phase nor refutes continuum propagation. It does, however, settle the optimal scale and leading coefficient of the actual bivalent comparator, not merely a selected radial vacuum term.

MatchedReturnSharpPressure.lean checks exact uniqueness of the equal-area adjacency matching, weighted graph cuts and exponent arithmetic; matched-return-sharp-cuts.py independently verifies these finite data. The complete physical CP¹ operator limit and uniform cell integrability, ordinary positive matched pair sewing and final dominated full-radial asymptotic are analytical proofs, not claimed as a complete Lean derivation of Lorentzian EPRL.
