[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Linear spin cost for all finite initial true original Lorentzian volume jets on one fixed-defect tower

The previous unbounded-clock control proof used the actual D-growing extreme t_D coefficient for each fixed chosen derivative order r; the required old driver spin n_0(r) was not quantitatively bounded. Here use the already certified actual full angular D=6 fixed-defect increasing-inner-spin path. In every order 1<=r<=M the true local original commutator ad_H^r(V) has a nonzero selected finite-core matrix entry, with spin scales n>=C M, ONE common scale apart from three bounded starting phases. The proof is a trace over the true seven-dimensional angular transition products, not a replacement of H by seven-state dynamics. This improves the quantitative driver-jet input. It does not yet bound the algebraic jet order of the desired D~j tagged regular orbit, nor prove a fixed-resource regularity probability or unrestricted elapsed-time domain.

## 1. Turn the true original chronological commutator into a real volume trace finite difference

Use precisely the full-rank actual 7x7 original Lorentzian angular block of `ks-qsd-actual-fixed-defect-infinite-volume-history.md` (note its determinant residue 5959517) and its reverse cyclic pair schedule. Each step uses two genuinely new nested real arcs, has only one removable two-arc parent, preserves D=6, and increments the sum of the three small true inner spins by 1/2. Thus at step s their average is n+s/6. The large inner spin equals their sum minus 6. The three phase offsets about their mean, up to permutations of small rays, are

    phase 0 : (0,0,0),
    phase 1 : (−1/6,1/3,−1/6),
    phase 2 : (−1/3,1/6,1/6).

Every step has actual invertible ordinary T block E_s for all sufficiently large current n, with the other source/target signed levels actually retained. These bounds hold uniformly on the three fixed shift patterns even at deep existing histories, because the true local current inner spin contractions do not depend on previous passive radial depth. No spectral measurement of a prior state is used. Write P_s=E_(s−1)...E_0, P_0=I. Let V_s be the actual local unsigned AL volume on that genuine chosen angular fiber (not a restricted angular endpoint line). In a word of r genuine H actions, reaching the real maximum-grade 2r terminal history forces the r genuine forward T blocks by its unique two-arc parent chain, regardless of where one V insertion occurs. Consequently the true finite-core selected block of ad_H^r V is, up to the common sign convention,

    P_r sum_(s=0)^r (-1)^s binom(r,s) P_s^(-1) V_s P_s.

Take the ordinary finite-dimensional trace after multiplying by P_r^(-1). All P_s invertible, so cyclic trace gives precisely (+ or −) Delta^r Tr V_s starting at s=0. Thus a nonzero scalar finite difference guarantees a nonzero actual original finite-word commutator matrix, even when its complete angular vector is not known. No commutation of V_s with E_s was assumed; trace cyclicity is exactly what eliminates the intervening inverses. For a start in phase 1 or 2 simply begin at that existing genuine chronological history, whose actual inner n differs by at most 1/3 from the common chosen initial n. Lower commutator orders cannot reach this terminal graph grade.

## 2. True fixed-D=6 volume trace and its first anisotropic coefficient

For clarity absorb the fixed positive eta^(3/2) and orientation normalization into the volume unit. At mean small spin n, write the actual small colors n+delta_i, sum_i delta_i=0; big color 3n−D, D=6. Choose recoupling cut pairing small ray 0 and the big ray, and the other two smalls. Then a=n+delta_0, b=3n−D, c=n+delta_1, d=n+delta_2. The true cut lower v=b−a and upper U=c+d satisfy U−v=D, with other triangle inequalities strictly separated at large n. The seven-dimensional signed matrix has real positive Jacobi phase and bonds for k=1,...,D, t=v+k,

    h_k² = [((a+b+1)²−t²)(t²−(b−a)²)
            ((c+d+1)²−t²)(t²−(c−d)²)]/(4t²−1).

It is the actual original four-ray signed cubic (the factor four and actual volume calibration just change the common positive A below). These bonds divided by n² tend to 4 sqrt(3) sqrt(k(D+1−k)); the limiting signed Jacobi matrix has simple levels including the exact isolated zero and paired positive, negative nonzero levels. The true odd-dimensional phased signed Jacobi matrix always has one exact zero. Thus for bounded delta the six nonzero roots and their unsigned positive square roots of the normalized signed matrix are analytic in x=1/n near zero (simple eigenvalue perturbation with the consistent +/- square-root germs). The total positive volume trace divided by n is analytic in x; its expansion coefficients in delta through degree x^r are polynomials of degree <=r, because the true normalized polynomial and rational bond factors have this property and square roots and analytic trace compositions preserve it.

The volume trace is symmetric in the three small labels. To justify this symmetry for the analytic expressions as well as for actual half-integer labels: permuting the actual three spins is a unitary relabeling of the invariant tensor angular spaces, changing at most the overall signed cubic orientation, which has symmetric spectrum. The characteristic polynomials in this fixed cut have rational coefficients in the small colors, since their tridiagonal determinant recurrences use only the squared Heron bonds. For any independent sufficiently large integer small colors their equality follows from the actual recoupling and D=6, and the same fixed cut is valid (the triangle inequalities above are automatic once the individual small colors exceed D+1). Clearing denominators gives a polynomial identity on an infinite independent integer grid, hence identically. This extends the symmetric spectrum to the analytic expressions used here. No physical fractional spin outside the allowed lattice is used in the final assertion.

The linear centered delta contribution to a symmetric coefficient vanishes; the only centered quadratic dependence at second order is kappa sum delta_i². To determine its actual coefficient choose delta=(0,y,−y), preserving cut endpoints, a,b,U,v, t. Then all exact squared bonds change only by multiplying with (1−4 y²/t²). Consequently

    h_k(n,delta)/h_k(n,0) = 1−y²/(2 n²)+O(n^(-3)),

uniform at the fixed D,k. If Q_0 denotes the limiting normalized signed cubic, the normalized signed matrix differs at order 1/n² by −(y²/2n²) Q_0. Analytic trace of the square roots of the six nonzero absolute roots is homogeneous of degree 1/2 in this scalar perturbation, so its change at that order is −(y²/4n²) A, where A>0 is the leading normalized volume trace. Restoring the factor n, and using sum delta_i²=2y², gives

    F(n,delta)=Tr V(n,delta)
       = A n + B + [C − (A/8) sum delta_i²]/n
                     + sum_(m>=2) c_m(delta) n^(-m).

This expansion is convergent for all three fixed phase offsets when n is sufficiently large. There are uniform constants L,R such that |c_m(delta_phase)|<=L R^m by the usual Cauchy estimate on a common nonzero analytic t-disk. The actual phases above have squared deviations 0,1/6,1/6. Hence their 1/n coefficients C_p are (C,C−A/48,C−A/48). Their Fourier decomposition for omega=exp(2 pi i/3) has both nontrivial coefficients equal to A/144>0. This small, explicit anisotropic volume curvature is essential: the affine leading volume law alone has all finite differences of order >=2 zero. The higher Laurent coefficient sequences also have three-phase Fourier expansions with the same exponential coefficient bounds up to fixed constants.

## 3. Quantitative finite-difference estimate for all r with n at least linear in r

Use h=1/6 and real n>0. For integer m>=1, a third root of unity xi, and order r>=1, the genuine discrete Fourier finite difference has the exact Laplace integral

    S_(r,m)(n,xi)
       = sum_(s=0)^r (-1)^(r−s) binom(r,s) xi^s/(n+hs)^m
       = 1/(m−1)! integral_0^infty t^(m−1) e^(−nt)
                                     (xi e^(−ht)−1)^r dt.

This follows from the elementary Laplace formula for integer inverse powers and the finite binomial identity. For the two nontrivial xi, |xi e^(−ht)−1|²=1+e^(−ht)+e^(−2ht)<=3, so

    |S_(r,m)(n,xi)| <= (sqrt 3)^r n^(-m).

For m=1, compare to (xi−1)^r/n and telescope the difference of integer powers; |(xi e^(−ht)−1)−(xi−1)|<=h t. It follows that

    |S_(r,1)(n,xi)−(xi−1)^r/n|
       <= r h (sqrt 3)^(r−1) n^(-2).

For the trivial mode xi=1, use |e^(−ht)−1|<=1 to bound every higher-m term by n^(-m); for m=1 the stronger h t bound gives

    |S_(r,1)(n,1)|<= h^r r! n^(-r−1).

For r>=2 the affine terms A(n+hs)+B vanish exactly under Delta^r. The leading nontrivial Fourier pair of the 1/n coefficient at starting phase p is

    (2 A/144) (sqrt 3)^r cos(5 pi r/6 + 2 pi p/3)/n.

Among the THREE actual p=0,1,2 at least one has absolute cosine >=1/2 (indeed the sum of their squared real parts for a unit phase equals 3/2). All remaining terms in the Laurent expansion and trivial Fourier mode cost, in units (sqrt 3)^r/n, at most

    C_1 r/n + C_2/n + C_3 (h r/(sqrt 3 n))^r.

For the tail, simply sum the Cauchy-bounded series of higher-m coefficients using the exact integral bound for each Fourier mode; absolute convergence is uniform at n>2R. The affine cancellation and exact k! bound do not rely on an asymptotic with r held fixed. Choosing n>=K(1+r) for a sufficiently large constant K independent of r,j, the total error is <A/288 in these units. Thus at least one of the three actual starting phases has nonzero Delta^r F, with absolute bound >=(A/288)(sqrt 3)^r/n. Their starting mean n values can differ by at most 1/3 because they are consecutive real path locations: choose the same large old center and use its first or second pair to obtain the alternate phase, and apply the uniform estimate at that phase's actual n. For r=1 the affine difference A/6 dominates the O(1/n) difference of the three phase values at large n, so nonzero independently. Restoring the fixed eta^(3/2) volume factor is harmless and exact.

Together with section 1 this proves genuine nonzero local ad_H^r(V) of the complete originally prescribed E/T on the full unbounded ordinary history core for ALL 1<=r<=M with a common n>=K(1+M), at most three actual near-stretched seed phases, and end fibers at most 2M+4 arc depth beyond the chosen seed. The quantitative determinant bound applies to every step on this route without truncation or any varying physical Immirzi parameter. Spin cost is linear in the desired finite jet order.

## 4. Relevance to true autonomous driver initial data and resource boundary

In each order r choose actual angular eigenvectors in the two genuine graph fibers with a nonzero selected commutator matrix element (they form full bases; the trace argument guarantees some). Its lower ad_H orders have zero entry exactly by graph degree. All r>=2 coherences have zero true mean H contribution because their grade difference exceeds 2. At r=1 the nonzero [H,V] matrix element implies unequal actual volume eigenvalues and a nonzero true H matrix element between them. Choose the coherence's phase quadrature giving zero ordinary real H mean and nonzero first derivative of V. This is precisely the earlier true initial-data triangular Jacobian mechanism, now with a LINEAR bound on the source spin needed for a given maximum derivative order. Order zero is supplied by a diagonal population variation between two different true volume eigenvalues. An independent real energy coherence can tune the negative mean as in the previous control construction.

There is no need to insist these distinct control directions belong to separate driver spins: use the finite span of all their chosen true states, at most O(M) dimensions, a baseline density strictly positive diagonal on this span and small Hermitian off-diagonal coordinates (and the diagonal redistribution). Distinct r have different graph-grade differences, so their coherence directions are linearly independent, with nonzero lower-triangular jet response. Each finite density is an allowed convex ensemble of genuine finite-support preparations. If needed an exact pure driver on the active Hilbert tensored with the already proved passive old-middle commuting multiplicity can purify this finite density; actual H and V act trivially on that passive factor, so no new driver dynamics is inserted. No bound on passive internal area or preparation cost is claimed.

For each such active driver, its full initial support now has inner n+O(M)<=C n, true D=6, hence actual volume <=C eta^(3/2) n. A finite set of such fixed-order control coordinates therefore fits a linear active-volume budget per driver in the order M, rather than the previous unspecified large n_0(M). At fixed tag ell²=eta*j and q drivers a necessary scale for this method remains q n≲const j^(3/2), and global negative-energy/coherence band concentration and a quantitative upper bound on the tag's needed M(j) are different conditions. In particular the previous algebraic volume-projector tagged word may entail very high degree; no assertion is made that the actual regular D~j terminal construction already fits M≤c j^(3/2)/q. This is a direct verified control-input improvement, not that unresolved macroscopic success result, nor a claim about evolved proper-time first-rate domains.

**Verification boundary.** This source imports the previously checked genuine fixed-defect all-fiber determinant and the genuine increasing-spin driver scales. The small Lean leaf checks the exact phase variances, Fourier coefficient and three-phase squared-real-part identity. The actual non-erasing maximum-grade trace reduction, true Heron analytic-symmetry expansion, convergent Laurent/Laplace finite-difference bounds and genuine coherence-Jacobian consequences are mathematical proofs above, not new fitted Hamiltonians or full graph cutoffs.
