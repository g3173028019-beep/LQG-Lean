[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A growing actual spatial cut with positive finite volume density in the original bare positive tree-disk amplitude

CP16 continuum #342. Strengthen the preceding isolated branching-center thermodynamic limit into a true extensive physical spatial-cut geometry. Grow a comb-shaped triangulated disk with n actual degree-three centers; each center is a genuine fully internal K5 vertex type in the original D*C_m spin foam, with one actual side leaf and two spine seams. Keep fixed m>=10, fixed physical G and one sufficiently small fixed positive gamma for the finite volume witnesses. Integrate every real side branch label, normalized intertwiner and internal base face using the original complete amplitude. The resulting true compact transfer and marked stationary law give the original complete normalized finite-graph spatial-cut volume per center converging in probability to a finite strictly positive constant. This is a spatial noncollapse and extensive quantum-volume result on a genuine growing cut, not a fixed-total-volume continuum/Einstein propagator or Lorentzian proper-time statement.

## Genuine comb disk and common spacelike cut

Let n>=1. The base spine triangles are (0,i+1,i+2), i=0,...,n-1. Attach an actual new leaf triangle (i+1,i+2,n+2+i) to each outer spine edge. Attach end leaves (0,1,2n+2) and (0,n+1,2n+3). This is a simple triangulated polygonal disk with no interior vertices and a dual comb tree. Every spine triangle now has exactly three actual interior diagonals, all side and end leaf triangles have degree one, and the actual native counts are 2n+2 base triangles and 2n+1 free interior metric diagonals. Join it to one disjoint genuine cycle C_m. Every spine triangle generates m four-simplices with all five tetrahedron nodes internal, while the leaves have three interior tetrahedron nodes. As before no exterior mark is inserted anywhere on the internal diagonals. The true native complex has growing independent physical metric lengths and original face/tetrahedron variables. The complete absolute convergence from #338 covers it at every finite n. Lean independently checks a smaller native incidence sample n=2,m=6: 36 cells, 66 internal tetrahedra, 48 exterior tetrahedra and five independent interior edges. The analytic moment theorem uses m>=10.

Fix one true rim vertex V. The actual spatial cut D*V consists of exactly one tetrahedron above every base triangle, (t,V); hence it has n center tetrahedra and n+2 leaves, all actual internal tetrahedra of the original complex, sharing genuine triangular faces. It is a three-ball (the cone over D), not merely a collection of independently chosen local measurement labels. There exists an admissible finite flat Lorentzian reference in which this is a common strictly spacelike affine cut for each n,m, in the same construction as #339: choose generic convex polygon coordinates containing the origin in two complementary strictly spacelike planes P=(epsilon x,x,0,z), Q=(0,u,v,0), with all chosen rim vertex y coordinates nonzero; epsilon is sufficiently small and positive at each finite complex. At zero epsilon the spatial projection of any tetra containing three base points and one rim point is affinely independent by that nonzero y condition. Every tetra containing two base and two rim points also has nonvanishing projected spatial determinant for generic choices: it is a nonzero polynomial in those vertex coordinates (e.g. in the two base projected xz and two rim projected xy coordinate planes one can exhibit four affinely independent points), and there are finitely many of the native tetrahedra. The open strict convexity/containment conditions allow avoiding their finite zero sets. Then choose epsilon small enough that all tetra Gram forms remain positive. Full four-simplex determinants are nonzero in complementary P,Q, exactly by the base triangle and rim-edge radial independence; the whole convex free sum is genuinely embedded as in #339. The indicated cut lies in the common three-plane spanned by P and the selected rim vertex vector, and is strictly spacelike by its nondegenerate tetrahedra. We do not fix these geometric lengths in the quantum coefficient or claim shape-regularity uniform in n. This verifies that the measured true tetrahedra indeed form one possible native spacelike cut, rather than attaching volume operators to unrelated abstract nodes.

## Exact original comb transfer with every side branch summed

Use the complete zero-exterior law of #340 and the notation u(j), C(j,k,l) of #341. The same original diagonal face weights are split into two equal factors d_j^(m/2) at their actual two incident base triangles, not changed. The side-leaf p is forced by the physical invariant to equal its diagonal spin l (and its bivalent index unique). Therefore summing the actual side label at each center gives the original transfer
\[
 B(j,k)=\sum_l u(l) C(j,k,l)\ge0 .
\]
The relevant C is the complete genuine q=3 center weight, with its entire original shared four-leg normalized intertwiner trace and actual independent p sum. B is real symmetric under the two spine seam exchange (the actual invariant-slot permutation and its unitary action preserve the trace, relabeling the original path graph); no arbitrary nonnegative coefficients are substituted. The two actual end leaves provide the true vectors u. Thus the full original comb coefficient is
\[
 Z_n=\langle u,B^n u\rangle .
\]
Absolute convergence at every finite graph and the positive trace law prove this equality with every actual original inner spin present.

For its quantitative bound, use the full true four-valent center dimension estimate from #341:
\[
 C(j,k,l)\le C_m \min(a,b,c)^{m+1}\max(a,b,c)^{2-m},
 \quad u(l)\le C_m c^{1-m},
\]
where a=d_j,b=d_k,c=d_l. Assume a<=b by symmetry. Sum over c<=a, a<c<=b and c>b separately. In the first interval the product majorant is c² b^(2-m), giving O(a³ b^(2-m)). In the second interval it is a^(m+1) b^(2-m) c^(1-m); since m>2, the tail from a has sum O(a^(2-m)), again O(a³ b^(2-m)). In the third interval the product is a^(m+1)c^(3-2m), summing to O(a^(m+1)b^(4-2m)), at most O(a³ b^(2-m)) since (a/b)^(m-2)<=1. Therefore
\[
 0\le B(j,k)\le C_m a^3 b^{2-m}
                \le C_m \max(a,b)^{5-m}.
\]
This estimate retains all original full four-valent invariant dimensions and all unbounded side labels. It proves B compact Hilbert–Schmidt for m>=10 (in fact m>=7 suffices for this unmarked claim) and the stronger row estimate O(d_j^(1-2(m-5))) for its squared row norms exactly as in #341. The vacuum row is strictly positive: take l=0, then for j=0 or k=0 the native SU(2) constraint forces the remaining center p equal to the sole active diagonal spin. Its genuine center vertex reduces exactly to the positive active triangle projection integral; the true vacuum leaf is positive. Hence B(0,j)>0 for every j and B(0,0)>0. Its actual compact nonnegative real symmetric matrix has a unique positive normalized Perron eigenvector psi, positive spectral radius rho, and absolute spectral gap theta<1 by the strict-vacuum-row compact argument already given in #341. The positive actual leaf u belongs to l² and <psi,u>>0. So the partition normalized by rho^n tends to <psi,u>²>0, and the stationary spine label chain has the true Markov transition
\[
 P(j,k)=B(j,k)\psi(k)/(\rho\psi(j)),\qquad \pi(j)=\psi(j)^2 .
\]

## Actual quantum volume marks on the cut and their finite second moment

The actual cut tetrahedron of each center t*V has four physical flux legs with labels p,j,k,l and its original finite Gauss space. Given that actual label tuple, its true operator-insertion density from #340 is V_3^m/tr(V_3^m). A local spectral volume measurement uses its standard positive intrinsic operator V_geom=kappa_gamma sqrt(|Q|), i.e. the intrinsic tetra flux cubic, not a new graph-embedding prescription. Its maximum eigenvalue is bounded by C(1+max labels)^(3/2). Treat the simultaneous outcome nu of this actual cut measurement as a mark on the genuine spine link (j,k), with its additional physical internal side l and base p. The unnormalized mark measure is exactly its original center trace weight times its spectral probability (trace of the spectral projector with V_3^m) and the true u(l) leaf factor; its total weight is B(j,k). This is not a postulated mark distribution. The states of different center tetrahedra, conditional on the measured actual spin labels, multiply across their genuine separate base-triangle traces, with all original connections carried by the diagonal labels. Thus the complete joint spectral measurement of these distinct commuting local tetra-volume operators is the positive marked Markov/spin law obtained from these original weights.

For the squared-volume moment of its genuine mark, the factor at fixed tuple is bounded by a constant times max(a,b,c)^3 (ordinary angular momentum operator norm; p<=sum of incident spins by native invariance). More generally let B_r be the same summed positive weight with an extra factor max(a,b,c)^r, r<=3. In the first two intervals of the preceding split, multiply by b^r; in the third interval the tail exponent becomes 3-2m+r, and its bound is a^(m+1)b^(4-2m+r), still at most a³ b^(2-m+r). Hence
\[
 B_r(j,k)\le C_{m,r}\max(a,b)^{5-m+r}.
\]
For m>=10 and r<=3, this is bounded by C max(a,b)^-2 and therefore Hilbert–Schmidt. In particular the stationary complete mark's true second moment is finite because
\[
 \mathbb E[\nu^2]\le C\rho^{-1}\langle\psi,B_3\psi\rangle<\infty .
\]
The actual stationary mark average mu=E[nu] is strictly positive. Choose the same fixed sufficiently small positive gamma as #340: the finite tuple j=k=l=p=1/2 has positive weight, since all its true local normalized center Gram eigenvalues and leaf coefficient remain positive there. The actual four-half-spin center Gauss space is dimension two with Q²=(3/16)Id, hence every center volume outcome in this tuple is the fixed nonzero kappa_gamma(3/16)^(1/4). Under the stationary law its probability is positive because psi(j),psi(k)>0 and the original side weight is positive. On the actual all-zero tuple the true volume is zero. This establishes nonzero mean and variance at fixed physical Planck normalization, without changing gamma with the arm length or choosing a prescribed classical inner tetra metric.

The other actual tetrahedra on the same physical cut are exactly the n+2 leaf tetrahedra. Their native two nonzero-spin-leg plus two zero-leg Gauss tensors force every triple grasp to contain a zero angular momentum leg; hence the intrinsic volume operator vanishes identically there. The genuine total intrinsic cut volume is therefore precisely
\[
 V_{\rm cut,n}=\sum_{a=1}^n \nu_a,
\]
with one actual center tetrahedron per term. This is not a nonlocal volume proxy or a chosen subcollection that omits nonzero leaf volumes.

## Stationary and complete finite-graph volume-density law of large numbers

Under the true stationary spine chain P, marks on distinct transitions are conditionally independent given the spine labels, by the exact original separate trace product. Let g(j)=E[nu_a|j_a=j] and g_*(k)=E[nu_a|j_(a+1)=k] for the outgoing and incoming ends of a stationary transition. Jensen gives both centered L²(pi) norms at most sqrt(Var nu), finite by the true mark moment proof. For r>=1, conditioning on the two transition ends and using the intervening stationary transitions gives the exact connected mark correlation
\[
 \operatorname{Cov}(\nu_a,\nu_{a+r})=
 \langle g_*-\mu,\ P^{r-1}(g-\mu)\rangle_\pi .
\]
The P unitary equivalence to B/rho and its genuine gap bound it by theta^(r-1)Var(nu), whether or not marks at neighboring links share auxiliary internal labels. Thus the stationary variance of mean cut volume is O(1/n) by summing the geometric correlation series, and V_cut,n/n converges to mu in stationary L² and probability.

It remains to transfer this statement to the exact original normalized **finite** comb coefficients with both true end leaves, not silently assume they are already stationary. In the stationary marked chain the unnormalized path weight is product B based on its actual mark entries times end factors psi(j0)psi(jn)/rho^n. Therefore the exact finite original law is its tilt by w(j0)w(jn), with w=u/psi>=0, divided by the stationary expectation of that tilt. Since w belongs to L²(pi) (indeed sum pi w²=||u||²), this denominator equals <w,P^n w>_pi and tends to <w,1>_pi²=<u,psi>²>0. For any stationary events with probability tending zero, truncate w<=M at both endpoints: the bounded part contributes at most M² times the event probability, and the error from either endpoint tail is at most ||w 1_(w>M)||_2 ||w||_2 by positivity, stochastic l² contraction and Cauchy–Schwarz. The latter tends to zero uniformly in n as M→infty. Thus the finite-network probability of every fixed-deviation volume-average event also tends to zero. In other words the original complete normalized finite EPRL boundary coefficient satisfies the genuine physical-cut result
\[
 \frac{V_{\rm cut,n}}{n}\xrightarrow[n\to\infty]{\mathrm{probability}}
    \mu,\qquad 0<\mu<\infty,
\]
at fixed m, fixed G and the chosen fixed positive gamma. The finite-law law of large numbers is in probability; no unproved uniform finite-law high-moment estimate is needed for that transfer.

This yields a genuine extensive positive physical spatial cut volume and finite local quantum fluctuations across arbitrarily many distinct true interior-edge stars of the original amplitude, including repeated degree-three fully internal K5 center types and their complete independent unmeasured label variables. It is a stronger noncollapse result than the single-center limit, because the density of actual nonzero-volume tetrahedra in the large state stays finite. It is still an extensive-volume spatial family: it does not prove a shape-regular refinement of one fixed-physical-volume continuum region, a Lorentzian proper-time Hamiltonian, or dominance of this boundary coefficient in general full boundary states.

Lean EPRLTreeDiskVolumeDensity verifies the native comb and true physical cut incidence, the genuine two-leg zero-volume leaf versus four-leg center separation, and the independent marked transfer inverse-power and finite second moment budget. Full spectral, quantum insertion, covariance and finite-law LLN arguments are analytic consequences of the previously proved original projected integrals and absolute pointwise amplitude.
