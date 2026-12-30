[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Sharp area-speed spectrum of the true leading marked ALM dynamics

The through-star cut has a nonzero two-time commutator on a genuine bare-plus-one-loop preparation. We can now calculate its **whole initial velocity spectrum**, not merely its initial covariance. Although the original area difference at unbounded graph depth is unbounded, the velocity of that area in the controlled high-spin clock has a sharp finite operator norm, a semicircle law on the physical initial preparation, and distinct speeds at different faces even on a flat regular lattice of tetrahedra. This result comes from the actual special-loop angular marks and contact order; one cannot read it off from the old return spectrum of the dust Hamiltonian.

## 1. Factorization of the full leading commutator into a physical collective shift

Use the marked-word scaling and original fixed-core assumptions of alm-dust-true-area-two-time-fluctuation-and-retarded-port.md, for the product self-adjoint realization of the signed nonrotational-dust ALM Hamiltonian [1702.01688 (I.16)-(I.19)](https://arxiv.org/pdf/1702.01688). It is enough first to work on a single fat rigid tetrahedral star; hbar is included in the leading frequency generator
   G = ell I + sum_u d_u (S_(u,Y_u)+S_(u,Y_u)^*),
where the real d_u can be chosen positive by the angular source phase and r_u=d_u^2 is the earlier true graph-opening rate. Crucially, the star carries the whole marked Peter-Weyl angular space, so area operators can take the initial Hamiltonian mark Y_u to modes not parallel to it.

Let A be the *unclipped* limiting grouped area displacement at face i: on each finite old-original-contact word sum its actual signed spin-two magnetic operators M_(i,l) on the incident ends; other ends contribute zero. This blockwise direct sum of finite self-adjoint matrices has the usual square-integrability domain and the finite-word vectors are an operator core. It has integer-valued block spectra. It is emphatically not evaluated by assuming uniform-in-depth convergence of the unbounded finite-k cut. The last section supplies a reconstruction from actual bounded measurements in the valid order of limits.

For an append on u incident on i, the new slot records its signed endpoint M_(i,u). For u not incident on i write M_(i,u)=0. On the finite core,
  [A,S_(u,Y_u)]=S_(u,Z_u),      Z_u=M_(i,u)Y_u.
Previously present slot charges commute past the append, including across the permitted exchanges of disjoint input contacts. The removal relation [A,S_(u,Y_u)^*]=-S_(u,Z_u)^* follows by adjunction. At every incident wedge the genuine spin-two marginal gives <Y_u,Z_u>=0 and ||Z_u||^2=s2=13/10, including the minus right action at a return endpoint. A key geometric feature is that the three incident appends have orthogonal ranges: on the old germ i the last endpoint is uniquely identified by the highest contact order. Two different u,v both containing i cannot be final on the same word class. This remains true when the history elsewhere has commuting disjoint wedges, and without declaring all six wedges to be free. An append of any normalized fixed angular mark on the same u is isometric since the terminal contact determines its unique parent and its magnetic integration is over the independent new loop.

Accordingly
  sigma^2=s2 sum_(u incident i) r_u,     T=(1/sigma) sum_(u incident i) d_u S_(u,Z_u)
gives T^*T=I and
  D = i[G,A] = i sigma (T^*-T).                                                 (1)
The factor T is built out of the **actual area-differentiated Hamiltonian modes**. Its range always increases total loop depth by one. In particular the intersection of all ranges T^n is zero, as a vector in that intersection is orthogonal to every finite-depth cutoff. Thus T is a pure isometry, not merely a contraction. One direct decomposition uses W0=ker(T^*), P=I-TT^*. For any v, telescoping gives v=sum_(m=0)^(N-1) T^m P(T^*)^m v + T^N(T^*)^N v. The latter are decreasing range projections converging strongly to zero by the intersection test, and these summands are orthogonal. Hence T is the unilateral shift on ell^2(N) tensored with this genuine wandering angular space W0.

Both Omega and the one-loop physical Y_w of the preceding state lie in W0: the first has no terminal contact, and for Y_w the only possible i-terminal contraction is against Z_w perpendicular to Y_w. Thus every normalized (Omega+zY_w)/sqrt(1+z^2) probes exactly the vacuum measure of this shift, for ANY real z. A many-loop evolved state need not have that vacuum measure.

## 2. Geometry-dependent spectral speed, norm bound and physically reachable endpoints

After multiplying depth-n coefficients by a unit phase i^n, (1) is the usual half-line Jacobi operator of off-diagonal weight sigma. The sine transform of its half-line basis sends the first vector to sqrt(2/pi) sin(theta), theta in (0,pi), and multiplication by 2 sigma cos(theta) represents the Jacobi operator. Therefore the full marked leading-area velocity has purely absolutely continuous spectrum
  [-2sigma,2sigma],
and its law on each unit wandering state, in particular the original bare-plus-one-loop preparation, is
  rho_i(v)=sqrt(4sigma^2-v^2)/(2 pi sigma^2) on this interval.
The first nonzero even moments are sigma^2, 2 sigma^4, 5 sigma^6, 14 sigma^8, 42 sigma^10. In contrast the original *Hamiltonian* return law involves a free sum of three classical convolutions, not this semicircle. The removal of nonincident wedges here is exact in the limiting COMMUTATOR because they add no i-endpoint, not an assumption that the full Hamiltonian lacks those terms.

The edge is operationally sharp, not just an upper bound. For M>=1 take the normalized marked packet v_M=(M+1)^(-1/2) sum_(n=0)^M (-i)^n T^n Omega; each term is a finite superposition of actual angular contact words. One directly obtains
  <D>_(v_M)=2 sigma M/(M+1),     ||(D-2sigma)v_M||^2=3sigma^2/(M+1).
There are only the two endpoint deficits at 0,M and the one genuine outgoing edge at M+1; choosing the conjugate phases approaches the other edge. For each FIXED M its normalized lift is in the original common selected positive physical space by the finite magnetic lift and converging Gram, so the later measurement procedure can approach either endpoint. No exact normalizable eigenstate at the endpoint and no arbitrary original-sector velocity cap at finite k are asserted.

Since G is bounded, preserves the finite-word core, and [G,A] extends to the bounded (1), it preserves Dom(A) in its graph norm. Indeed approximate any vector in Dom(A) by core vectors and close the identity AG=GA+[A,G]. By the same argument and its convergent power series, exp(-i tau G) preserves Dom(A); on that domain, closure of the integrated derivative gives
  A(tau)-A(0) = integral_0^tau exp(i sG) D exp(-i sG) ds,
  ||A(tau)-A(0)|| <= 2 sigma |tau|.
The difference extends boundedly to the whole leading marked space even though A is individually unbounded. The estimate is about the difference of two Heisenberg operators and does NOT say a pair of projective area outcomes has a hard classical travel cutoff. For example on the bare A Omega=0 it does imply <A(tau)^2> <=4 sigma^2 tau^2 in the quadratic-form sense, consistent with the independently established iterated long-scaled-time escape of the true area. It does not upgrade to a finite nonzero macroscopic dust time.

In the unit Kuhn tetra chart the independent actual graph-rate law gives (r_01,r_02,r_03,r_12,r_13,r_23)=gamma (1,2,1,3,2,1). The limiting four area-speed bandwidths are therefore controlled by sigma_i^2/gamma=(26/5,39/5,39/5,26/5). Equal calibrated macroscopic flat metrics do not require equal speeds for the distinguishable cuts at this microscopic fluctuation scale.

## 3. Measurable recovery with no unbounded finite-k convergence assumption

Choose bounded real b_R with Lipschitz constant at most one, equal to the identity on [-R,R]; the usual symmetric clipping suffices. For fixed R and fixed nonzero delta, the genuine bounded area difference
  D_(k,R,delta)= [ U_k(delta)^* b_R(B_i) U_k(delta) - b_R(B_i) ] / delta
uses actual finite dust time delta/sqrt(k). Its full bounded continuous spectral tests converge after k->infinity on each specified marked input: every power is a finite ordered sum of the bounded two-time products already controlled, and the common fixed-R,delta norm permits polynomial approximation. At fixed R, delta->0 is now an ordinary norm limit in the marked Hilbert space to D_R=i[G,b_R(A)]. This order of limits does not differentiate an uncontrolled unbounded finite-k expectation.

The D_R have a uniform bound even as R grows. Decompose the terminal angular mark Y_u=sum_m Y_(u,m) by its five physical endpoint eigenvalues m, and note
  b_R(A)S_(u,Y_(u,m)) = S_(u,Y_(u,m)) b_R(A+m).
The differences b_R(A+m)-b_R(A) have norm <=|m|. Across all distinct pairs (u,m) of incident wedge and endpoint label, the last appended slots are orthogonal; their norms scale by ||Y_(u,m)||. Thus the whole creation side of this commutator on v has norm squared <=sum_u d_u^2 sum_m m^2||Y_(u,m)||^2 ||v||^2 =sigma^2||v||^2. The annihilation side is its adjoint up to sign, so ||D_R||<=2sigma uniformly. On every fixed finite word, D_R=D for large enough R because all before- and after-action A spectra lie in [-2(depth+1),2(depth+1)]. Therefore D_R->D strongly; all bounded continuous spectral tests on this common compact interval converge. The limits k->infinity, then delta->0, then R->infinity produce the semicircular spectral law and the finite packet edge test from the **bounded genuine** measurements. A diagonal on any countable preselected dense family of tests is possible. No all-depth finite-k operator-norm estimate, exact finite-k semicircle, or particular fixed-Planck limit has been assumed.

Finally this determines the full uncertainty budget of the normalized port in alm-dust-true-area-two-time-fluctuation-and-retarded-port.md. On its z<0 preparation, N=1+z^2, d_w^2=r_w, kappa=-2 z d_w s2/N, Q=A/sqrt(kappa). Here <D^2>=sigma^2 as just proved, <A^2>=z^2 s2/N, <AD>=-i z d_w s2/N, and the real symmetrized cross covariance vanishes. Consequently
  Var(Q) Var(dot Q) = (1+z^2) [sum_(u incident i) r_u]/(4 r_w) > 1/4 .
In particular matching one oscillator's initial width and ordered slope in that preparation did NOT prepare its minimum-uncertainty vacuum. The exact additional spread is carried by real angular channels. In the one-star spectral input this is a positive measurement and a specific obstruction to overinterpreting the earlier relative phase; it does not rule out differently selected physical preparations. The actual area-velocity bandwidth, unlike the state-dependent normalization for the two-time response, is set by the geometric source rates.

**Verification.** ALMDustAreaVelocitySpectrum.lean proves that the last germ-label is well-defined on the genuine disjoint-contact interchange quotient and distinguishes distinct incident terminal wedges, computes half-line moments through order ten, the two Kuhn rate sums, the uncertainty budget identity and endpoint-defect algebra. The Hilbert-space action, Wold/sine decomposition, bounded difference theorem and iterated original-clock readout use the analytic argument above. No unrestricted continuum Hamiltonian claim follows.
