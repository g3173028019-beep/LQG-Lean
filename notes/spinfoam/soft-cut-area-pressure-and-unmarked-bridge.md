[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual cut-area source flow: nonzero seam perturbations, near-spectrum geometry and removal to the unmarked endpoint

This is a bridge from the positive cut-zero reflection sector to the ORDINARY fully unmarked transfer, through a controlled physical cut-area insertion. It does not change any Lorentzian vertex, face weight, compatibility condition or longitudinal spin sum. For finite source the intermediate cut colors are not fixed: ALL actual nonzero seam excitations are retained with their physical observable weight, and the source-free endpoint is precisely T_h. The results are (i) quantitative *second-order* nonzero-cut correction and leakage, (ii) an exact spectral-pressure/physical-area sum rule and a near-peripheral area concentration bound, (iii) explicit joint removal of the source to the unmarked endpoint, and (iv) a genuine h=0 source response that is not Taylor analytic at zero, despite operator norm continuity. The exponentially small source-removal regime and the area-localizing positive-source regime are distinguished; no unproved interpolation of Perron shapes or positivity at zero source is claimed.

## 1. Actual observable insertion, not an altered spin-foam vertex

Let P=P_C be the cut-zero projection of cut-zero-reflection-infinite-cp-and-resolvent.md for the six genuine seam edges of the actual link. Let A be the actual positive cut area, in spin units, diagonal on the physical cap labels:
    A(m)=sum_(six cut edges e) sqrt(j_e(j_e+1)).
For fixed nonzero Barbero-Immirzi and Planck area units the ordinary physical dimensional factor is just absorbed into the coefficient of the source. Thus P=1_(A=0). Define
    D_tau=exp(-tau A/2),       T_tau=D_tau T_h D_tau,    tau>=0 .
Between bands the operator D_tau^2=exp(-tau A) is a genuine seam-area observable insertion; the two outer end factors are its half factors. Therefore T_tau^k is exactly the actual ordinary k-band transfer with that measured SOFT source, including every compatible intermediate slice label, every shape tag, every radial spin and normal. It is NOT the fully unmarked k-band transfer except at tau=0. Nor is it a hard positivity projection on spins for finite tau. The full source-free endpoint is T_0=T_h; the infinite-source limit is P T_h P embedded in the full cap space.

These cut area eigenvalues have a physical parity gap in the sectors where the cut-zero space is nonempty. At each of the twelve R cap triangles the sum of doubled incident spins including h is even. Summing over R, every internal slice edge is counted twice and the six actual cut edges once. Thus sum_(e in C) 2 j_e equals sum_(t in R) 2h_t modulo two. If the cut-zero sector exists, the latter is even (in particular on the actual separated integer-rounded h family). On every nonzero admissible cut label either some spin is at least one, with area at least sqrt(2), or at least two distinct spins are one half, with total area at least sqrt(3). Therefore
    A|_Q >= a_* I,     a_*=sqrt(2),          Q=1-P .
Only a lower bound on the excitation gap is used; existence of a one-spin-one state in every fixed h is not required.

T_tau is compact self-adjoint by the true full compact T_h and bounded D_tau. The map tau->T_tau is norm-continuous including zero: D_tau->I strongly with uniform norm one as tau decreases to zero, and multiplying a compact operator on either side gives norm convergence. At infinity, writing R_tau=Q D_tau Q and R=||R_tau||<=r_tau=exp(-tau a_*/2), D_tau=P+R_tau converges in norm to P. In particular
    ||T_tau-P T_h P|| <= 2 rho_0 r_tau + rho_0 r_tau^2 .
This simple estimate includes ALL nonzero cut colors. Use the established actual positive cut-zero compact channel Phi=P T P, positive top eigenvalue rho_C=||Phi||>0. It is nonzero at h=0 and on the true separated growing-h geometry, with rho_C>=c J^-64 there. Write rho_0=||T_h|| and rho_tau=||T_tau||.

## 2. Physical spectral pressure is monotone and logarithmically convex

For tau'>tau, T_tau'=D_(tau'-tau) T_tau D_(tau'-tau). The filter is a contraction, hence rho_tau is nonincreasing with tau. Its POSITIVE spectral end is also nonincreasing (Rayleigh quotient and contraction of vectors) and is >=rho_C by the true cut-zero positive preparation. Both endpoints converge in the norm sense above; in particular rho_tau decreases from the full unmarked rho_0 to exactly rho_C, and rho_tau never vanishes. This is a positive structural bridge even if the extremal eigenvalue of unmarked T is occupied by a negative branch.

There is an exact stronger property: f(tau)=log rho_tau is convex on [0,infinity). For complex z with positive real part use the analytic bounded family D_z T_h D_z. On any strip a<Re z<b, a>0, the two boundary norms are exactly rho_a and rho_b: D_(a+i t)=D_a U_t with U_t=exp(-it A/2) unitary, commuting with D_a, so the two imaginary factors act as unitary left and right multipliers of T_a. Apply the scalar three-lines theorem to every unit-vector matrix element and take its norm supremum to get rho_((1-theta)a+theta b)<=rho_a^(1-theta) rho_b^theta. Norm continuity extends this to a=0. This is a statement about the ACTUAL operator norm under physical source insertion, independent of positivity of T.

A further exact physical response follows. At tau>0 the family is norm differentiable and
    T_tau' = -(A T_tau + T_tau A)/2 ,
where these products have their genuine bounded extensions because A D_tau is bounded. Any eigenvector u of T_tau with nonzero eigenvalue lambda lies in the domain of A, since u=lambda^(-1)D_tau T D_tau u and D_tau maps into that domain. At a unit extremal eigenvector (lambda=+/-rho_tau),
    <u,T_tau' u> = -lambda <u,A u>.
Using the local touching inequality rho_(tau+h)>=|<u,T_(tau+h)u>|, the one-sided derivatives of the convex f obey
    -f'_+(tau) <= <u,A u> <= -f'_-(tau).
This handles crossings, sign competition and degeneracy without pretending to have an isolated analytic branch. In particular at almost every tau>0, f differentiable, EVERY actual extremal eigenvector has physical area expectation a(tau)=-f'(tau). Since f is convex decreasing with the finite endpoints above, its exact integrated response is
    integral_0^infinity a(tau) dtau = log(rho_0/rho_C) .           (1)
Thus the area cost of restoring the nonzero cut spectrum and the relative full/zero-seam spectral normalization are linked by a real sum rule. At a simple analytic nonzero eigenbranch the same calculation gives d(log |lambda|)/d tau=-<A>, but (1) requires no simplicity. For every tau>0 the chord inequality of convexity yields the explicit pointwise bound
    <u,A u> <= log(rho_0/rho_C)/tau                            (2)
for every actual extremal eigenvector at that source.

On the SAME reflected separated growing-h on-shell family the established true upper rho_0<=C J^-1/288 polylog J and genuine cut-zero lower rho_C>=c J^-64 give
    0 <= log(rho_0/rho_C) <= (64-1/288) log J + O(log log J).
Accordingly (1) controls the total seam-area response budget by O(log J) and, at every fixed tau>0, limits extremal mean cut area to O(log J) even though the 24 true equatorial areas grow linearly with J. This is a genuine statement about the whole softly weighted Perron spectrum, not a claim that the unmarked Perron vector at tau=0 has this small area.

In fact rho_0=rho_C iff the full T has some extremal unit eigenvector in the cut-zero subspace (one direction follows by taking a positive maximizing eigenvector of the compact cut-zero CP compression and saturating the full norm; the other by its own Rayleigh quotient). Thus the sum rule vanishes precisely under that spectral support condition. Nonzero coupling B by itself need not imply it is strictly positive: the coupling might miss the extremal support.

## 3. Near-peripheral physical area control, independent of a gap

Let E_q(tau) be the full actual spectral projection of T_tau onto |lambda|>=q rho_tau, 0<q<=1. Factor the exact operator
    T_tau=D_(tau/2) T_(tau/2) D_(tau/2).
For cut-area threshold L>0, the spectral projection P_(A>=L) commutes with D, whose norm on this subspace is <=exp(-tau L/4). Invert T_tau on the range of E_q, an entirely bounded inverse of norm <=1/(q rho_tau) on that actual spectral subspace. Therefore
    ||P_(A>=L) E_q(tau)|| <=
       q^(-1) [rho_(tau/2)/rho_tau] exp(-tau L/4)
       <= q^(-1) (rho_0/rho_C) exp(-tau L/4).                  (3)
This is a whole NEAR-spectrum projector bound; it controls arbitrary superpositions and shape tags, not just individually chosen eigenstates or their mean. For any unit vector in E_q its area tail probability is bounded by the square of (3). Integrating the minimum of one and that exponential tail gives, for example, mean cut area
    <= (4/tau)[log(rho_0/rho_C)+log(1/q)+1/2] .
The same argument gives every fixed positive moment with its corresponding polynomial bound. At tau>0 not even full superselection of seam colors is assumed.

For the actual separated growing J family, if q is bounded below by a fixed inverse power of J, (3) implies near-peripheral localization below a cut area of order (log J)/tau, with constants explicitly tied to the proven pressure ratio. In particular whenever tau(J) J/log J -> infinity, the projected norm onto any macroscopic cut area >=cJ tends to zero. This includes a finite positive physical source; it also permits slowly decreasing sources. No spectral gap premise, and no approximate coherent-state ansatz were used. The bound says nothing sharp about the unmarked endpoint tau=0 or about the relative near-top spectrum when the source is so small that tau J/log J stays bounded.

## 4. Controlled nonzero-color excursions from the true positive cut-zero end

Use P,Q blocks of the ACTUAL unmarked full transfer T:
    T=[Phi,B^dagger;B,D],     ||B||,||D||<=rho_0 .
At finite tau the exact untruncated source transfer is
    T_tau=[Phi,B^dagger R_tau; R_tau B, R_tau D R_tau] .
Thus nonzero cut colors are included as genuine transitions with both coupling and their own full internal propagation. Let r=exp(-tau a_*/2) and suppose r^2 rho_0<rho_C. If lambda=+/-rho_tau is an extremal eigenvalue, with vector x+y in P+Q, then x is nonzero and
    y=(lambda I-R_tau D R_tau)^(-1) R_tau B x .
Inserting in the P equation and using the actual bounds yields
    0 <= rho_tau-rho_C
        <= r^2 rho_0^2/(rho_C-r^2 rho_0) .                       (4)
This is quadratic in the nonzero-cut insertion, much stronger than the linear norm difference. It needs no gap at a chosen Perron eigenvalue. At the positive spectral end lambda>=rho_C the Schur effective correction to the P operator is itself positive, because lambda I-R D R>0. For either sign branch the preceding norm estimate is valid. This is an exact virtual-excursion correction induced by the original unmeasured transfer, not a postulated new kinetic kernel.

For normalized powers define S_tau=T_tau/rho_tau, S_C=Phi/rho_C (on P), and let b=||R_tau B||/rho_tau<=r rho_0/rho_C, d=||R_tau D R_tau||/rho_tau<=r^2 rho_0/rho_C<1. With X_n=P S_tau^n P and Y_n=Q S_tau^n P the true block recurrences are
    Y_(n+1)=B_bar X_n+D_bar Y_n, Y_0=0,
    X_(n+1)=(Phi/rho_tau) X_n+B_bar^dagger Y_n, X_0=I_P .
Because the full normalized source map is a contraction, ||X_n||<=1 and the first recurrence implies ||Y_n||<=b/(1-d). The second recurrence plus power telescoping bounds ||X_k-(Phi/rho_tau)^k||<= (k-1)b^2/(1-d). The calibrated pressure change (4) then yields
    ||P S_tau^k P-S_C^k||
       <= 2 k r^2 (rho_0/rho_C)^2/[1-r^2 rho_0/rho_C] .         (5)
Thus arbitrarily many genuine nonzero seam excursions in the positive-source refined path can be controlled at the cut-zero end without simply deleting their colors. In the separated growing-h family the ratio rho_0/rho_C is bounded by a fixed J^64 power and logarithms, so tau sufficiently large of order (128 log J+log k+logarithms)/a_* makes the relative error vanish at joint depth. This is a sufficient conservative perturbative regime, not an assumption of a small physical seam coupling at zero source.

## 5. Removal to the actual unmarked endpoint, including growing J and depth

At the opposite end tau decreases to zero. For finite J the actual compact T continuity already proves norm recovery of unmarked T, not just of its fixed-label entries. One can make relative convergence joint using the earlier TRUE aggregate spin-budget tail (full-spin-hyperbolic-budget-spectral-cutoff.md). Let P_L be its total-dyadic-excursion cap projection (not the cut-zero P) and T_L=P_L T P_L. It commutes with D_tau. On its support each d_spin<=C J 2^L, hence actual cut area A<=C J 2^L. Consequently
    ||T_tau-T|| <= 2||T-T_L|| + C rho_0 tau J 2^L .              (6)
The earlier physical exterior tail gives ||T-T_L||<= C J^5 (1+H+L)^B 2^(-L/36). Divide by the true growing-sector lower rho_0>=rho_C>=c J^-64 to control the relative bound J^69 times that exponential tail. For example take L=ceil(36[70H+2 log2(k+1)+A0 log2(2+H+log2(k+1))]) with H=floor(log2 J), and A0 sufficiently large; then the ratio of the first term in (6) is O(J^-1 (k+1)^-2). If also tau<=J^-2 2^(-L) (k+1)^-2, the second is of the same order. Actual rho_tau and rho_0 differ by at most ||T_tau-T||, so using each one's own scalar norm gives normalized operator distance at most twice this ratio. Telescoping their real powers establishes convergence of the softly weighted refined response to the true unmarked powers with error O(J^-1/(k+1)), even for arbitrarily growing k=k(J).

These are explicit endpoints of a real physical source family. The regime of this sufficient unmarked removal is MUCH smaller than the positive-source area-localization or perturbation regimes above; the estimates do NOT assert an overlap, nor continuity of near-Perron geometric data through all intermediate tau. This distinction is essential in a genuine joint limit. No extra per-eigenmode or per-cut calibration has replaced the ordinary transfer.

## 6. Actual nonzero leakage and nonanalytic source response (true h=0 comparison)

There is also an exact real unmarked check that the source insertion is not a trivial change of a conserved zero seam. At h=0 take the complete actual cap vacuum v. Choose a known genuine normalized one-Wilson loop state eta_b around boundary primal vertex x=1 (valence six), with spin b>0. Two of its six active edges lie on the actual cut, namely (1,11),(1,13), so A(eta_b)=2 sqrt[b(b+1)]>0 and eta_b is in Q. The already proved uncut full Wilson formula in uncut-strip-vacuum-wilson-tail-and-moments.md gives the strictly positive complete amplitude
    <eta_b,T_0 v> >= d_b^4 U_b^6 v0^18 >0,
without cancellation in its full genuine radial sum. Hence B v !=0 at h=0, and the actual full two-band vacuum return has strictly positive leakage excess over the cut-zero one. For every finite tau the corresponding positive Schur resolvent self-energy on v is at least
    <v,B^dagger R_tau (z-R_tau D R_tau)^(-1) R_tau B v>
       >= exp[-2 tau sqrt(b(b+1))] |<eta_b,T_0 v>|^2
                                                      /(z+r_tau^2 rho_0)
for z>rho_tau (which is above the norm of the outer Q block). Thus this soft source really controls existing nonzero seam excursions, not an artificial empty perturbation. This does NOT establish B coupling to the top growing-h Perron state, which remains open.

One can see why naively analytically removing the cut source at zero is dangerous even at h=0. The true two-band vacuum response is exactly the Laplace transform of the actual outgoing cut area,
    F(tau)=<v,T_tau^2 v> = <T_0 v, exp(-tau A) T_0 v> ,
because the outside vacuum has area zero. It is completely monotone and smooth at every tau>0. On the Wilson family above, the known whole-radial untruncated coefficient is Theta_gamma(d_b^-11); those different b values are orthogonal physical boundary states. The area on them is comparable to b. Consequently the 21st cut-area moment of the actual outgoing vacuum vector diverges (the sum b^21 b^-22 has a harmonic lower), despite norm continuity at tau=0. Differentiating the Laplace integral at tau>0 gives
    (-1)^21 F^(21)(tau) = <T_0 v,A^21 exp(-tau A) T_0 v>
      >= c |log tau|       for sufficiently small tau>0,
and higher p>21 derivatives have at least the power tau^(-(p-21)) on the same genuine event. No exact full cut moment threshold is claimed here: the prior full-total-area theorem guarantees its p<13 moments finite, and this seam-specific Wilson lower proves divergence for p>=21. In particular this actual source family is NOT analytic at the unmarked h=0 endpoint (otherwise the squared vacuum response would be analytic). Its strong/norm continuity and the controlled small-tau removal in (6) remain valid. This distinguishes a legitimate source-regularized positive-spectrum bridge from an unjustified Taylor expansion through the entire unmeasured problem.

Verification: SoftCutAreaFlow.lean checks actual half-incidence parity, the minimum nonzero doubled cut charge, and cleared growing-pressure powers. The source is the actual physical seam area, and the compact functional calculus, three-lines convexity, spectral response sum rule, projector estimate, quadratic Schur and endpoint removal are ordinary analytic operator statements applied to the earlier full EPRL transfer and actual nonzero positive lower/leakage results. No claim of kernel verification of the Lorentzian integrals or of a physical continuum source choice is made.
