[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The raw infinite-history positive-frequency evolution is independent of the self-adjoint extension on the regular physical paths

On the actual reflected no-erasing original graph chart, self-adjoint extensions of the complete ordinary E/T densitized homogeneous scalar frequency exist, but the extension is not uniquely selected by the prior argument. The finite original cutoffs were previously compared only to each other. Here a genuinely unbounded-domain transfer compares the actual raw INFINITE-depth positive-frequency evolution of **every** such extension to the same regular physical trajectory. On the previously established sufficiently short regular high-spin field-time windows this removes extension dependence of the actual semiclassical physical amplitudes; the same theorem is conditional on the direct regularity of refined nonuniform physical paths over a preassigned fixed physical duration. It is not a proof that the unrestricted symmetric minimal operator is essentially self-adjoint.

## The minimal operator's domain contains weighted-history vectors

Fix a finite old graph (with the reflection-compatible sector when extension existence is needed), fixed initial old spin scale j and its genuine infinite no-erasure nested history graph Hilbert space. Let A_j be the actual normalized raw densitized squared-frequency expression on the algebraic finite-history core D. Each ordinary E/T word changes actual degree at only one old star by at most two. If D_tot is the total existing radial-arc count, the raw global norm estimates on degree n give
     
    ||H_phys/ell||_block <= C_mesh (1+j+n)^5 / sqrt(j),
    ||V_phys/ell³||_block <= C_mesh (1+j+n)^(3/2) / j^(3/2).
     
Here use the full raw Lorentzian growth proof, including zero volume and any previous endpoint counts. Thus the normalized actual squared-frequency expression has block growth at most C_mesh(1+j+n)^(13/2)/j². In particular for every fixed mesh,j there is a finite C_mesh,j such that
     
    ||A_j xi|| <= C_mesh,j ||(1+D_tot)^7 xi||,   xi in core D.
     
Bounded grade bandwidth and genuine finite row/column graph changes justify summing the blocks; the number of spin-network states per grade is not a prefactor. The estimate also covers the true finite preliminary temporary spinors by enlarging J_n by a fixed constant. If xi has a finite seventh degree moment in norm, its true finite-degree projections xi_R form a core sequence converging to xi in the Hilbert-plus-operator graph norm: the tail action bound is the above weighted tail norm, which tends to zero. Thus such xi lies in the DOMAIN OF THE CLOSED MINIMAL A_j, and any actual self-adjoint extension A_j^(ext) agrees on it. This is important: the comparison vectors below are not unverified elements of an arbitrarily chosen extension domain. They lie in the common original graph closure.

Let B_j be the bounded smooth regular-volume/inner-spin proxy on the genuine infinite no-erasure history chart from the single-star depth argument. All its local true bounded word coefficients, including the finite derivative estimates required below, are independent of the depth cutoffs. Its infinite bounded self-adjoint realization on the dense finite histories is the unique bounded extension; its finite cutoffs agree there in finite-range words. This B_j is an analysis reference, not a new physical Hamiltonian.

## All polynomial degree moments of the actual smooth physical path, with superpolynomial far-tail control

Let u_j be a genuine finite-history old regular input, supported in per-star degree d_i≤C_mesh j (allow the explicitly constructed very deep singlet buffers). For any total log-free degree D_tot, fixed iterated commutators ad_(D_tot)^r B_j are bounded uniformly in j at each fixed mesh: a local word shifts that total degree by at most two, and the common volume wings preserve every grade. The exact polynomial commutator expansion
     
    [ (1+D_tot)^p ,B_j ]
       = sum_(r=1)^p binom(p,r) ad_(D_tot)^r(B_j) (1+D_tot)^(p−r)
     
holds on the finite true chart, with the indicated ordering. The variation equation for (1+D_tot)^p times the smooth auxiliary unitary therefore involves only LOWER moments. Induction and Duhamel give polynomial, not exponential, moment growth
     
    ||(1+D_tot)^p exp(−is B_j) u_j||
          <= C_(mesh,p) (1+j+|s|)^p .
     
For arbitrary initial finite-support budgets replace j by their total initial maximum. Prove it first on finite true depth cutoffs (constants independent of cutoff) and pass by strong unitary convergence and lower semicontinuity of the moment from the finite degree projections. This shows all such auxiliary vectors lie in the common domain above.

Combine this polynomial growth with the earlier PER-STAR exponential degree propagator estimate. For each fixed physical time T and mesh, choose large real cut radii R_i=C_(mesh,T) j beyond the auxiliary propagation cone needed for the physical smooth root. For |s| up to the chosen Fourier window O_mesh,T(j), the ordinary norm of the exterior of at least one R_i is exponentially small. Weighted exterior degree norms are also superpolynomially small there: since the degree projections commute with the total degree operator, Cauchy gives
    
    ||(1+D_tot)^p 1_(D_i>R_i) xi||²
       <= ||(1+D_tot)^(2p) xi|| * ||1_(D_i>R_i) xi|| .
     
Only the first factor costs a polynomial via the just-proved moment bound. For larger auxiliary |s|, the earlier compact positive-frequency Fourier transform tail of f(x) exp(−ij phi sqrt(x)) decays to arbitrary power uniformly on the actual physical window |phi|<=T. The moment polynomial costs only any FIXED additional power of |s|; choosing the Fourier integration-by-parts order larger still wins. Thus for y_B(phi)=f(B_j) exp(−ij phi k(B_j)) u_j (k equals sqrt on the selected compact positive support), every fixed degree moment is O_mesh,T,p(j^p) and
     
    ||(1+D_tot)^p (1−P_R) y_B(phi)||=O_N(j^-N)
     
for all fixed N,p, uniformly on the physical interval, if the chosen vector cutoff box P_R is beyond the true local cone. This uses only graph history locality of B and positive compact energy support. No raw geometric regularity hypothesis is needed for these *proxy depth* estimates. They hold on the full infinite chart.

## The resolvent-weighted physical trajectory also lies in every extension domain

Take z=x+iy with y≠0 in the compact almost-analytic strip for the physical comparison. R_B(z)=(z−B_j)^−1. Iterated degree commutators of this resolvent are bounded by C_r |y|^(-r-1) for 0<|y|<=1, by the usual exact inverse differentiation and the bounded iterated ad_D B_j. Moving a fixed polynomial degree weight through the resolvent therefore gives polynomial depth moments of its physical input R_B(z)y_B(phi), bounded by the same power of j times a finite additional inverse power of |y|. In particular this vector belongs to the domain of the original closed minimal A_j for every z with nonzero imaginary part.

For the weighted depth EXTERIOR split y_B into a slightly smaller cutoff box lying beyond its true cone, and its tail from the last estimate. The resolvent between the smaller and larger separated degree boxes has norm O_r(j^-r |y|^(-r-1)): apply the spectral-separated repeated-commutator inverse bound to each D_i and sum over the finitely many i of this fixed mesh. For the tail input use the resolvent norm. Combining this ordinary tail estimate with the global polynomial degree moment just established and the same Cauchy inequality gives
    
    ||(1+D_tot)^p (1−P_R) R_B(z) y_B(phi)||
       <= C_(mesh,T,N,p) j^-N |y|^(-M')
     
for any chosen finite N,p and some finite M' depending on that order. The separation is possible since the physical depth criterion permits arbitrary sufficiently large multiples R_i~j(1+T/ell) at each mesh; no old deterministic R<j is reintroduced. This proves that the common raw extension expression applied to the proxy exterior weighted part is superpolynomially small in j after choosing enough moments. The constants across mesh are used in the stated iterated order.

## Uniform comparison to every actual self-adjoint extension

Let A_ext be ANY self-adjoint extension of the genuine closed minimal raw symmetric A_j (whose existence on the reflection chart was proved). Because R_B(z)y_B lies in its COMMON minimal domain, the exact resolvent identity on this vector is valid:
     
    [(z−A_ext)^−1−(z−B)^−1] y_B
      =(z−A_ext)^−1 (A_j−B) R_B(z) y_B .
     
Here A_j means the same original raw expression independent of the extension. The left resolvent norm of every such extension is at most 1/|y|, with constant ONE independent of the extension parameter. On the bounded-degree box P_R, the previous true raw/regular local geometric comparison yields the polynomial normalized raw bound C_mesh j^4.5 (or the safe integer j^5) times the outer regular-spin/volume leakage, plus any chosen inverse-power remainder on the inner regular window. The actual magnetic regular projectors commute with D and its finite projections; expanding the raw word on finite supports can enlarge the geometric/depth collar by its fixed graph shift margin. On the exterior of the depth box use the common-domain weighted-degree estimate just proved to absorb the **unrestricted infinite-depth** polynomial raw norm. Thus the absence of a finite raw operator norm is no longer an obstacle.

The regular GEOMETRIC leakage of the resolvent input, distinct from its now-controlled depth exterior, is bounded from the ordinary unweighted physical y_B regularity exactly as in the direct physical-trajectory guard proof: separate the inner and outer active-spin/signed-volume intervals, use bounded higher ad_(jO) B commutators on their regular capped support and the corresponding resolvent commutators. For each desired order this produces only finite inverse powers of |y|, with an arbitrary inverse power in j plus a term proportional to the actual positive-path inner-window norm leakage. Take the compact almost-analytic extension order high enough to absorb ALL resulting powers of the inverse imaginary coordinate. The Cauchy–Pompeiu functional calculus comparison between A_ext and B then gives for every smooth compact physical-energy h
     
    ||(h(A_ext)−h(B)) y_B(phi)||
       <= O_N(j^-N)||u_j|| + C j^5 ||(1−Q_regular) y_B(phi)|| ,
     
uniform over the actual self-adjoint extensions. The existence of the finite-support/weighted-history approximation is what makes this different from applying the previous finite-matrix HS formula to an unknown unbounded domain. It also applies to the initial finite-support u_j with its specified geometry guard. The true domain boundary at infinity cannot contribute inside this calculation: every tested input to the raw difference belongs to the minimal closure, and the resolvent of any extension appears only as the final universally bounded factor.

Take h=f and the real smooth compact k (equal to sqrt on a collar of supp f, for the true physical positive solution). Unitary Duhamel in field time, as before, now yields
    
    sup_(|phi|<=T) || exp(−ij phi k(A_ext)) f(A_ext)u_j − y_B(phi) ||
       <= o_j(1) + C j^5 ||(1−Q_regular)u_j||
                  + C j^6 integral_(-T)^T ||(1−Q_regular)y_B(s)|| ds .
     
The o_j and constants can be chosen uniformly over ALL the actual self-adjoint extensions of the fixed reflected chart's raw minimal A_j. For genuine normalized physical preparatory packets use the same positive normalization lower bound at that fixed mesh. This is an estimate of true incoming positive-frequency Schrödinger states in the genuine infinite graph Hilbert space, not just of bounded observables at one event. It includes any finite real cutoff sufficiently beyond the proxy cone by the same polynomial-tail estimate and the finite-domain comparison (extend its matrix by zero and use f(0)=0). Therefore the physically selected regular positive branch becomes asymptotically independent of the arbitrary extension-domain boundary among all such compatible true extensions.

## Scope of the unconditional and conditional claims

For the previously established sufficiently short but nonzero physical field interval on a FIXED fine graph, the original moving spectral regularity guard gives superpolynomial actual proxy geometry leakage (including spin collars via their local commutators) on the physical positive path from the finite regular seeds. Thus in that regime this theorem gives the same actual raw infinite-history evolution on every such self-adjoint extension, and the same true finite-cutoff limit in the high-spin hierarchy. The original regularity fact can also be obtained first by the earlier auxiliary guard for this sufficiently short interval; the present comparison itself uses only the physical positive path. The actual extension existence is exact at each fixed old spin, but the quantitative extension-independence estimate is the specified high-spin regular limit. No exact equality of two extensions' finite-j spectra or all-time propagators is claimed.

For the fixed physical-volume refinement at prescribed mesh-independent T, choose the genuine larger local radial history cones and the high-spin hierarchy. If the actual positive reference trajectories fulfill the same direct regular geometry leakage condition integral L=o(j^-6), their TRUE RAW infinite-history positive evolutions are now physically well-defined and asymptotically the SAME on all the allowed self-adjoint extension choices, not merely independent of two selected numerical history cutoffs. All previously controlled bounded complete observables, and sufficiently guarded true regular polynomial readouts, follow that state-norm result. The remaining real issue is actual physical regularity over that T including any genuine graph erasures; essential self-adjointness and a universal domain for general LQG are still not proved. Lean verifies the weighted commutator/inverse algebra and domain/grade budgeting; the common closed minimal domain, infinite-depth tail/resolvent analysis and actual uniform extension comparison are analytical.
