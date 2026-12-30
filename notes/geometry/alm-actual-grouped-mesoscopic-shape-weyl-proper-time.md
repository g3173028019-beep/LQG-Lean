[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine noncommuting physical grouped geometry at mesoscopic resolution over actual proper time

On the actual regular fixed-beta ALM physical packets, the grouped normalized metric and AL volume concentrate at a nondegenerate initial shape over every fixed real dust proper-time interval, even while the complete genuine graph depth escapes bounded values under finite clock-time sampling. The present result resolves a different geometric issue: these true physical histories retain nontrivial **quantum** shape degrees at their natural 1/sqrt(k) resolution. The two actual overlapping total-ray Gram scalars have a nontrivial bounded Weyl commutator in the mesoscopic limit on the entire graph-dressed trajectory, not only an initial expectation or a formal infinitesimal Poisson relation. Both rescaled measurement laws are tight, but neither can be jointly sharpened with the other below that scale. No use of a finite-valence spectator replacing the original evolving geometry is made.

## 1. Actual grouped generators and their exact bracket on every graph sector

Take the same real nonfundamental integer-color, nondegenerate physical four-ray chart, original spin-two source, fixed finite nonzero beta, and genuine closed coherent shape f_i=n_i, i=1,...,4. Its signed triple q0=f_1 dot (f_2 cross f_3) is nonzero. For each actual finite loop history let J_i^tot be the sum of all outgoing magnetic generators on the actual ith tangent ray, including the old germ and every present inserted-loop endpoint on that ray. Set F_i=J_i^tot/k. These are the real total fluxes that determine the AL volume in the four-ray Gauss-invariant chart. Both endpoint generators of one based link, if on different rays, commute because they act from opposite sides; every group of endpoint tensors thus carries its own summed SU(2) generator. Therefore exactly
    [F_i^a,F_j^b]=(i/k) delta_ij epsilon_(abc) F_i^c.
Each graph-sector magnetic space carries the genuine gauge-invariant Gram operators
    X=F_1 dot F_2, Y=F_2 dot F_3,
    Q=F_1 dot (F_2 cross F_3).
Their self-adjointness on finite magnetic fibers is immediate from the real coefficients and commutation between distinct rays. They preserve graph depth and the exact original Gauss, weak QSD and Master support sector. Across the direct sum of graph history fibers they have the ordinary real self-adjoint direct-sum realization (bounded functions are obtained by fiberwise spectral calculus). No essential self-adjointness of the full changing-graph Hamiltonian is inferred from this observation.

Since only the middle ray overlaps, expanding the nine products gives the exact signed operator identity
    [X,Y]=-(i/k) Q.
This is the normalized version of the arbitrary constituent-bundle Pauli/flux bracket already checked by OrientedShapeCommutator.lean. The sign follows from middle-leg epsilon_(abc) F_1^a F_2^c F_3^b, interchanging the two indices b,c relative to the signed triple. On each sector use the actual centered mesoscopic operators
    A_k=sqrt(k)(X-x0),   B_k=sqrt(k)(Y-y0),
    x0=f_1 dot f_2,    y0=f_2 dot f_3.
Their commutator is exactly [A_k,B_k]=-iQ. It is not an artificial canonical bracket imposed on the geometry; it derives from the original angular SU(2) algebra and the actual total-ray fluxes including every appended loop.

## 2. True proper-time histories, growing-cut norm estimates, and tightness

On the growing comparison graph-depth R=floor(k^b), 1/2<b<2/3, the original endpoint bound gives
    ||F_i|| <= C(1+R/k)
componentwise. This holds on all magnetic fibers in the cut, not merely on the initial packet. In particular the fixed polynomials X,Y,Q are uniformly bounded there. Commuting any total-flux coordinate through either X or Y costs 1/k by the exact magnetic bracket. Each term of their commutators with Q contains only a bounded number of such coordinate factors, and therefore
    ||[A_k,Q]|| + ||[B_k,Q]|| <= C/sqrt(k)                    (1)
in actual operator norm on the cut. Because these geometric observables preserve every graph sector, restricting them to a depth cut does not create a boundary commutator. We use their actual bounded exponentials there, not a smoothed geometry operator.

Let xi_k(t) be the gauge-projected original smooth-source comparison of the preceding all-angular bounded-depth theorem, and psi_k(t) the exact full original dust unitary on the actual physical state. At every fixed proper-time horizon T,
    sup_|t|<=T ||psi_k(t)-xi_k(t)|| ->0                        (2)
in positive physical norm, while the true Q on xi_k(t) is concentrated at q0. Since Q is bounded on the cut, this last statement yields
    eps_k(T)=sup_|t|<=T ||(Q-q0)xi_k(t)|| ->0.                (3)
We will use (1)-(3) to prove a uniform bounded Weyl result without assuming any unbounded geometric moment convergence outside the comparison graph-depth cut.

There is also a useful stronger bound on the scale of the two rescaled geometric measurements themselves. We give it to show that the scale in the result is genuinely mesoscopic rather than just an arbitrarily fine probe with delocalized initial fluctuations. Write F_i^old=J_i^old/k and X_old=F_1^old dot F_2^old, Y_old similarly. The preceding weighted gauge projection estimate gives
    ||P_G z|| <= C k^(-3/4)||(1+N_old)^4 z||,
where N_old is the sum of the four excitation numbers about the unprojected coherent directions f_i. Its bare physical normalization lower bound is c k^(-3/4). On the unprojected full magnetic comparison zeta_k(t), every old centered coordinate word of length m has norm O_(m,T)(k^(-m/2)). The exact relation 2N_old+4=k sum_(i,a)(F_i^old,a-f_i^a)^2 was also proved there. The polynomials sqrt(k)(X_old-x0) and sqrt(k)(Y_old-y0) are sums of linear and quadratic old centered words with factor sqrt(k). On applying (1+N_old)^4 before such a polynomial, the product expands into finitely many old centered words of total degree at most ten, with powers of k from the excitation identity. Each term is O(1) by the stated all-order word estimates. Since the old dot products are gauge invariant, they commute with P_G, so dividing by the actual bare projection normalization yields
    sup_|t|<=T ||sqrt(k)(X_old-x0)xi_k(t)|| <= C_T,
    sup_|t|<=T ||sqrt(k)(Y_old-y0)xi_k(t)|| <= C_T.            (4)
This step avoids the artificial k^(3/4) loss that would result from estimating the old invariant fluctuation merely by a pre-projection norm. The gauge estimate is uniform across loop-index spaces.

Let L_count be the actual surviving added-loop count, not the old excitation N_old. On the true growing-depth comparison the source changes this count only by +/-1 (the inverse-volume and intrinsic factors preserve count). Its changing-depth part and hence its commutator with L_count have norm at most C sqrt(k), by the genuine normalized source Schur estimate for b<2/3. Formally separate the two directions by the block decomposition in loop depth: each upward/downward part has the same uniform norm bound as the appropriate one-step shift, and the commutator multiplies them by +1 or -1. Integrating the bounded Heisenberg derivative on the initially bare count-zero vector gives
    sup_|t|<=T ||L_count xi_k(t)|| <= C_T sqrt(k).             (5)
Every added spin-two endpoint has bounded generator norm. On a fixed true depth l, ||F_i-F_i^old||<=C l/k. Since X-X_old and Y-Y_old preserve graph depth, their exact two-linear-plus-quadratic expansion has block norm <=C l/k on the growing cut. Hence
    ||sqrt(k)(X-X_old)xi_k(t)|| <= C ||L_count xi_k(t)||/sqrt(k)
and likewise for Y. Equations (4)-(5) yield
    sup_|t|<=T [||A_k xi_k(t)||+||B_k xi_k(t)||] <= C_T.       (6)
In particular arbitrary spectral intervals |A_k|,|B_k|>M have probabilities <=C_T²/M² on the comparison, uniformly in k. The actual original physical states (2) inherit this *bounded spectral effect* tightness uniformly at finite real t. We do not infer uniform unbounded moments on the true state from a norm approximation alone. The same polynomial estimates with one more grouped factor show (3) directly with O(k^-1/2) on the comparison, if needed; the earlier physical geometric concentration already suffices for (3).

## 3. Nontrivial bounded Weyl commutator on the full original histories

Define the exact bounded graph-preserving physical unitaries
    W_A(u)=exp(iu A_k), W_B(v)=exp(iv B_k), u,v real.
These are genuine invariant geometric probes of the selected physical sector. On every growing finite-depth cut the operators are bounded, and by the exact commutator above,
    exp(iu A_k) B_k exp(-iu A_k)
       = B_k + integral_0^u exp(is A_k) Q exp(-is A_k) ds.
Using (1) to compare the conjugated Q to Q gives in operator norm
    B_k^u := W_A(u) B_k W_A(-u)
       = B_k + u Q + E_k(u),
    ||E_k(u)|| <= C u²/(2 sqrt(k)).                           (7)
The sign is fixed by i[A_k,B_k]=Q. At the same time on the evolving comparison vector and its bounded geometric pulses,
    ||(Q-q0) W_B(v') W_A(u) xi_k(t)||
       <= eps_k(T) + C(|u|+|v'|)/sqrt(k)                     (8)
because [A_k,Q] and [B_k,Q] obey (1). This is why the subsequent finite pulses do not take the regular volume estimate outside its domain of control.

Apply the bounded self-adjoint Duhamel identity to e^(iv B_k^u) and e^(iv(B_k+u q0 I)), acting on W_A(u)xi_k(t). The residual is precisely
    u(Q-q0 I)+E_k(u).
The required vectors under the integral are W_B(v')W_A(u)xi_k(t) times a harmless scalar phase, so (7)-(8) give
    || [W_A(u) W_B(v) - exp(i q0 u v) W_B(v) W_A(u)] xi_k(t)||
       <= |u v| eps_k(T)
           + C |u v| (|u|+|v|)/sqrt(k).                      (9)
The same estimate holds with negative u or v by integrating oriented intervals and using absolute values. There is no assumption that A_k,B_k are uniformly bounded in k (only each cut is bounded, and their displayed commutators have the required uniform bounds).

The actual full direct-sum W_A,W_B preserve graph sectors and agree with these cut unitaries on the comparison vectors. They are norm-one on the full physical Hilbert, so (2) removes the comparison and yields
    sup_|t|<=T || [W_A(u) W_B(v) - exp(i q0 u v)
                   W_B(v) W_A(u)] psi_k(t)|| -> 0             (10)
uniformly for u,v in each fixed compact interval. This is a strong-on-state statement about bounded actual geometry probes after exact original finite proper-time evolution. In particular choose fixed u,v with q0uv=pi modulo 2pi; their limiting commutation phase is -1, and the norm of their ordinary commutator on the physical packet tends to 2. This is a finite nonzero operation of the actual quantum geometry, not just an initial coefficient of a Lie algebra.

Equation (10), together with the preceding genuine all-angular bounded-depth escape theorem, applies to the same physical history family. Under finite original-clock sampling, its microscopic graph loop count grows without bound while the actual macroscopic metric remains concentrated, and its mesoscopic noncommuting shape phase remains nontrivial uniformly across those same times. This is a controlled geometry limit inside the actual selected physical sector. It does not determine the complete unique limiting mesoscopic state or its dynamics on arbitrary observables.

## 4. Operational minimum joint sharpness from the actual Weyl phase

The nonzero commutation phase has a domain-free consequence for the angular measurement distributions. For any real proposed centers a,b on the *scaled* variables A_k,B_k, define
    e_A=||(W_A(u)-exp(iua)) psi_k(t)||,
    e_B=||(W_B(v)-exp(ivb)) psi_k(t)||.
Both pulse products W_A W_B and W_B W_A separately approximate the same scalar product phase exp(i(ua+vb)) on that vector with error at most e_A+e_B, by successive addition and unitarity. Let delta_k denote the left norm in (10), before taking the limit. By the ordinary triangle inequality,
    |1-exp(i q0uv)| <= 2(e_A+e_B)+delta_k.                   (11)
This estimate is uniform in arbitrary centers a,b, so they need not coincide with the coherent expectation or remain fixed as k grows.

If the actual A spectral probability outside [a-d_A,a+d_A] is at most eta_A, the spectral theorem and |exp(ix)-1|<=min(|x|,2) give
    e_A <= |u| d_A+2 sqrt(eta_A),
and similarly for B. This uses only bounded unitary errors, not a common domain for the unbounded products. Choose u=v=sqrt(pi/|q0|), which gives q0uv=+pi or -pi according to orientation, hence |1-exp(i q0uv)|=2. Then (11) implies
    |u| d_A+|u| d_B+2 sqrt(eta_A)+2 sqrt(eta_B)
       >= 1-delta_k/2.                                     (12)
For example take d_A,d_B<=1/(8|u|) and eta_A,eta_B<=1/64. Then the left side is at most 3/4, incompatible with (10) for sufficiently large k, uniformly over all centers and all t in the fixed real proper-time interval. Thus for the original normalized Gram scalars X and Y at least one actual marginal lies outside its arbitrary proposed interval of radius 1/(8|u| sqrt(k)) with probability >1/64, if both intervals have that radius. The classical normalized metric convergence is perfectly compatible with this quantum floor at the shrinking 1/sqrt(k) resolution. Equation (6) shows tightness at precisely that scale in these actual preparations, so it is not merely a nonzero lower width alongside an uncontrolled broader law.

## 5. Positive matter sectors, true scalar sections, and scope

Exactly as in the preceding bounded-depth proof, one can transfer (10) and tightness to the genuinely positive signed-dust spectral packet on a fixed compact band of positive limiting spectral probability. Approximate its true normalized source filter by finite true Fourier pulses of H_D/(hbar sqrt(k)); these are actual original proper-time translations of the bare trajectory by fixed coefficients times 1/sqrt(k). For each fixed finite combination, (10) holds uniformly on the enlarged real proper-time horizon because the geometric commutator estimate is linear on vectors and its norm bound is uniform on every translated bare packet. Tightness follows on that fixed finite combination by the bounded tail projections and the same uniform-in-t bare estimates. Remove the approximation in the original positive physical norm. Thus equations (10)-(12) hold on such true positive-energy preparations as well. This procedure does not assume the geometry operators commute with the original source spectral projector, and the probes need not remain in the positive energy band themselves.

The analogous genuine scalar positive source evolution at theta=sqrt(k) Delta phi uses the actual compact positive-band smooth-root comparison from the common material proper-time theorem. Its preprojection smooth-filtered vector and its subsequent sqrt(k)-scaled generator have the old word estimates used in (4). The initial loop count on that smooth-filtered vector is O(1), since the filter of the normalized pre-root A source has bounded commutator with L_count by the Fourier Duhamel bound and the genuine normalized one-step source bound. The physical positive filter normalization remains bounded away from zero. Its evolving count commutator is O(sqrt(k)) by applying the same Fourier commutator identity to sqrt(k) times the smooth source function. Thus (5)-(6) apply on that true scalar comparison. The purely geometric algebra (1), cubic concentration and true norm transfer then give exactly the same Weyl phase (10) on the actual positive scalar history at every fixed theta section interval. Its independently calibrated material rest-duration readout has the true charge-dependent positive lapse distribution previously derived, with common-center calibration for a narrow positive band. The Weyl statement is in those original scalar sections on the original positive packets embedded in the physical inherited source Hilbert, with full bounded gauge-invariant geometric probes and their induced spectral POVM statistics. It does not assert that the probe pulses preserve the complete positive scalar source subspace or that their compressions to that subspace are exact unitaries. Nor is it an assertion of a globally commuting quantum proper-time PVM or equivalence of the two alternative clocks.

This gives an actual local quantum shape relation in the physical proper-time history, strengthens pure macroscopic stationarity, and identifies a robust irreducible quantum uncertainty under the full source graph dressing. It remains specific to the original regular four-ray chart, the adopted self-adjoint physical source realizations and the controlled coherent positive packets. It neither produces causal propagation between distinct stars nor a globally valid canonical metric algebra on all degenerate or irregular geometries. No new source or physical state assumption replaces the original LQG construction.

**Verification.** ALMActualGroupedShapeWeyl.lean checks the explicit middle-leg sign, exact spin-rescaling and scalar-center cancellation, grouped endpoint correction and cut bound, conjugation-error algebra, noncommuting phase obstruction and strict operational spectral-tail uncertainty estimate. The genuine oriented constituent-bundle bracket has a separately checked finite magnetic realization in OrientedShapeCommutator.lean. The actual uniform bounded-cut commutator, full-source comparison, weighted gauge excitation tightness, graph-count control and Duhamel Weyl transfer on the physical histories are the analytic proof given above.
