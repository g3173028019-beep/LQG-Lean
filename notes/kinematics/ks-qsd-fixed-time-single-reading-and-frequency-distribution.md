[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A real finite-displacement gravity-clock tick in probability, not just a mean, and spectral readout of the conserved scalar energy

The genuine old-link/younger-frame collective B from the earlier Euler result is zero at the reference phase; the energy-calibrated T=(K^-1 B+B K^-1)/2 had a fixed-small-field-time drift **in mean**. A large expectation could conceivably come from rare outliers. On each fixed finite BCC torus with a true regular positive preparation we now get a one-reading probability test, or an initial and final reading on the SAME trajectory, at a nonzero scalar displacement independent of j. The uncalibrated purely geometric B can also recover the distribution of the conserved positive frequency at finite spectral resolution. No synthesis of many time derivatives of a tuned metric is used.

## The existing Sylvester estimate can be made on a vector with the output band explicit

Fix an inner compact positive band with a small but fixed surrounding collar I=[k0,k1], k0>0. Use the true initial compact spectral multiplier f, with its roots supported inside the collar (and positive source weight), on a slow phase-localized causal radial chart packet. K denotes the dimensionless positive square root on this band, raw physical constraint exactly as in the original scalar-branch packet. Begin in the globally bounded smooth proof proxy where k(Λ) equals that root on I and is bounded below by k0/2 everywhere. Let P_I be the proxy spectral projection to I. Fixed normalized older magnetic, older transport and true polar-frame coordinates O_a have ||[O_a,K]||<=C/j. The earlier true-branches radial-degree-two calculation was already a *state norm* estimate for E=j i[Lambda,B]−2 Lambda, not just its diagonal matrix element:

    ||E xi|| <= epsilon ||xi||+C_epsilon sum_a ||(O_a−o_a)xi||+o_j(1)||xi|| .

This is used with smooth volume/color collars and safe true radial depth proportional to j. The state xi may have arbitrary microscopic angular distribution. Its slow-coordinate confinement under exp(−ij phi K) for |phi|<=T_* is initial residual+C|phi|. For any compactly confined normalized preparation xi_0 the mean term B at the reference vanishes more strongly: ||B xi_0||=o_j(1). Indeed each bounded coefficient ax(R_v^T G_e R_w (G^0_e)^T) vanishes on the reference gauge orbit and is itself a measured slow coordinate combination. The surface-area coefficients are fixed; no energy eigenstate assumption is needed.

In the positive two-leg band the Sylvester unknown L=P_I(j i[K,B]−K)P_I solves {K,L}=P_I E P_I exactly because K² agrees with Lambda on I. Thus

    L xi = integral_0^infty P_I exp(−sK) E exp(−sK) xi ds

for xi in the inner energy support. Apply the state-norm E bound BEFORE integrating, retaining the left contraction and the right damped state. Smooth Duhamel gives ||[O_a,exp(−sK)]||<=C s exp(−s k0/2)/j; the exponential factors give integrability. Choose epsilon then T_* small, fixed independent of j. It follows that for any desired d>0 the norm ||L exp(−ij phi K)xi_0||<=d+o_j(1) uniformly on that interval, not just that its expectation is small. The same proof applies to input wings m(K)xi_0 with m a fixed smooth function on the compact scalar band, uniformly for uniformly smooth bounded families; Lipschitz constants merely change the o_j(1) initial slow residual.

Integrate the band-projected Heisenberg identity on a vector: for psi(phi)=exp(−ij phi K)xi_0,
    
    || (P_I B P_I−phi K) psi(phi) || <= d |phi|+o_j(1).

Bound the discarded raw output as well. Choose smooth h(k) supported in I and identically one on the interior support of xi_0. It commutes with propagation. Since B is an actual bounded slow coefficient contraction, ||[h(K),B]||<=C/j in the proxy, by the already proved normalized commutator bound. Hence ||(1−P_I)B psi(phi)||<=C/j uniformly. This eliminates any need to compare discontinuous raw spectral projectors between two different regularizations. In particular the same bound holds for B itself on this vector.

## Transfer to actual positive states; neither output relocalization nor two propagator comparisons are assumed

Return to the genuine clock matrices at proportional depth. The preexisting signed-volume/depth propagation guard transfers the Schrödinger states exp(−ij phi K)f(K²)source in norm on this fixed physical window. Exactly the same transfer holds for K times the state: its input multiplier is the compact smooth sqrt(lambda)f(lambda), not an unbounded energy power on an unknown output. B is one fixed uniformly bounded, regular geometric readout on the true/proxy charts. If an extra extension of the polar-frame inverse is necessary, use the same bounded smooth completion as defines the detector on both charts. Comparing B applied to the two Schrödinger states and comparing the two energy-weighted input evolutions suffice. Consequently on the real positive-frequency preparation Psi(phi) the bound

    || (B_phys−phi K_true) Psi(phi) || <= d |phi|+o_j(1)

holds, where B_phys=P_+ B P_+ is the actual physical-band readout. Projecting raw B on the positive output cannot increase this centered residual because K_true Psi remains positive. No second propagation on an uncontrolled vector B Psi is used. All statements extend to finite-rank mixed input preparations in the purified norm. Constants depend on finite graph, compact band and chosen preparation aperture. Order j→infty then select a fixed phi within the nonzero interval; at vanishingly small phi the unscaled o_j(1) must not be divided by an arbitrary j-dependent phi.

Take a true smooth bounded reciprocal U(K) with U K=1 on the initial support. The left-wing term U B_phys on Psi is close to phi Psi by the raw norm and boundedness of U. For the other order B_phys U use the raw norm result on the evolved compactly reweighted input U Psi and K U=1 there. The initial calibrated T thus has norm o_j(1) on Psi(0), and

    ||(T−phi) Psi(phi)|| <= delta |phi|+o_j(1),       T=(U B_phys+B_phys U)/2,

where the free d was chosen small enough for the desired delta on this band. This is a root-mean-square **actual single-clock reading**, not a nonobservable norm of an assumed classical trajectory.

## Sign, sequential use, and the raw frequency distribution

Fix relative resolution 0<r<1, allowed error p>0, and choose delta<r sqrt(p). For each fixed 0<|phi|<=T_* the actual spectral probability that |T−phi|>=r|phi| is at most p+o_j(1). Thus the positive and negative displaced ensembles can be distinguished by the sign of one geometry-clock reading, with arbitrarily chosen confidence on a correspondingly short, spin-independent time window. This is sharper than a positive expected displacement and is **not** an exact noiseless clock at fixed arbitrary time.

An ordinary two-read protocol is possible as well. At the initial reference, project to a fixed small zero window about T=0, e.g. |T|<=r|phi|/2. Its rejected probability tends to zero by the initial norm estimate, so its normalized successful state differs from the unmeasured initial state by o_j(1). True physical unitary propagation and the final spectral projector are contractions. The same final success probability up to o_j(1) is therefore obtained after this genuine intervening initial reading, instead of presuming a sharp projective measurement is harmless for an arbitrary packet.

For the raw geometric B no reciprocal appears in the detector. For fixed nonzero phi use X=B_phys/phi. There is no assumption that X and K commute. To compare the energy distribution, for a fixed bounded Fourier frequency u use interpolated unitary Duhamel between exp(iuX) and exp(iuK). On every intermediate exp(ivK)Psi(phi), |v|<=|u|, the same norm bound on (X−K) holds; multiplication of the initial spectral filter by exp(iv sqrt(lambda)) is a uniformly smooth compactly supported family. Thus

    || (exp(iuX)−exp(iuK)) Psi(phi)|| <= |u| d+o_j(1)

uniformly on each fixed finite window of u. Integrating against any fixed smooth detector profile with integrable Fourier first moment, using unitarity and a truncated Fourier tail first, shows that this purely geometrical single-time reading recovers the **initial conserved scalar-frequency distribution at fixed resolution** to any requested accuracy by shrinking the positive field-time window and improving initial concentration. This comparison works on coherent energy superpositions, not only on an artificially assigned classical mean. It does not establish that the two observables commute or that finite-time readout is exactly nondemolition.

No new matter Hamiltonian was introduced. The proof uses the original true E/T Euler identity on its regular positive chart and the explicitly selected homogeneous scalar clock. It yields a genuinely propagating collective detector on a fixed finite graph; it does not provide a uniform time as the graph spacing goes to zero or imply propagation of the individual six gravitational metric components by Einstein's equations. The Lean leaf certifies the spectral tail inequality and two-sided noncommuting band/calibration algebra; the norm propagation, guard and detector interpretation are analytical.
