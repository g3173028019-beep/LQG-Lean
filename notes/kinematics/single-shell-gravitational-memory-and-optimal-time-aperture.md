[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Internally invariant single-shell memory readout and the best possible finite-time discrimination order

**Two results in free asymptotically flat radiative gravity.** (i) The earlier fixed-shell *connection-only* pointer contains an incoming Fock stationary branch. A genuinely gravitational combination of electric geometry and Barbero transport removes it: the trace-free shear of the ingoing null normal to a marked large sphere has the strong outgoing one-particle limit on a *single* sphere. It needs neither a charged endpoint spin reference nor radial averaging. (ii) Comparing a fixed smooth memory pulse with the vacuum, the negative log of the best equal-prior error obtainable from the *whole finite retarded-time news algebra* grows only on the order of log(T/T₀), with coefficient proportional in these order bounds to squared memory. The preceding log-spaced windows attain this order. This is a statement about quantum observations with a fixed retarded-time aperture, not about the computational power of a particular detector.

## A suitable gravitational pointer is null shear, not a trace of a bare flat link

Use outward spatial sphere normal s, future normal n to the slice, and K=+½ Lie_n(q). Write S_AB=〈∇_A s,B〉 for the second fundamental form of the sphere *inside the spatial slice*, not its spacetime extrinsic curvature. Project to its physical orthonormal screen and remove the screen trace. The observable is

    Q_R=R [K_AB−S_AB]^TF.

It is the trace-free null second fundamental form for n−s with this normalization. Fix a marked asymptotic foliation and retarded clock (or outer observer spheres); no claim of a slicing-independent full Dirac operator. Each piece is internally SU(2) invariant. K comes from A−Γ(E)=γK with real γ≠0; S depends on the intrinsic spatial metric and the marked spheres.

For an explicit first-order gravitational connection readout, bracket a small tangential arm e with two short triad fluxes whose background color normals are u and v. Compare the scalar u_src·Ad_H v_tar for H=Hol_A(e) and H=Hol_Γ(E)(e). Each is invariant under arbitrary local SU(2) rotations, provided the endpoint fluxes transform at their endpoints (or use locally based fluxes). Their simultaneous endpoint and frame variations cancel around the common flat Cartesian background. The difference is (v×u)·∫_e γK to first order. Choose the physical normals to extract either tangential color component. The intrinsic Γ comparison is obtained from spatial triad geometry; we are not defining a nonsmeared full-AL spin-connection operator on arbitrary distributional triads. In linearized TT Fock this is a genuine smooth linear observable after the spacetime/angle smearing below. The physical trace-free K can equivalently be expressed by the coframe and canonical extrinsic tensor directly. S is also measurable from the radial first variation of the screen metric using proper normal displacement. This is a derivative at *fixed spatial time*, not a radial difference holding retarded time fixed.

At a background planar patch with outward s=e_z one has, to linear order for tangential A,B,

    2 δS_AB=∂_z h_AB−∂_A h_zB−∂_B h_zA,
    2 δK_AB=∂_t h_AB.

The first formula follows directly by normalizing the normal covector and linearizing Γ^z_AB. On a sphere the extra connection, basis and curvature terms are O(h_metric/R); the round-screen background trace vanishes on taking TF. For a retarded strain C_AB(u)/R these give R(K−S)^TF→N_AB (N=∂_u C), whereas for the opposite local advanced branch D_AB(t+r)/R their leading terms cancel. Keeping K or S separately would retain opposite-branch noise. The combination is often described using null optical shear; the present point is its actual real-Barbero/triad readout and strong-limit distinction.

For smooth compact angular and retarded-time tests on t=R+u, insert the actual normalized bulk TT plane waves. At the two angular stationary directions khat=±s the longitudinal tensor components h_sA vanish and ∂_A contributes no leading plane-wave factor. The bracket ∂_t−∂_s has symbol −iω(1+khat·s); it is nonzero at the outgoing saddle and zero at the incoming one. Thus the full incoming e^(−2iωR) one-particle amplitude disappears already on this single shell, without claiming that its oscillations alone give norm convergence. For each ω>0 standard angular stationary phase gives the stated calibrated outgoing term. At fixed smooth time test f the squared radial norm is bounded by C ω(1+ωL)^(2M)|fhat(ω)|² for a fixed angular derivative order M and any fixed tangential arm length L. The terms without derivatives have a factor h_metric/R in S, so after multiplying by R they are bounded by the analogous Cω|fhat|² and vanish pointwise by angular oscillation. The single-shell restriction is a well-defined one-particle smearing: the finite-radius worldtube is timelike and the smooth u test suppresses UV. Dominated convergence proves strong one-particle (and Weyl) convergence for each test. One may do the finite-arm derivative before this limit; a common finite tangential arm profile also gives unit factor at the stationary directions. This is a first-order quantum optical observable, not a nonlinear expression evaluated on an unsmeared operator product.

## Why the logarithmic noise suppression cannot be beaten by choosing a better linear window

Let T₀ contain the support of a generic unknown compact news waveform and consider a real smooth switching f supported in [−T,T] and identically one on [−T₀,T₀], so gain is correct for every pulse there. For any single normalized nonvanishing angular polarization, the news vacuum variance is c_G times ∫ |ω| |fhat(ω)|² dω up to Fourier conventions. Fix smooth unit-mass φ₀ supported in the inner interval and ψ_T(u)=T^−1 ψ(u/T) with smooth unit-mass ψ supported in (2,3). Then ∫f(φ₀−ψ_T)=1. In the dual homogeneous norm,

    ∫ |φhat₀(ω)−ψhat(Tω)|² dω/|ω|
        ≤ C[1+log(T/T₀)].

Indeed both Fourier transforms have the same value at zero, giving O(T|ω|) amplitude below 1/T; the middle band costs at most a constant per logarithmic scale; above 1/T₀ both smooth tails are integrable uniformly. Fourier Cauchy–Schwarz yields Var_0≥c/[1+log(T/T₀)]. Together with the dyadic-window upper bound this is an order-sharp variance result for *all* signed switchings of the stated aperture and unit gain. No assumption of dyadic or monotone f in the lower bound.

## Even the optimal quantum measurement on the finite news algebra has only logarithmic error exponent

Let a fixed smooth angular news pulse N₀(u,Ω), compact in [−T₀,T₀], differ from the vacuum, with memory M(Ω)=∫N₀du nonzero. The general comparison of two such classical displacements uses their difference. Use all angular patches if necessary, so a matching smooth tensor g=M/||M|| can be tested. In the local radiative von Neumann algebra generated by news smearings whose time support lies within [−T,T], define p_best(T) to be the infimum equal-prior discrimination error over arbitrary two-outcome measurements on one preparation. The aperture is in *retarded null time*, not an assertion of a uniform finite-R experimental bound for unbounded frequencies.

**Achievability.** In the two coherent Gaussian states the quadrature for a dyadic averaged switching has the same variance at most C/log(T/T₀) and a mean difference ||M||. Thresholding the measured value halfway between the two means gives

    p_best(T) ≤ C' exp[−c ||M||² log(T/T₀)].

The constants include the chosen field normalization. This single linear optical quadrature is affiliated to the local Weyl algebra; no independent-shot assumption enters.

**Converse for every possible local measurement.** Append a *late* compensating news pulse −T^−1 ψ(u/T) M(Ω) with ψ as above. The total classical waveform N_T agrees exactly with N₀ on the entire observation aperture, but has zero total memory. It therefore defines an ordinary global Fock coherent vector. Its one-particle displacement norm has the explicit asymptotic

    ||α_T||² = c_* ||M||² log(T/T₀) + O_(N₀,T₀,ψ)(1),

where c_*>0 fixes the Fourier and gravitational normalization. To prove this, insert Nhat_T=Nhat₀−ψhat(Tω)M into c_*∫₀^∞ ||Nhat_T(ω)||² dω/ω. Below 1/T the cancellation at zero gives O(1). On [1/T,1/T₀] replace Nhat₀ by M at O(ω) error and bound every term containing ψhat(Tω) by its integrable large-argument tail; only ||M||²/ω produces a logarithm. Above 1/T₀ the smooth profiles give O(1). The two states have exactly the same restrictions for the desired hypotheses (vacuum remains vacuum; N_T shifts every local news test by the same c-number as N₀). No outside compensating operation is physically performed; it is a mathematical indistinguishability comparison.

The optimal error for the *global* pure vacuum and N_T coherent states is (1−sqrt(1−F))/2 with F=exp(−||α_T||²), and it is at least F/4. Any local measurement is also an admissible global measurement, so

    p_best(T) ≥ c_(N₀,ψ) exp[−c_* ||M||² log(T/T₀)].

Therefore −log p_best is of order ||M||² log(T/T₀), up to constants and a bounded term for fixed nonzero smooth memory. We did not identify the exact optimal exponent coefficient or prove that linear quadrature saturates the full Helstrom constant. If M=0 instead, N₀ is a single fixed Fock coherent vector globally, and the positive global overlap already gives a T-independent lower error floor. This distinguishes non-Fock infrared memory from finite excitation energy in a way no finite-time yes/no superselection statement would capture.

**Scope and verification.** ALOpticalMemoryResolution.lean checks the cancellation of endpoint terms in a genuine pair of transported flux Grams, the advanced/retarded normal-symbol signs and normalization, and the denominator-free Helstrom overlap bound. The single-shell operator limit, homogeneous-Sobolev capacity argument, explicit coherent extension and optimal-error bounds are analytical. This uses the established radiative infrared framework of [Ashtekar, Campiglia and Laddha](https://arxiv.org/abs/1808.07093) and [Prabhu, Satishchandran and Wald](https://arxiv.org/abs/2203.14334); no infrared finite interacting graviton S-matrix or full LQG physical sector is constructed.
