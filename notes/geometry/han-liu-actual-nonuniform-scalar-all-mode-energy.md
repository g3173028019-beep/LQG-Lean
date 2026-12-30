[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Uniform all-mode scalar lattice energy and finite-energy continuum propagation on actual nonuniform source backgrounds

The original Han–Liu scalar sector previously had a genuine all-high-mode control on homogeneous scalar-zero backgrounds and smooth-resolved propagation on nonzero matter backgrounds. Here the former extends to actual inhomogeneous, evolving gravity and reference-dust geometries (including genuinely nonzero background reference current) provided the independent scalar CENTER is zero. The scalar Hessian then decouples exactly from the rest of the actual nonlinear source, and the true sign-averaged stencil gives uniform full-Brillouin scalar energy estimates, not merely low-momentum consistency. This yields a strong finite-energy propagation interface for the scalar tangent on these nonuniform histories, in contrast to the more restrictive Gevrey theorem still needed for general mixed metric response at nonzero current.

## 1. The actual source and the exact nonhomogeneous scalar Hessian

Use the original massless signed Han–Liu source [2101.07659v1](https://arxiv.org/pdf/2101.07659v1), Eq.(2.65)–(2.68), actual Gauss-invariant gravity × independent scalar Schrödinger physical Hilbert and original self-adjoint generator. Choose one of the already established actual smooth regular nonuniform gravity/Gaussian-dust trajectories of its principal coupled graph dynamics, but with φ=Π_φ=0 in the independent scalar factor. Such a history can have genuine nonzero reference current from its nonuniform gravitational extrinsic-curvature data. The actual scalar term is quadratic in the independent scalar, so those zero values are preserved by the original principal equations and the scalar Hessian decouples from gravity Hessian exactly, even for nonhomogeneous time-dependent gravity. In particular the scalar is not artificially set to zero in a background with a prescribed external stress; the chosen real solution is an exact sector of the actual source. Metric tangent modes may remain difficult and are not included in the uniform estimates here.

At each resolving material mesh μ let the actual evolving normalized physical cell volume be v_μ=V_v/μ³ and normalized actual based flux differences x_i=X_i/μ². These are the actual source coefficients on that graph trajectory, not a frozen sampled external continuum geometry. The previously established regular analytic chart/refinement gives uniform strict nondegeneracy (v_mu≥v_->0), uniformly positive Gram of x_i, and upper bounds and any fixed finite time/spatial coefficient derivative or finite difference on a common regular interval. Define
    A_μ=1/v_μ,   G_μ^{ij}=a_f^4 β² (x_i·x_j)/v_μ.
Both A and the symmetric matrix G have uniform strictly positive upper and lower bounds; let (0<a_-≤A≤a_+), (g_- I≤G≤g_+ I). Their fixed required discrete derivatives and proper-time derivatives are uniformly bounded on the actual chosen histories. These properties refer to the positive orientation regular principal scalar coefficients; they are not asserted for arbitrary fixed-h operator coefficient matrices.

Use the actual scalar normalized canonical momentum P_v=π_v/μ³, so the symplectic cell weight is μ³. For discrete scalar configuration φ define genuine signed first and even increments
    C_i φ_v=(φ_(v+i)−φ_(v−i))/(2μ),
    L_i φ_v=(φ_(v+i)+φ_(v−i)−2φ_v)/(2μ).
The exact source orientation average of Eq.(2.66), proved earlier on the original real flux Gram, yields the actual scalar quadratic Hessian Hamiltonian
    E_μ^(0)(t;φ,P)= (1/2) <P,A_μ P>_μ
                +(1/2) <Cφ,G_μ Cφ>_μ
                +(1/2) sum_i <L_i φ,G_μ^{ii} L_iφ>_μ,
where the real periodic grid inner product has weight μ³ sum_v. Here C uses central differences and L retains the independent EVEN difference term; no centered-only stencil is substituted. Its Hessian in scalar data from the original gravity trajectory is time-dependent, but all coefficients originate from the genuinely coupled source. Set (D_i^+φ=(φ_{v+i}−φ_v)/μ), (D_i^-φ=(φ_v−φ_{v−i})/μ). The exact identities C_i=(D_i^++D_i^-)/2 and L_i=(D_i^+−D_i^-)/2 give
    ||C_iφ||_μ²+||L_iφ||_μ²
        = (||D_i^+φ||_μ²+||D_i^-φ||_μ²)/2
        = ||D_i^+φ||_μ².
This proves true uniform coercivity of the entire scalar gradient for every lattice mode, regardless of high-frequency checkerboard behavior of C alone. It applies to variable positive G via the stated matrix bound and its positive diagonal entries. The even term is crucial; without it the forward-difference energy bound would be false.

## 2. Uniform full scalar energy and every fixed higher order

The actual scalar tangent Hamilton equations on this nonuniform history, with adjoint in the true periodic grid inner product, are
    φ_dot=A_μ P,
    P_dot=−C* G_μ Cφ − L* Gdiag_μ Lφ,                 (1)
where Gdiag has entries G^{ii}. The canonical weight μ³ cancels in these equations. They are linear in the scalar tangent but have the exact actual evolving nonuniform gravity coefficients at finite mesh. There is no artificial Fourier diagonalization for nonuniform q.

Set E_μ=E_μ^(0)+(1/2)||φ||²_μ to include the actual massless zero-mode configuration. The exact time derivative in (1) cancels all spatial force/kinetic cross terms by their true adjoint identities:
    dE_μ^(0)/dt=(1/2)<P,A_dot P>
                  +(1/2)<Cφ,G_dot Cφ>
                  +(1/2)<Lφ,Gdiag_dot Lφ>.
The size of these terms is bounded by constant times E_μ using the positive coefficients and their actual uniform time derivative bounds; the added derivative <φ,A P> is bounded by the same energy by Cauchy–Schwarz. Hence uniformly across the real lattice modes,
    E_μ(t) ≤ E_μ(t0) exp(K|t−t0|),
with fixed K on the common regular background interval. It is equivalent uniformly to ||P||²+||φ||²+sum||D_i^+φ||². No Planck parameter or mesh-scale inverse frequency enters this classical true scalar tangent estimate. Matter-free gravity high-band instability does not follow or disappear from it.

There is also no loss of discrete Sobolev orders for this decoupled scalar sector on the smooth variable background. Let D^α be any product of forward differences and E_{μ,m} the sum of the preceding energies of φ_α=D^αφ and P_α=D^αP over |α|≤m. These forward differences commute with C,L and their periodic adjoints. The exact stencil product identity
    D_i^+(fg)=f D_i^+g+(D_i^+f) T_i^+ g
uses a true shift T_i^+ and does NOT assume a continuum Leibniz rule. Its iteration expresses each coefficient commutator [D^α,A] as sums containing at least one difference of A, with at most |α|−1 differences of the P factor, and only fixed shifts. The differentiated configuration row reads
    φ_α_dot=A P_α + R^P_α, R^P_α=[D^α,A]P.
Using uniform coefficient difference bounds and shift isometry,
    ||R^P_α|| + ||C R^P_α|| + ||L R^P_α|| ≤ C_m E_{μ,m}^{1/2};
the one additional outer C or L difference costs at most one more P difference, within order m. Similarly
    P_α_dot=−C*G Cφ_α−L*Gdiag Lφ_α+R^φ_α,
    R^φ_α=−C*[D^α,G] Cφ−L*[D^α,Gdiag] Lφ.
Here each commutator consumes at least one difference on the coefficient; even after the outer C* or L* there are at most m+1 differences of φ. These are controlled by the genuine differentiated forward-difference energy. Coefficient difference orders up to m+1 are uniformly bounded on the actual regular analytic trajectory. The stencil adjoints and L are bounded by finite combinations of forward differences and shifts (e.g. L=(D^+−D^-)/2), so no extra μ^-1 appears in these estimates. Thus ||R^φ_α||≤C_m E_{μ,m}^{1/2}.

Differentiating the true energies of φ_α,P_α cancels their principal spatial cross terms as before. The extra terms are <A P_α,R^φ_α>, <G Cφ_α,C R^P_α>, <Gdiag Lφ_α,L R^P_α>, and <φ_α,R^P_α>; all are bounded by C_m E_{μ,m}. Summing the finite multi-index list gives
    E_{μ,m}(t)≤C_{m,T} E_{μ,m}(t0)
uniformly as μ→0. The constants use finitely many actual background coefficient bounds and the fixed interval, not a maximum permitted scalar frequency. This is genuine full-lattice scalar stability on the evolving nonuniform source, for all fixed discrete Sobolev orders, rather than an analytic-width-only estimate for a selected resolved band.

## 3. Strong finite-energy continuum propagation

The prior original smooth resolving geometry comparison gives convergence of A_μ to 1/sqrt(det q), G_μ to sqrt(det q) q^{ij}, in the fixed derivatives needed here. On smooth scalar profiles sampled at the material grid the true C*G C force tends to −∂_i(sqrt(q)q^{ij}∂_jφ). The true even-increment term is NOT identically zero at finite mesh; on fixed smooth φ its L φ is O(μ), since L is one μ times a second symmetric difference quotient, and L* on the smooth coefficient times Lφ supplies another μ. Its force is therefore O(μ²). In the regular parity-preserving original background chart with O(μ²) coefficient consistency, all smooth scalar trajectory residuals in (1) are O(μ²) in each needed fixed discrete Sobolev norm by ordinary centered Taylor on the spare strip. More generally their errors include the actual resolving coefficient error if only convergence is used. Apply the just-proved genuine inhomogeneous energy estimate, with forcing (and its first required configuration differences), to the difference between the true finite graph scalar evolution and the sampled ordinary covariant massless wave solution
    φ_dot=P/√q,    P_dot=∂_i(sqrt(q)q^{ij}∂_j φ).
The smooth residual comparison yields strong energy convergence uniformly over the selected nonuniform regular interval (O(μ²) with the stated second-order consistency and sufficiently smooth initial matching). No Fourier cutoff on the unknown scalar lattice evolution is inserted.

The uniform base energy bound also promotes this convergence to arbitrary initial finite-energy (H^1×L²) scalar data on the compact material torus. For a general continuum field use the piecewise cell-average sampling, stable in L² by Jensen. A forward difference of the cell averages equals the average of a translated finite-difference quotient of the continuum field; for H^1 this quotient is an integral of its first derivative along a segment. Hence its grid L² norm is bounded by the continuum derivative norm, uniformly in μ. Recover grid fields as piecewise constant functions and each forward difference as the corresponding piecewise constant discrete gradient; for smooth data these converge to the actual functions and their derivatives. For any H^1×L² data approximate by smooth data in their energy norm, use the two uniform energy stability bounds (the above genuine scalar grid and the standard actual smooth continuum metric wave), and the stable average sampling to make differences uniformly small. Then the smooth convergence proves strong convergence in the reconstructed energy variables for all finite-energy data. No point evaluation of an arbitrary H^1 function is required.

In particular the normalized actual scalar configuration commutator's tangent response to a local canonical momentum impulse G∈L² with scalar center zero admits its continuum smooth/finite-energy detector limit under this uniform scalar propagation, including in the actual nonzero reference-current gravity family. At each fixed finite graph the previously established original signed-source normalized quantum tangent transfer still precedes this step. The scalar tangent decouples exactly, so ordinary actual metric wave finite speed applies to it; compact exterior profiles give zero resolved physical scalar response even if the background reference current is nonzero. This avoids the Gevrey restriction for THIS scalar sector because the independent background scalar center vanishes. Full arbitrary metric and mixed perturbations on nonzero matter centers retain their genuine nonzero-J Gevrey limitation. It does not claim that an arbitrary fixed-h quantum state has uniform unfiltered interacting scalar–gravity propagation or a full relativistic scalar Fock construction on arbitrary histories. The result supplies a uniform classical tangent high-mode estimate and a stronger ordered quantum response interface on genuinely inhomogeneous physical source histories; the exact fixed physical h macroscopic scaling can transport the same controlled ordered comparison as previously established.

**Verification.** HanLiuActualNonuniformScalarAllModeEnergy.lean checks the genuine sign-average increment norm equality, exact shifted Leibniz product, noncommutative spatial-adjoint cancellation of kinetic and gradient energy, higher derivative budget, and coercive zero-mode energy terms. The actual nonuniform source coefficients, uniform variable-coefficient scalar lattice estimates and strong finite-energy convergence are analytic proof above.
