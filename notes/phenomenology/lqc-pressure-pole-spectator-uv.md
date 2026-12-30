[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Effective LQC type-II pressure pole: geometric extension, matter obstruction and exact spectator UV divergence

Primary source P. Singh, *Are loop quantum cosmos never singular?*, arXiv:0901.2750, https://arxiv.org/pdf/0901.2750, Eqs.(7),(9),(10),(21),(22), Secs.4.2 and 5. The paper studies the usual modified flat effective Friedmann dynamics and weak curvature events. We use an actual nonzero-density simple-pole branch of the specific source barotropic model; no reliance on the numerical curve's density-endpoint identification in the discussion of Fig.2. We distinguish geodesic extendibility, continuation of that *matter model*, and test-field Fock propagation. The focus is original LQC effective equations plus a specified ordinary minimally coupled massless test scalar, not anomaly-deformed perturbations or full quantum backreaction.

## 1. Actual source equation of state and finite proper-time cusp

Let

    H²=(8πG/3)ρ(1−ρ/ρ_c),
    ρ_dot=−3H(ρ+P),
    H_dot=−4πG(ρ+P)(1−2ρ/ρ_c),
    P=−ρ−ABρ^(2α−1)/(Aρ^(α−1)+B).

Choose B>0, 0<α<1, ρ_s∈(0,ρ_c), ρ_s≠ρ_c/2, and A=−Bρ_s^(1−α). For example ρ_s=ρ_c/4 makes the curvature coefficient explicitly nonzero. This is an actual parameter choice of source Eq.(22). The denominator has simple zero at ρ_s, derivative A(α−1)ρ_s^(α−2)>0. Its residue in ρ+P is

    C = −ABρ_s^(2α−1)/[A(α−1)ρ_s^(α−2)]
      = Bρ_s^(α+1)/(1−α)>0.

Thus for ξ=ρ−ρ_s we have ρ+P=C/ξ+O(1), with analytic regular part near the positive density pole. On the expanding branch H_s=√[(8πG/3)ρ_s(1−ρ_s/ρ_c)]>0. Start at any sufficiently small ξ>0. Evolution approaches the pressure pole in finite proper time t=0, because

    dt/dξ=−ξ/(3H_s C)(1+O(ξ)),
    t=−ξ²/(6H_s C)+O(ξ³).

The inverse expansion in √(-t) is analytic (the coefficient of ξ² is nonzero), so

    ξ=√(6H_s C) √(-t)+O(-t),    t<0,
    H_dot = −4πG C(1−2ρ_s/ρ_c)/√(6H_s C) ·(-t)^(-1/2)+O(1).

H is finite and continuous; a approaches a_s∈(0,∞) with a_dot→a_s H_s. The singular curvature and all tidal components of the isotropic spacetime are integrable in proper time in this local regime, so comoving and generic finite-momentum null/timelike geodesics can be extended through any compatible positive C¹ continuation of a. Their conserved comoving momenta and finite a give bounded, nonzero conversion between proper time and null affine parameter locally. The single and double tidal integrals are finite. This confirms the geometrically weak nature in the precise sense used in the source.

It does not imply the same barotropic matter evolution continues: if a continuation with continuous H_s>0 and continuous ρ satisfied these equations on a punctured right neighborhood with ρ near ρ_s, then

    d(ξ²)/dt = −6H ξ(ρ+P) → −6H_s C<0.

Integrating from ξ²(0)=0 on that side gives ξ²(t)<0 for small positive t. This is impossible for real ρ, independent of which side of the density pole one tries. Changing H sign abruptly is excluded by continuity of a_dot. Thus the original one-sided branch has a metric-geodesic continuation but no two-sided C¹ metric, continuous-density solution of this same simple-pole barotropic evolution with H_s≠0. This is a scoped matter-model obstruction, not a failure of the source's geometric geodesic continuation statement or of LQC strong-singularity resolution.

## 2. Exact minimally coupled test scalar across the local metric cusp

Use conformal time η=0 at the pole, so t=a_s η+O(η²). The actual metric's rescaled ordinary massless minimally coupled scalar mode u=aχ obeys

    u''+[k²−V(η)]u=0,    V(η)=a''/a=a²(2H²+H_dot).

On the physical left branch,

    V(η)=C_- (-η)^(-1/2)+O(1),   C_- =
      −4πG a_s^(3/2) C(1−2ρ_s/ρ_c)/√(6H_s C) ≠0.

Its bounded remainder has integrable derivative near the cusp, since the expansion is analytic in √(-η). To define a sharp propagation experiment, choose any positive C¹ continuation matching a,a' with a right potential C_+ η^(-1/2)+O(1) having bounded remainder of integrable derivative. In particular a smooth C² right continuation is allowed and has C_+=0. Join the positive scale factor smoothly to constants away from this local interval (the original exact effective LQC branch is retained on its open left neighborhood of the pole). Such smooth exterior splices define unambiguous inertial in/out vacuum regions; they are part of this local test experiment, not asserted to satisfy the same singular matter equation globally. Alternatively finite regular endpoints with adiabatic initial/final oscillator bases differing from the corresponding free modes by O(k^-2) yield the same leading ultraviolet coefficient.

The potential is real L¹ on the whole local experiment; hence each exact mode has a unique continuous u,u' integral-equation propagation through the cusp. The Wronskian is conserved from the real equation. For the unnormalized incoming coefficient e^-ikη the Volterra integral equation is exactly

    u(η)=e^-ikη + (1/k)∫_{-∞}^η sin[k(η-s)] V(s) u(s) ds.

By Grönwall sup|u|≤exp(||V||₁/k), and sup|u−e^-ikη|=O(k^-1). In the far future the reflected/negative frequency coefficient is therefore

    β_k=(1/(2ik))∫ V(s) e^(-2iks) ds + O(k^-2).

The remainder bound follows directly from the L¹ norm of the potential and the uniform Volterra estimate, not by iterating a perturbative formal expansion near the singularity.

## 3. Exact high-frequency coefficient and absence of cancellation

With a smooth local cutoff equal to one at η=0, the Fourier transform of η^-1/2 on its positive half-line has leading coefficient √π e^-iπ/4 (2k)^-1/2 as k→∞; for the negative half it is √π e^+iπ/4 (2k)^-1/2. This follows by substituting v=2k|η| into the oscillatory integral, or by evaluating the Abel-damped Γ(1/2) integral and integrating by parts away from zero. The actual smooth splices and the bounded remainder with L¹ derivative contribute O(k^-1); possible finite jumps of that remainder at zero contribute at most the same. Therefore

    β_k= √π/(2i√2) [C_- e^+iπ/4+C_+ e^-iπ/4] k^-3/2
              + O(k^-2).

Both C coefficients are real. The relative phase is exactly π/2, so no choice of the right square-root cusp amplitude cancels this leading production from the given nonzero left cusp. In particular

    |β_k|² = π(C_-²+C_+²)/(8 k³) + O(k^-7/2).

This is a controlled asymptotic of the exact test-field scattering, not a Born assumption about the full mode. On a three-dimensional torus the mode multiplicities imply ∑|β_k|² diverges logarithmically; equivalently in the infinite homogeneous patch the particle number density integral ∫ k²|β_k|² dk has the same divergence. Indeed the lattice annulus count obeys Weyl's k³ volume asymptotic, giving a fixed positive contribution to each large dyadic shell. The comoving produced energy integral ∫ k³|β_k|² dk diverges linearly with upper comoving cutoff. In the chosen static out region the normal-ordered free scalar energy is precisely the positive sum of k|β_k|², so this is not a claim that arbitrary local stress oscillations have the same expression. The in-to-out Bogoliubov map is not unitarily implementable in the ordinary finite-volume Fock representation when all ultraviolet modes are kept, even though every individual mode is propagated uniquely and classical test geodesics extend.

For fixed ultraviolet cutoff the test-field evolution of course remains finite, and a full quantum-geometric regularization or a corrected semiclassical backreacted solution can change the conclusion. A conformally coupled massless scalar lacks the a''/a term and is not covered. The result is that weak classical geometric extendibility does not by itself guarantee finite quantum test-field excitation for this concrete effective LQC pressure-pole branch and physical continuation class. We have not disproved the source's Tipler/Królak classification or established a universal LQC instability.

Lean boundary: companion LQCPressurePoleSpectatorUV.lean gives denominator-cleared residue and phase-norm identities. The actual barotropic effective ODE integration, metric continuation distinction, exact Volterra scattering estimates, Fourier asymptotic and Fock/energy divergence remain analytic.
