[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Uniform finite-resolution original-volume readings on *all* weak traces

For the original negative-exponential LQC constraint and [right-clock variables](lqc-weak-right-observability-and-spectral-variation.md), the true scalar-tail density converges in trace norm for **each** weak solution. The total tail mass had a rate uniform in all weak solutions. Here a full family of nonconstant physically scaled volume detectors inherits a uniform error without assuming a finite volume moment.

Let g(N) be a real bounded volume multiplier g_n and set G=sup|g_n|, L=sup_{n≥1}(n+1/2)|g_(n+1)−g_n|. At the ghost put g_0=g_1, u_0=0. Let β=c²/a². Exactly on the original n row, [g,B]u=−β n[(n+1/2)(g_n−g_(n+1))u_(n+1)+(n−1/2)(g_n−g_(n−1))u_(n−1)]. All true compact supports obey

    ||[g,B]u||²_(K_-1) ≤ 6β² L² ||u||²_K.

Indeed after the two neighbor square bound, summing |u_(n+1)|²/n costs at most twice the original norm; summing |u_(n−1)|²/n costs at most once. The endpoint n=1 is included. This is the nontrivial one-order gain that permits the following weak-solution argument; merely bounding g by G would not establish it.

Use H_τ=D²+τ^-2 B, R=H_τ^-1 and p=u'. Define

    U_g=〈u,gu〉,  P_g=Re〈p,Rg p〉,    J_g=U_g+P_g,
    K_g=Re〈u,Rg p〉,                   X_g=Re〈u,R'g p〉.

Neither Rg nor [g,B] is assumed self-adjoint. Differentiating on smooth data then extending by X₀ density gives the exact two identities

    J_g'=Re〈p,R' g p〉−Re〈p,R[g,H_τ]u〉,
    K_g'=J_g−2U_g+X_g−Re〈u,R[g,H_τ]u〉.

The sign follows from gH=Hg+[g,H]. On τ≥T₀>0, R maps K_-1→K₁ uniformly; g commutes with powers of N, ⟨p,Rp⟩ is equivalent to ||p||²_(K_-1), and ∥R'∥_(K_-1→K₁)≤C τ^-3. The full weak energy is bounded by a constant times H=∥h_+∥²+∥h_-∥². Therefore |J_g'|≤C H[Gτ^-3+Lτ^-2], |X_g|≤C HGτ^-3, |K_g|≤C GH, and |〈u,R[g,H_τ]u〉|≤C LHτ^-2. By true weak scattering, R→D^-2 in relative operator norm, g commutes with D, and the ± cross terms cancel in J_g. Hence

    J_g(∞)=2H_g,          H_g=〈h_+,gh_+〉+〈h_-,gh_-〉,
    |J_g(T)−2H_g| ≤ C H [G/T²+L/T].

Integrate the second identity against T/τ² as in the total-mass result. For all T≥max(1,T₀) this proves

    | aT∫_{log(T)/a}^∞〈Ψ(φ),g(N)Ψ(φ)〉dφ − H_g |
       ≤ (C/T)(G+L)H.

Here C depends only on the fixed Hamiltonian constants and T₀, not on any cutoff, volume, number of occupied channels, or first moment. Taking g=1 gives a denominator H[1+O(1/T)] uniformly. Thus for *every* nonzero weak trace the normalized true volume tail and the normalized asymptotic intensities are uniformly close in bounded-Lipschitz distance on the log-volume line: every test g_n=f(log n) with |f|≤1 and Lip(f)≤1 has L≤3/2 since log(1+1/n)≤1/n. This includes coarse smooth volume windows with a fixed fractional resolution anywhere on the unbounded physical half-lattice. For a smoothed window with log-width w, the normalized rate is O((1+1/w)/T). It is not a uniform total-variation bound resolving every exact high-volume integer from an arbitrary weak preparation. The earlier state-by-state trace-norm limit continues to give those fine readings without a universal weak-data rate.

`LQCExponentialLogVolumeDetector.lean` kernel-checks the actual commutator, the true 1/n neighbor measures including the ghost, the complex per-site quadratic inequality, and the all-support constant 6. Original weak propagation, weighted virial identities and convergence above use the previously established analytic propagator and Hilbert-scale density.
