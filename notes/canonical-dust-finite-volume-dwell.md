[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original finite-graph proper-time dynamics at *fixed physical volume*: a dwell-time bound and an exact bound-state criterion

This result is independent of semiclassical packets or a diverging-volume limit. For either original self-adjoint positive HLL dust clock, at fixed microscopic ħ on one fixed material graph, a state cannot spend a lasting fraction of proper time inside a bounded, uniformly noncollapsed geometric region on its continuous energy spectrum. There is a quantitative finite-time version testable from the energy concentration function; no verified spectral density or assumed scattering type of the HLL clock is needed. Conversely lasting residence lower-bounds its actual *normalizable* bound-state weight. Broad high-spin shell counts or large-volume mass quasimodes do not establish such eigenstates.

## A real finite-rank gravitational detector without imposing a spin cutoff on the evolution

Let V_v be the true AL volume and J_e=sqrt(j_e(j_e+1)) the actual elementary Casimir length in area-quantum units on the standard periodic n³ SU(2) graph. Let N=n³, A_v=(1/2)Σ_(e incident v)J_e, J_tot=Σ_e J_e. Fix a physical volume cap V_* and any shape threshold η>0. Measure the joint event P:
  * V_tot=Σ V_v≤V_*;
  * at each occupied vertex A_v>0, V_v≥v_q η A_v^(3/2), with v_q the fixed volume unit.
One may include additional commuting geometric restrictions (e.g. positive lower volume, an upper curvature *effect* compressed inside P) provided one uses an effect dominated by P. No inverse volume at an empty vertex is needed.

The physical spectral projectors commute strongly: every AL volume preserves each incident edge-spin block; on a shared edge different vertices use the commuting left and right generators. Thus these event bounds are ordinary simultaneous bounds, not products of noncommuting high-probability estimates. On P, convexity gives
    v_q η J_tot^(3/2)/√N ≤ V_tot ≤ V_*,
hence P is contained in the *existing* spectral projector J_tot≤R, where R=(√N V_*/(v_q η))^(2/3). The rank D of P is bounded by the finite number N_A(R) of Gauss-invariant spin networks in that total-area cap. For a finite explicit upper bound, gauge-fix a spanning tree in the connected periodic graph. The E−N+1=2N+1 remaining chord variables carry representations of spin at most R. Tree restriction sends each admissible spin network injectively into a tensor product of ordinary SU(2) matrix-coefficient spaces with those chord spin bounds; residual simultaneous conjugation can only decrease dimension. Therefore
    D ≤ [Σ_(k=0 to floor(2R)) (k+1)²]^(2N+1).
The exact area count in canonical-dust-fixed-planck-thermal-count.md gives the sharper graph asymptotic D≤C_graph R^(6N)+O_graph(R^(6N−1)) at large R. Only an upper bound on D is asserted, not an equality of the volume and area projectors. There is no assumption about a bound on spins outside P. In particular the dynamics remains H itself, without a truncated Hamiltonian or repeated projective tests.

## Energy concentration bounds measurable finite-time residence

Given a normalized Gauss state ψ and the **actual** Hamiltonian H, let ν be its spectral probability distribution, Q_ψ(δ)=sup_E ν([E−δ,E+δ]), and p(t)=||P exp(−itH/ħ₀)ψ||². This applies in particular inside any fixed positive finite mass band or at finite energy expectation; there is no thermodynamic limit. For every T>0 and any starting proper time t₀,
    (1/T) ∫_(t₀)^(t₀+T) p(t)dt  ≤  min(1,(π²/4) D Q_ψ(2πħ₀/T)).
This puts an explicit spectral requirement on long residence at bounded regular volume. Localization of the state in a short mass band alone is not evidence for a discrete line.

Proof: use the normalized nonnegative weight w_δ(t)=δ/(2πħ₀) sinc²(δt/(2ħ₀)). Its energy Fourier transform is the triangular kernel K_δ(E,E')=(1−|E−E'|/δ)_+. For every normalized detector vector f, the complex spectral cross measure ⟨f, dP_H(E)ψ⟩=g(E)dν(E) satisfies ∥g∥_(L²ν)≤1: identify the cyclic subspace of ψ with L²(ν) and project f onto it. The time-smoothed overlap is the quadratic form of K_δ in g, including at most unit phases for translating the time window. Its absolute value is at most Q_ψ(δ)∥g∥²: the nonnegative symmetric kernel has row integral ≤Q_ψ(δ), and 2|g(E)g(E')|≤|g(E)|²+|g(E')|². Sum over an orthonormal basis of ran P. To pass to the interval, center the sinc² weight at t₀+T/2 and put δ=2πħ₀/T. Throughout the interval its argument lies in [−π/2,π/2], giving w_δ≥4/(π²T). This proves the bound at the displayed constants. The finite weighted Schur step is proved for arbitrary finite energy sets in stock Lean, not only a handpicked cutoff.

For a state with an absolutely continuous ν having density bounded by b in physical inverse-energy units, there is an even stronger *total* dwell bound without a resolution parameter:
    ∫_ℝ p(t)dt ≤ 2πħ₀ D b .
Indeed Plancherel on each cross measure gives 2πħ₀∫|g(E)|²ρ(E)²dE ≤2πħ₀ b. A broad spectrum by support alone is insufficient: no bounded-density claim is being made for HLL in general.

## Infinite-time criterion, including singular continuous spectrum and degeneracy

Resolve f into the same complex cross measure. In its double spectral integral the rectangular Cesàro kernel is bounded by one, equals one on E=E', and tends to zero pointwise off the diagonal. Fubini and dominated convergence apply to the total variation product of finite measures. The only mass on the diagonal is the sum at their atoms, whether the continuous part is absolutely or singularly continuous. Summing the finite detector basis yields the EXACT identity
    lim_(T→∞) (1/T)∫₀ᵀ p(t)dt = Σ_(E eigenvalue) ||P P_E ψ||²
                                  ≤ ||P_pp ψ||² .
There is a single spectral projector per distinct E, so degeneracy does not get incoherently dephased inside an eigenspace. This also avoids assuming that H commutes with V_tot or the shape condition; normally it does not. In particular a persistent fraction α>0 forces at least α total true point-spectrum weight. If ψ is entirely continuous the limiting residence is zero. For a time chosen uniformly on a long interval the probability that p(t)>a tends to zero for every a>0; this is not pointwise escape at *all* late times and does not exclude returns.

If for every tolerance the state spends near-unit fraction in some finite, regular volume box at long times, it is entirely in the point spectral subspace. Its norm orbit is then precompact and recurrent: approximate by finitely many true eigencomponents, and use simultaneous phase returns on that finite torus. Conversely a pure-point state's total-area distributions are uniformly tight (finite nets of its compact orbit); regular shapes at all times do not follow, since singular exact zero-volume sectors exist. More finely, first take the long-time limit at each fixed cap, then V_*↑∞, η↓0 along a monotone exhaustion. The measured regular residue is Σ_E ||P_regular P_E ψ||², where P_regular retains positive quality at every occupied site. Reversing the projection order would be incorrect unless it commuted with H. The finite-mass large-volume Weyl packets in the previous results escape every fixed box and do not by themselves answer whether this residue is nonzero away from the vacuum kernel.

All statements here are exact for the original H, either clock, on a fixed finite graph and at genuine fixed physical volume and ħ₀. They neither posit nor prove pure absolute continuity, actual new nonzero bound energies, or continuum GR evolution. They supply a test to distinguish confinement, concentration in a narrow approximate mass band, and escape into near-degenerate or large-volume geometry.
