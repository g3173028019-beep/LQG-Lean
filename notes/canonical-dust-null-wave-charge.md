[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The compact null beam's compensating gravitational momentum in the explicitly reduced polarization field

This addendum only quantizes the free polarized G2 field on the areal patch found in canonical-dust-exact-compact-null-flow.md, treating the aligned beam momentum as a prescribed c-number. It does NOT quantize the complete dust geometry, the transverse conformal factor, or the full LQG graph. The latter has an exact finite cyclic translation, analyzed separately in canonical-dust-marked-translation.md. Background for the canonical choice of field and the vacuum zero-momentum sector: Corichi, Cortez and Mena Marugán, https://arxiv.org/abs/gr-qc/0603006 and https://arxiv.org/abs/0710.0277.

Let A0 be the coordinate transverse area of the marked unit torus (take it as one when the periods were so normalized). Dimensional reduction of Einstein-Hilbert gives the polarized kinetic term A0/(4κ) integral t(P_t²−P_x²)dt dx. It follows directly either by reducing sqrt(-g) R in the diagonal metric (discard the total divergences) or by the sigma-model term −(R/4) tr[(M^-1 dM)²], M=diag(exp P, exp(−P)). The aligned dust has no transverse canonical momentum or anisotropic transverse stress. The generator of rigid x translations of this field, choosing the orientation used in the global budget, is

    Q = integral pi_P P_x dx = A0 t/(2κ) integral P_t P_x dx
      = A0 integral F dx =: J > 0.
      
The areal wave energy (classical expression using P, not yet the time-dependent Fock generator) satisfies
     
    E_wave − J = A0 t/(4κ) integral (P_t−P_x)² dx.
     
At one chosen slice this lower bound is attained by perfectly chiral Cauchy data. It cannot be attained throughout an interval for a nonzero beam: a purely chiral solution P(t,x)=f(t+x) of the free wave equation with its 1/t friction must be constant. Even more concretely, prepare P_t=P_x at t0 with the required J. Then the transport equation for Z=P_t−P_x gives Z_t=−P_t/t0 there, and
    
    E_wave(t)−J = [J/(2t0²)] (t−t0)² + O((t−t0)³).
    
This coefficient is independent of the prepared harmonic or of the shape of the nonzero beam of fixed total J. It is a cost of the time-dependent orbit size, not creation of Brown rest mass.

For the free traveling modes define ξ=√[A0 t/(2κ)]P and π_ξ=ξ_t, discarding the usual time boundary term. The two canonical translation formulas agree because the additional integral ξ ξ_x/(2t) vanishes by periodicity. Exclude or separately treat the homogeneous mode (it carries zero translation charge). The free areal Hamiltonian is one half the integral of π_ξ²+ξ_x²+ξ²/(4t²). Write k*=2π/L. On the usual oscillator Fock space the self-adjoint signed charge has the pure point spectrum of

    Q = ℏ k* sum_{m>=1} m(N_{+,m}−N_{-,m}) .
    
Signs of the mode names can be interchanged without changing the result. Pairing in the nonstationary evolution only creates/annihilates ±m pairs, so the charge sectors are genuinely preserved by the unitary dynamics. In the problem with fixed c-number J, a nonzero exact global-periodicity kernel ker(Q−J) exists precisely when J/(ℏ k*) is an integer. This is a statement about imposing that reduced global condition, not an area spectrum, a superselection rule in every description of the dust, or an obstruction to a classical continuum beam with arbitrary J.

There is an actual spectral floor in each nonzero integer sector q. Use the instantaneous generator at area t, normal ordered against its instantaneous vacuum; its frequencies are ω_m=√[(m k*)²+1/(4t²)]. The transformation from the preferred massless oscillator complex structure is a ±m squeeze with square-summable coefficients on the circle and preserves Q. For any occupation state with N quanta and signed momenta p_i the Euclidean triangle inequality for the vectors (p_i,1/(2t)) yields
     
    sum_i sqrt(p_i²+1/(4t²)) >= sqrt[(q k*)²+N²/(4t²)] .
     
Thus for q nonzero the *attained exact minimum* of the instantaneous excitation energy is ℏ sqrt[(q k*)²+1/(4t²)], a single quantum of the appropriate sign at m=|q|. For any N>=2 the inequality is strictly above that minimum. It is not the energy of |q| distinct fundamental quanta, and is not the Brown rest Hamiltonian. A single-quantum minimizer at one t need not continue to minimize: relative to the simultaneously evolved vacuum, its excess instantaneous energy at t' is ℏω_{|q|}(t')[1+2|β_{|q|}(t',t)|²] by the same Bogoliubov relation. This separates the conserved directed flux, the nonconserved oscillator energy, and the vanishing Brown rest energy in the classical limit of this selected problem.
