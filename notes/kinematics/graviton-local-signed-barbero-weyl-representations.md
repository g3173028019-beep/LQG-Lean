[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Different real Barbero calibrations are already disjoint on arbitrarily small open balls in the TT Fock comparison

**Question with a fixed operational meaning.** Use the torsion-free two-helicity vacuum of linearized GR on the flat oriented cubic T³, omit homogeneous moduli, set ℏ=1, and compare representations of the **same labeled real Barbero/triad Weyl algebra** in a small open ball O. Then for any two distinct nonzero real Immirzi numbers g,j, the restrictions are disjoint, including j=−g. This is stronger than noticing that a global infinite product fails. One can identify the signed calibration using a single countably infinite family of *commuting, compactly supported* measured quadratures in O. Any finite set has overlapping Gaussian laws. This is a fixed-variable representation comparison; if the observables are translated with the classical change of coordinates, the underlying metric Fock dynamics is the same. It is not an experimental prediction of γ-dependence in torsion-free Einstein gravitation.

See [Rovelli–Thiemann](https://arxiv.org/abs/gr-qc/9705059) for the general nonperturbative quantization-ambiguity question, and [Varadarajan](https://arxiv.org/abs/gr-qc/0204067) for the loop/Fock linearized setting. The argument below uses the project's actual radiative TT normalization, not an assertion that an AL kinematic and a GR Fock vacuum coincide.

## A genuinely local commuting family, not a hidden inverse Laplacian

Let C be the symmetric spatial curl on rank-two symmetric tensors. On TT tensors C is self-adjoint, preserves TT and is σ|D| in helicity σ. In the earlier metric oscillator variables the labeled canonical fields are B_g=Cq+g p and Π_g=−q/g. For a *fixed* real s and real smooth TT test f of compact support in O use

    X_s(f)=B(f)+s Π(C f).

All members of this family commute as Weyl observables: their symplectic form is s[(f,Cf')−(Cf,f')]=0 by integration by parts. Unlike the global pseudodifferential TT projection of an arbitrary cutoff, both f and Cf can be made literally supported inside any ball. Explicitly set Q_ab(k)=|k|²δ_ab−k_a k_b. The twice-filter on a rank-one seed v⊗v has symbol

    2(Qv)⊗(Qv) − (v·Qv) Q.

It annihilates k and is trace-free since Q²=|k|²Q and tr Q=2|k|². This is polynomial of degree four in k, so applying it as a differential operator preserves support and gives zero homogeneous mode. For v=e_x, k=e_z, it is diag(1,−1,0). In any small ball choose a smooth bump equal to (z−z₀)^4/24 near its center as scalar multiplier of e_x⊗e_x; the resulting tensor is nonzero there. Countably many disjoint subballs give linearly independent compact tests. Orthogonalizing finite linear combinations with respect to the positive metric-vacuum form (f,|D|f') retains support inside O. Testing with these compact TT tensors kills linearized spatial-gauge gradients and trace/Hessian lapse contributions; the constructed labels are not long-range TT tails of a local coordinate cutoff.

## Exact Gaussian readouts and a disjointness witness

At each real oscillator the mixed coordinate is (1−s/g)σ|k|q+g p. The metric Fock vacuum has symmetrized Var q=1/(2|k|), Var p=|k|/2 and Cov_sym(q,p)=0. Thus for all the above tests

    Cov_g(X_s(f),X_s(f')) = V_g(s) (f,|D|f'),
    V_g(s)=[g²+(1−s/g)²]/2.

On an orthonormalized sequence the commuting samples are independent centered real normals of this variance. For finite-accuracy bounded readings take the empirical average of cos X_s(f_n), where cos is half the sum of the two opposite Weyls. Its almost sure and strong operator limit in this Fock realization is m_g(s) I, m_g(s)=exp(−V_g(s)/2). Indeed the one-particle labels of the quadratures are mutually complex orthogonal since their real inner products are diagonal and their imaginary parts vanish. Fock factorizes into these modes and their orthogonal complement. Their joint multiplication spectral measure has product-Gaussian vacuum measure as full spectral type, including on excited vectors. The ordinary strong law and uniform boundedness give the asserted strong limit; it is not merely an expected-value comparison.

A fixed known nonzero s and the two settings s,−s obey

    V_g(s)−V_g(−s)=−2s/g,              log[m_g(s)/m_g(−s)]=s/g.

Use the +s tests entirely within a smaller ball O₁ and the −s tests in a disjoint smaller ball O₂ inside O. The two families mutually commute since all cross commutators involve local inner products with Cf supported in the other ball. Independence *between* the two families is not needed. Consequently their two empirical bounded limits identify the signed g simultaneously. In particular the coordinate-only marginal s=0 is blind to the sign. For g≠j at least one of these sequences has different scalar strong limits in the two representations. A nonzero subrepresentation common to the restricted local Weyl algebras would intertwine every finite member, and therefore these bounded strong limits; this is impossible. This proves disjointness on every nonempty ball, even though any finite menu admits common absolutely continuous Gaussian densities.

For orientation, on the full compact mode algebra a would-be unitary fixing the labels would send q↦αq, p↦α⁻¹p+σ|k|(1−α)q/g, α=g/j. The per-mode squared Bogoliubov creation coefficient is [(α−α⁻¹)²+(1−α)²/g²]/4; every unequal pair therefore fails the usual Hilbert–Schmidt condition. That global check alone cannot establish local disjointness; the explicit compact commuting family above does.

## What actual connection histories cannot establish

In the stationary free metric vacuum the single-helicity positive-frequency amplitude of B_g is proportional to σ−ig. Every B-B Wightman function at arbitrary times depends on |σ−ig|²=1+g², not its sign. Gaussianity implies equality, for g and −g, of all connection-only spacetime Weyl words and of finite-width ordered SU(2) Wilson words constructed solely from them (bounded spectral approximations at each time). Equivalently there is a number-preserving mode-dependent phase rotation commuting with the free Hamiltonian and fixing Ω that sends the entire B_g history to the B_{−g} history; it does *not* fix the labeled conjugate triad. The sign-sensitive experiment makes use of the extra mixed observables and their **shared normalization**. It does not claim nonlinear closed Wilson loops by themselves measure a signed Barbero parameter, nor that comparing abstract labels coincides with comparing an identically specified metric observable across parameterizations.

**Native boundary.** ALTTLocalSignedImmirzi checks the actual polynomial TT seed and its nonzero local symbol, signed quadrature, its true metric variance and symplectic bracket, and algebraic injectivity of the two contrasts. Support construction, Gaussian factorization, strong law, local disjointness and the sign-blind time-history argument are analytic. No full nonlinear representation theorem is being inferred.
