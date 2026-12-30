[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual AL-volume creation on arbitrarily large connected material graphs: a finite-total-energy dilute launch and a compound Poisson quantum limit

Two different scalings answer different physical questions. (I) A translation-invariant **product** of dilute, zero-volume sources, spread across arbitrarily large connected graphs, builds a measurable coherent one-volume mode with size-independent probability at a fixed nonzero physical time and bounded total energy. (II) With every microscopic source populated, the whole probability law of the total AL volume created during the initial 1/√K proper-time window converges to a compound Poisson distribution with a calibrated positive jump. Neither result assumes the genuine graph Hamiltonian decomposes into independent boxes. They cover both original HLL clocks at fixed microscopic ħ, β>0 and sufficiently large but FINITE |2Λ/κ|. No intermediate measurements or modifying pulses occur.

## Source, volume meter and cell geometry

Take the finite trivalent path geometry of canonical-dust-strong-volume-transfer.md. In a material cell its initial normalized spin network θ has exactly zero volume at every vertex and only one possibly active true clock root. There is an orthogonal normalized finite network φ with one newly occupied exterior square and definite total AL volume v=ν√2, all at its center c. It too has only that one possibly active root. With Ω the empty cell, hΩ=0 and, by the positive spectral root transfer for the unmodified clocks,

    a=<φ,hθ>≠0,     m=<θ,hθ>≥0,     s=||hθ||²<∞ .

Here h denotes the actual central h_c acting on the whole finite collar, not a two-level matrix. On these three initial/test states the other roots vanish exactly by the absent-axis identity; the span is NOT declared invariant after evolution. Let m_f=<φ,hφ>, s_f=||hφ||². Place translated copies in the centers of K=k³ disjoint identical material cells on a connected periodic cubic graph. Their fixed side ℓ is large enough that a wide outer ring of edges is initially empty and each central root's entire support is far from that ring. No edges are removed from the physical Hamiltonian.

## I. Finite-total-energy input, macroscopic support, fixed true time

Fix μ>0, K≥max(2,μ), p=μ/K. Start in the pure factorized cell state
    q=√(1−p) Ω+√p θ,       Ψ_K=q^⊗K .
The entire graph initially has physical total AL volume EXACTLY zero. This input is not a particle already shared in a W state and does not require initially entangled laboratories. Define |i> to have φ in cell i and q in all other cells, and Φ_K=K^(−1/2)Σ_i|i>. The |i> are orthonormal, all in the **same** total volume eigenspace v. The physical mass matrix between these two vectors is
    <Φ_K,H_K Ψ_K>=√(Kp) a=√μ a .
The aggregate element does not vanish as material volume grows; the rate at a tagged single cell does.

These are true domain vectors. Acting once on either, H_K is exactly the sum of the individual-cell h on the indicated states. There are no unknown higher-energy powers or exchangeability assumptions on later states. A direct product contraction gives
    <H_K>_Ψ=Kpm=μm,
    ||H_K Ψ||²=Kps+K(K−1)p²m²,
    ||H_K Φ||²=s_f+(K−1)ps+2(K−1)p m m_f
                 +(K−1)(K−2)p²m²+2(K−1)p|a|².
For the last two-branch cross term with distinct marked cells i,j, one root must hit i and the other j; both orders contribute |<φ,hq>|²=p|a|². These are scalar products of one-root images, so no Dom(H²) assumption on a rooted output is made. All bounds are independent of K. Let C_μ>0 bound ||H_KΨ|| ||H_KΦ|| for all K and let g=√μ |a|. At fixed nonzero proper time t=ħ g/C_μ, the exact spectral inequality |exp(−iuE)−1+iuE|≤u²E²/2 with u=t/ħ gives

    |<Φ_K,exp(−itH_K/ħ) Ψ_K>|² ≥ g⁴/(4 C_μ²)>0.

The phase of a need not be real. Since Φ_K is in the v eigenspace, a single final measurement of total physical AL volume also has at least that probability of the exact reading v in every box. At launch its probability was zero. This uses a fixed finite true time, bounded total mass and bounded true energy second moment, not an infinite-density supply of clocks.

More can be read than a global total. Project, at the end only, onto the one-flag sector span{|i>}. The physical Hamiltonian and initial state are invariant under translation by each cell period. In the marked sector this finite abelian group acts freely and transitively, and its invariant subspace is exactly the one-dimensional line Φ_K. Therefore the entire projected output is the coherent zero-momentum vector times the above amplitude; all nonzero crystal momenta in this tested sector have exactly zero weight. If individual cells are read, the accepted locations are equiprobable, each carrying 1/K of the success probability. A coherent herald not distinguishing the location would instead give Φ_K exactly. Local detection of the position *does* erase that coherence. This does not show propagation or unconditioned intercell entanglement: the initial cell phases were coherent, and independent local evolution can also make a coherent collective mode.

A hard initial bound on total area is possible, rather than a maximum spin only. The number of occupied θ cells initially is binomial(K,μ/K), mean μ. Each contributes the same finite actual area A_θ and zero AL volume. Restrict to at most L occupied cells and normalize. The norm error ≤2√(μ/(L+1)) is uniform in K, so choose one sufficiently large finite L to retain the signal. This launch has exact V=0 and total area ≤L A_θ. Its mass norm is ≤L√s: on a fixed initial occupied mask H acts only on those cells, and hθ⊥Ω since hΩ=0; different masks therefore have orthogonal mass images. The initial exact restriction need not preserve independence, though it preserves translations. Separately one may project to true total energy [0,E_max], with uniform norm error ≤2||HΨ||/E_max through every later time by unitarity; choosing a large FINITE E_max retains the observed change. Such a last energy projection need not preserve an *exact* launch-volume or area eigenspace. On a zero-density preparation of this kind, the expectation of the energy in a fixed-size period cell is O(1/K) at all times by positivity, exact periodic translation invariance and conservation of total energy. The signal is a collective one, not nonvanishing energy generated in each cell.

## II. Fully occupied array: count the physical volume quanta without assuming independent dynamics

Now launch Θ_K=θ^⊗K, with all physical volumes still exactly zero and extensive mean mass Km. Use the true observation time t=ħ T/√K for fixed T. The two scalings in this note are not interchangeable. For one isolated cell let V_cell be its true AL volume summed over its vertices. For Borel sets in (0,∞) define the finite positive jump measure

    Λ_T(B)=T² ||1_B(V_cell) hθ||² .

Its total weight is finite because θ∈Dom(h); it has the actual atom Λ_T({ν√2})≥T² |a|²>0 if T≠0. No finite *first moment of jump volume* is needed. In the connected original graph the law of the entire summed AL volume at this observation time converges in total variation to a compound Poisson law of jump measure Λ_T. Equivalently its characteristic function tends to

    exp{ ∫_(0,∞) [exp(ir V)−1] Λ_T(dV) } .

The number of cells with selected center-volume readings v can also be counted directly: use their local center-volume PVM instead of the total cell one; it gives Poisson(T²||1_{v}(V_c)hθ||²), and disjoint positive readout windows give independently marked Poisson counts. No Gaussian fluctuation about a large *initial* volume is used. This is a nontrivial absolute-volume probability law on a vacuum-volume input on one connected material lattice.

### Why the connected unbounded roots really give that law

First temporarily cap spins in EACH root collar: h_{w,J}=P_{w,J} h_w P_{w,J}. These bounded local roots preserve the global spin cap, but the actual output will be uncapped. On capped inputs the different spill vectors (I−P_{w,J})h_w P_{w,J} have mutually orthogonal global excessive-spin configurations when their collars are disjoint. Thus the squared norm of total spill is at most L times the sum of their squared norms with fixed collar-color count L. In the initial array put e_J²=K⁻¹ Σ_w||(I−P_{w,J})h_wΘ_K||²; only one root per cell acts and e_J→0 by strong spin-projector convergence on hθ. Under bounded capped evolution, the derivative of the expected local spill norm squared is bounded by C_J independent of K: this quadratic form is a fixed bounded local observable and only boundedly many capped roots overlap it. Duhamel on the finite capped domain consequently gives

    ||(U_K(T/√K)−U_{K,J}(T/√K)) Θ_K||
      ≤ |T| √L [e_J²+C_J |T|/√K]^(1/2).

Here and below U(u)=exp(−iuH) uses mass-conjugate time u=t/ħ, and fixed ℓ factors are absorbed into C_J. This estimate needs no uniform mixed moments of unbounded roots or guessed unbounded Lieb–Robinson speed. The full target dynamics is the positive form sum from the outset.

For fixed J compare to a sum of OPEN CELL INTERIORS: include all generators centered sufficiently deep in their respective cells to leave an outer ring of links and stars untouched, with their full original capped collars. The omitted seam terms still have bounded norm at fixed J. For each such h_{w,J}, only a bounded number of adjacent cell factors matter. On their product initial states both this seam term AND its product with the first interior Taylor term vanish exactly: initially the seam neighborhood is empty, and acting once in any occupied cell changes spins only in its central root collar, still disjoint from the seam. This is ensured by the buffer when defining the interiors; the cell side is fixed, not increased during the limit. On those finitely many affected cells the bounded interior generator norm is C_J, independent of total K. Its second-order norm Taylor estimate gives
    ||h_{w,J} U_in(u) Θ_K|| ≤ C'_J u².
There are at most C K omitted terms. Integrating their TRIANGLE bound costs C''_J K |T/√K|³→0; merely knowing that the seam kills the launch, without its first derivative, would not suffice. The unaffected cells enter as product unit vectors and hence give no extra prefactor. On the resulting decoupled comparison state there is always a completely unoccupied ring of links at each cell boundary. Thus its full connected graph AL-volume measurement is precisely the sum of the independent per-cell AL measurements, with no ambiguous shared-edge or seam volume.

At fixed J this product has one-cell output η=U_in,J(u)θ. Initially V_cell θ=0 and H_in,Jθ=h_{c,J}θ. On the strictly positive volume spectrum its PVM measure differs in total variation from u²||1_dV(V_cell) h_{c,J}θ||² by O_J(|u|³): the projected state vector is −iu P_>0 h_{c,J}θ+O_J(u²), and the two-vector rank-one trace bound turns this into the stated order. The corresponding mass at zero is adjusted to make total probability one. Summing over the K product factors costs at most K times the one-cell error, hence tends to zero. The comparison is now exactly K rare independent marked Bernoulli trials with common jump law and probability of order 1/K. Couple each to Poisson of the same mean: probability of multiple hits and mismatch of no-hit probabilities are both O(K⁻²) per trial, yielding a total variation bound O(K⁻¹). Finally h_{c,J}θ→hθ in norm, so the jump measures converge in total variation; coupling Poisson processes through their common part passes their sums to the stated compound law. The cap error above is made small AFTER taking K→∞ at each fixed J. This establishes the result for the genuine **unrestricted connected** quantum clocks, not just a lattice of independent model oscillators. The same uniform vector comparison handles the bounded event indicator of ANY Borel volume set; agreement only of a few moments was not used.

This is a fixed-Planck, finite-spin launch; the needed large finite cosmological parameter is chosen once beforehand. The extensive-energy experiment shrinks its proper observation time as specified. A fixed-time positive-density continuum law, or a finite-speed long-distance messenger, does not follow. The separate dilute experiment needs no shrinking time and has a uniform total-energy budget.

Lean checks the two distinct marked-cell contractions, exact mass-moment polynomials, aggregate two-domain-vector response, and arbitrary product total-variation/seam scale budgets. The geometry-changing hθ input is the previously checked true-root matrix element; positive spectral comparison, Poisson limit and original graph domains are analytic.
