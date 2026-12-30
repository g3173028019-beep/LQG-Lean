[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Domain-correct original Gaussian dust-to-scalar-constraint spectral bridge, and the precise missing Brown operator condition

One should not identify the physical positive dust Hamiltonian kernel with the unrestricted gravitational Dirac constraints just by setting a classical dust density to zero. At the level of actual original operators, however, the Gaussian special structure gives an exact and strong spectral comparison of its full positive fourth-root form with the magnitude of the true signed gravitational scalar. This comparison survives all original closure/domain issues and gives a useful quantum vacuum/master-residual bridge at fixed ħ. The Brown analogue requires a concrete stronger timelike **operator** condition, which is not implied by the classical timelike symbol or generic root positivity.

## The original scalar signed primitive and its genuine positive comparison

Fix the original finite material cubic graph or the already constructed Haar-sector infinite graph, with the actual Gauss Hilbert space and common finite spin test core D. At a vertex let C_v,0 be the ORIGINAL HLL signed scalar finite word (with the exact local volume coframe and nested global Lorentzian commutator), not its principal classical expression. The finite formal adjoint C_v,0^t maps D into D, and satisfies the actual adjoint relation on D. Thus C_v,0 is densely defined and closable, defining C_v=closure(C_v,0). Its absolute scalar magnitude |C_v|=(C_v^* C_v)^(1/2) is a positive self-adjoint operator, regardless of whether the signed C_v itself is symmetric or essentially selfadjoint. No spectral decomposition of the latter is presumed.

For the original Gaussian physical Hamiltonian, the local signed radicand on D is precisely

    T_G,v,0 = C_v,0^t C_v,0,

in the original stated coefficient normalization. It is a densely defined nonnegative symmetric core operator. Let T_v be its specified minimal closure, and use the true original positive realization h_G,v=(T_v^* T_v)^(1/4). In particular **do not** assume T_v is self-adjoint and replace the fourth root by absolute C by fiat. The Friedrichs extension of T_G,v,0 is exactly F_v=C_v^* C_v: its nonnegative form on D is ||C_v,0 u||², whose form closure is the graph-norm square of the specified closed C_v. Since D is the C_v graph core by definition, the represented form operator is C_v^* C_v. Accordingly the minimal closed T_v is an operator restriction of F_v. They can differ if the squared primitive is not essentially self-adjoint.

Consider S_v=T_v^* T_v≥0 and F_v²≥0. Their represented closed forms are respectively ||T_v u||² on Dom T_v and ||F_v u||² on Dom F_v. The former domain is a subset of the latter and the two values coincide where the former is defined. Therefore S_v≥F_v² in NONNEGATIVE CLOSED FORM order. The unbounded positive fractional order comparison follows directly from resolvent order: if A≥B as forms, (A+t)^(-1)≤(B+t)^(-1) for t>0 by the resolvent variational characterization. For 0<r<1, scalar spectral calculus expresses x^r=c_r∫₀^∞ t^(r−1) x/(x+t) dt. The factor x/(x+t)=I−t(A+t)^(-1) preserves the order, and integration of these bounded resolvent forms (with possibly infinite limiting values off the form domains) gives A^r≥B^r as forms. Taking r=1/4 proves

    h_G,v=(T_v^* T_v)^(1/4)  ≥  (F_v²)^(1/4)=|C_v|,           (1)

as an EXACT positive closed form inequality. This is the key result: the actual original Gaussian root dominates the true magnitude of its original signed gravitational scalar even if the minimal squared primitive and Friedrichs extension differ. When T_v=F_v (e.g. if its original squared primitive is essentially selfadjoint), this becomes equality; we do not assume that unresolved property. The argument is gauge invariant and transfers to the already specified infinite graph local tensor factors. It is independent of Planck scale, local metric degeneracy and the prior semiclassical approximation.

Summing (1) in positive form sense gives

    H_G = Σ_form h_G,v  ≥  Σ_form |C_v|.                         (2)

Both sums are on their correct dense form domains; for the infinite vacuum-sector sum the right side is well-defined by the same nonnegative column construction (compact finite spin networks only touch finitely many local terms, and the bare local scalar kills the vacuum). Thus the original finite total Gaussian physical mass form controls the **sum of actual separate scalar magnitudes**, with no simultaneous diagonalization of scalar constraints.

## Actual low energy and exact zero physical sector

For any true original normal state of finite mean Gaussian energy E, (2) gives a bound on the actual scalar spectral measures:

    Σ_v Pr{ |C_v|>ε } ≤ E/ε       (ε>0).

Indeed the spectral projection onto |C_v|>ε lies below |C_v|/ε in positive form expectation. This is a sum of individual Born failure probabilities, not an asserted simultaneous spectral measure for noncommuting constraints. It holds after every actual physical time by conservation of the original H_G energy form, even for rough or degenerate states and arbitrary Planck scale. In particular E→0 gives genuine scalar-magnitude concentration in the original quantum words, not just vanishing of a regular classical constraint symbol or a bounded smoothed detector unrelated to its closed operator. For a finite list of nodes it is a uniform operational approximate vacuum scalar criterion; if ε is decreased along with E, choose E/ε→0. One can also repeat the earlier sequential-projector gentle bound for these individual scalar magnitude projections, retaining its noncommuting finite-list meaning.

From the exact form positivity,

    ker H_G ⊂ ∩_v ker C_v.

Indeed any original zero physical-energy vector has zero expectation in the |C_v| form and hence belongs to its kernel, implying it lies in Dom C_v and C_v annihilates it. Equivalently on the minimal primitive domain `||C_v ψ||²=〈ψ,T_v ψ〉` by approximating in its T_v graph norm, so T_vψ=0 implies C_vψ=0; (1) additionally provides the spectral form comparison away from zero. Conversely every finite-core vector annihilated by all C_v,0 has T_G,v,0=0 and belongs to ker H_G. For arbitrary closed-domain scalar zero states, the reverse inclusion is NOT automatic: one needs that such zero vectors are in the minimal T_v domain and its appropriate kernel. If T_v=F_v at each vertex that reverse implication follows, but we do not infer it just from the formal polynomial and its adjoint. Neither implication makes Gaussian dust scalar-zero states automatically vector-constraint-zero; Gaussian energy controls the scalar, while its physical material momentum is an independent variable. The full vacuum Dirac sector would need independent actual vector constraints and Gauss (Gauss already included here).

There is also a useful weak-limit interpretation with graph and ħ fixed: if normalized states have E_n→0 and converge weakly to ψ, then ψ belongs to the intersection of actual C_v kernels. For any fixed spectral threshold δ, their norm outside the projector onto |C_v|≤δ is bounded by sqrt(E_n/δ), so the weak limit belongs to each such closed subspace, for all δ>0, and hence to ker C_v. This conclusion does not assume convergence in unbounded operator norm or compact spectrum. It explicitly avoids invalid claims about varying regulator Hilbert spaces without a common identification.

## Strong approximate master residual with a genuine higher scalar moment

The quadratic scalar master form M_C=Σ_v C_v^* C_v is a different positive observable, with form value Σ_v||C_v ψ||². Low mean physical Gaussian energy alone controls only the FIRST absolute scalar moment, not its square, so cannot simply identify these two master-like functions. But an explicit useful criterion follows. For some p>2 assume the actual common scalar moment sum M_p=Σ_v〈|C_v|^p〉 finite in the state (or uniformly bounded along the compared preparations); no need for commuting schools. Each scalar spectral measure is positive, and elementary moment interpolation gives

    〈|C_v|²〉 ≤ 〈|C_v|〉^((p−2)/(p−1))
                    〈|C_v|^p〉^(1/(p−1)).

Indeed x²=x^((p−2)/(p−1)) (x^p)^(1/(p−1)); Holder with the reciprocal exponents yields the bound. Applying the same Holder inequality to the sum over sites and using (2), with monotone finite-set approximation on the infinite graph, gives the exact estimate

    q_(M_C)(ψ) = Σ_v ||C_v ψ||²
       ≤ E^((p−2)/(p−1)) M_p^(1/(p−1)).                         (3)

This proves actual strong scalar-master residual convergence to zero for states with mean Gaussian proper energy→0 and uniformly bounded total higher scalar moment. For arbitrary normal mixed states the same spectral measure moments and positive trace arguments apply. As an alternative, on a genuine spectral hard cap of individual h_G,v, the minimal T_v graph identity gives ||C_v ψ||≤δ whenever h_G,v spectral support is ≤δ, since ||T_vψ||=||h_G,v²ψ||≤δ² and ψ∈Dom T_v. Formula (3) is usually more convenient because it assumes no joint root spectral support. None of these imply a vector constraint condition unless additional independent control is supplied. These are actual vacuum/master-domain implications rather than a proof that the physically radiating finite-positive-dust branch is a vacuum solution.

## Precise Brown missing operator condition

For Brown the corresponding original signed radicand is

    T_B,0=C_0^t C_0−(1/4)Σ_a D_a,0^t D_a,0,

with the actual original unhalved vector coefficients. It is not generally a nonnegative symmetric operator; using the absolute fourth root of its adjoint product does not make its signed form nonnegative. A small T_B can result from cancellation between nonzero scalar/vector magnitudes. The finite algebraic relation c²−d²/4=0 at d=2c≠0 illustrates why the scalar and vector do not follow just from null signed radicand. This is not presented as an existence proof of a particular true quantum zero eigenstate with those values.

A concrete SUFFICIENT additional hypothesis for a Brown analogue is a genuine closed **reducing** physical sector K_reg with common dense spin-word core (or an invariant core supplying the corresponding minimal closures), on which the vector norms are quadratically dominated by the actual closed scalar norm with strict uniform margin

    (1/4)Σ_a ||D_a u||² ≤ (1−κ)||C u||²,        0<κ≤1,

as forms on the common core, and the vector closures extend under this form domination to Dom C in that reducing sector. In that specified situation the signed Brown form ||C u||²−Σ||D_a u||²/4 extends to a closed positive form on Dom C, equivalent to the scalar graph norm, hence its Friedrichs extension F_B≥κ C* C. The actual minimal T_B restriction is contained in that F_B. As above (T_B^*T_B≥F_B²) on the reducing sector, and successive fractional-order comparisons give

    h_B≥F_B^(1/2)≥sqrt(κ)|C|.
    |D_a|/2≤sqrt(1−κ)|C|    for each a,

where the latter follows by the same square-root order comparison of the dominated quadratic forms. Thus low original Brown physical energy on SUCH a real operator sector would control both scalar and vector magnitudes, and with corresponding higher moments their master residuals. The reducing/core assumptions are crucial: without them the physical root may leak outside the asserted timelike subspace, or a classical inequality may not define the required closed form. The established regular classical timelike margin of the Gaussian/Brown semiclassical packets, and even finite-time concentration of local signed constraint ratios, do not prove this operator-domination property on a fixed physical quantum Hilbert subspace. Generic original lattice Brown instability makes it especially inappropriate to assume such an invariant sector by analogy with continuum dust. Accordingly the exact demonstrated unconditional bridge here is Gaussian scalar magnitude; the precise conditional Brown bridge identifies an explicit substantive missing quantum-operator condition, not a claim that it has been filled.

**Proof scope:** stock Lean verifies the finite scalar-bound, spectral event sum, exact zero and Brown cancellation/domination algebra. Actual minimal/Friedrichs identification, resolvent fractional order, true root and closed form comparison, spectral probability/weak limits and master interpolation are the analytical operator proof above.
