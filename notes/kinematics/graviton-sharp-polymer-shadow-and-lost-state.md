[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The full compact graph shadow of genuine TT graviton Fock states, including sharp flux words

This is a physical comparison at one time between **actual free TT gravity in real Barbero variables** and the abelianized linear loop group U(1)³. No inference is made about non-Abelian SU(2) Wilson path ordering in nonlinear gravity. The regulator smooths the continuum B field transversely and spatially at radius ε before integrating along true fixed embedded arcs. At each ε the holonomies compose exactly. The sharp limit has a concrete positive state on compatible holonomy/flux menus: polymer holonomy labels together with the **original quantum state's** equal-time triad distribution. Merely reporting that a sharp line does not exist as a Fock unitary misses both parts.

## Every nonzero charge-network is suppressed; no TT exception on a one-dimensional graph

Give each primitive edge e of a finite piecewise regular analytic graph an integer internal charge j_e∈Z³, using oriented addition for coincident subarcs and retracings. The finite-radius compact character is exp(iX_(j,ε)) with X=Σ_e ∫ B_(ai,ε) j_e^i dx^a. The true TT covariance gives

    ε³ Var_vac X_(j,ε) → (1+γ²)/(64√π)
                  Σ_e ∫_e [|j_e|²+(j_e·tangent)²] dl.

This applies already to **raw open graph labels**, before imposing linearized Gauss. For a general open network do not set the Fourier current transverse globally. Instead use the full symbol |k| T_(a i,b h)(k) e^(−ε²|k|²) from the start. Each inverse-kernel component, after rescaling, is bounded by C(1+|x|)^(-4): the symbol is a sum of |p| times products of zero, two or four factors p̂. Each term is a finite derivative of a Gaussian integral for the appropriate inverse odd power of |p| (equivalently use a dyadic frequency partition; at frequencies ≤1 the rescaled kernels sum C(1+|x|)^(-4), at higher frequencies Gaussian decay suffices). The arclength-diagonal blowup from graviton-sharp-intersection-and-perimeter.md applies. At almost every point only its own primitive edge contributes, and the Fourier slice is k·tangent=0, where the TT contraction reduces to the same (positive) weight shown. Intersecting endpoints, isolated transverse intersections and finite tangent contacts do not alter the leading integral: finite regular charts give uniform O(r) arclength in balls and hence a dominating integrand. A repeated segment is combined first; it is not treated as an independent source.

Thus the variance diverges for *every* genuine nonzero integer edge-charge vector on the fixed graph. In a normal Fock state ρ, not necessarily vacuum, exp(iX_(j,ε)) tends weakly to zero: the Fock displacement has diverging norm and its matrix elements between any two fixed coherent vectors tend to zero, then use density and boundedness. This also implies Tr(ρ exp(iX))→0 by finite-rank approximation. All nontrivial Fourier coefficients of the compact graph law therefore vanish. Its limit is **full independent U(1)³ Haar** on the primitive edges; quotienting by vertex U(1)³ gives the ordinary linear Gauss AL graph law. The statement is true for any fixed normal graviton preparation. The finite laws are consistent under projection, and continuous compact cylinders are uniformly dense in the projective configuration algebra, so the configuration probabilities tend weak-* to the linearized AL law, not to a smooth random connection. This is not Hilbert-norm convergence of Fock vectors to AL vectors. The older loop/Fock construction and its scope are given by [Varadarajan](https://arxiv.org/abs/gr-qc/0204067); no priority claim is made here.

## What the ordered joint electric/holonomy measurements actually retain

Choose a menu of closed integer charge currents and sharp signed triad fluxes through surfaces whose boundaries miss the tested graph and have the regularity of the preceding note. Choose spans or common finite refinements only where the brackets below exist. The equal-time flux fields F commute. For each such holonomy/flux pair the projected finite-ε scalar bracket [X_(j,ε),F]/i has a finite limit σ(j,F). To see this for individual (not just summed) color components, write each closed color current divergence-free and replace the transverse part P S_Σ by a cross product of k and J_(∂Σ), divided by |k|². The TT bracket then pairs two curves against a torus convolution kernel of order −1, with smooth angular symbol, smooth off the diagonal. Disjoint compact boundaries give convergence under heat regularization. A three-color matched sum gives the more explicit intersection and homogeneous-mode correction in graviton-sharp-intersection-and-perimeter.md. A fixed single color σ is generally **not** the unreduced topological AL intersection rule.

For H_j=compact loop character and V_F=exp(iF), the normal-ordered limit state, with V_F H_j = exp(iσ(j,F)) H_j V_F, is

    ω_ρ(H_j V_F) = 1_(j=0) Tr(ρ e^(iF)).

Indeed if the *total* current after multiplying any word is nonzero, the bounded fixed-flux displacement cannot cancel its diverging one-particle norm; all normal-state matrix elements vanish. If the total current is zero its smooth line parts cancel identically for every ε, and the only factors left are the triad characteristic function and the explicit canonical reordering phases. This establishes all word limits, not merely marginal heat damping. It requires the stated compatible supports; coincident singular boundary contacts are not included.

For a finite menu, let L be its discrete additive charge group and let ν_ρ be the ordinary joint spectral probability of its sharp commuting triads (the centered Gaussian with the computed surface covariance for the vacuum). On ℓ²(L)⊗L²(ν_ρ) one may realize the limiting positive state explicitly:

    H_j |k>⊗f = |k+j>⊗f,
    V_F |k>⊗f(x) = e^[iσ(k,F)] |k>⊗e^[ix(F)] f(x),
    Ω=|0>⊗1.

After quotienting null linear combinations of fluxes and completing the chosen menus, Ω is cyclic for that menu. The sign is fixed here by [X,F]=iσ; with that convention e^(iF) e^(iX)=e^(iσ)e^(iX)e^(iF). This is a polymer holonomy register with a random commuting electric offset in its cyclic state. Bare AL's constant vacuum would instead have zero offset for every ordinary derivative; and the remaining bracket here is the actual *reduced TT* bracket, not the entire nonlinear AL holonomy–flux algebra.

## A concrete loss of physical prediction in passing to sharp data

The above complete equal-time sharp-word state does not contain the full graviton quantum state. If F₀ is one nonzero genuine admissible sharp flux, ρ and e^(isF₀)ρ e^(−isF₀) give identical values for **every** same-time limiting word, because their joint triad probabilities agree. At finite thickness a connection loop with nonzero projected bracket can distinguish the coherent displacement. Even the **same sharp flux at a later free GR time** distinguishes the preparations. For the vacuum and its translated vector, using the physical oscillator flow on each mode,

    [F₀(t),F₀(0)]/i = −(1/γ²) Σ_j |S_j|² sin(ω_j t)/ω_j,

where S_j are the true TT components of the surface source. It is absolutely convergent by the finite sharp-flux variance. For nonzero F₀ it cannot vanish for all t>0: its Laplace transform has one strict sign, since each nonzero term is proportional to |S_j|²/(p²+ω_j²). At any t with nonzero bracket the translated preparation gives a different mean for F₀(t). Hence no autonomous evolution on the equivalence classes of these equal-time sharp state data reproduces the ordinary free-graviton predictions for all normal preparations. This does **not** mean that the Hamiltonian of nonlinear LQG has been ruled out; it pinpoints which equal-time information the sharp projected free-theory limit discarded. Finite-width probes or normalized off-diagonal correlations are not fixed bounded sharp cylinder words and can retain additional information.

Native ALTTSharpPolymerLimit, SHA e93a1f21a8d4d032ad6937ca17a10177949a4faec97d9b38e6303ab005b3bf70, verifies positivity of the actual local charge weight, associative bilinear Weyl phase composition, the electric-offset representation and future physical triad change under an initially invisible connection displacement. TTBarberoReadout and TTLoopSurface supply the real tensor identities. Gaussian convergence, kernel and GNS arguments above are analytic.
