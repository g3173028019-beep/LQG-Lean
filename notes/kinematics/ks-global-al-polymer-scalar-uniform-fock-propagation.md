[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual polymer scalar coupled to the whole AL graph: uniform continuum Fock propagation

The preceding global scalar matter limit used ordinary finite-site Schrödinger variables. A genuine polymer scalar has no weakly continuous momentum shift at fixed step; it is not justified to replace its kinetic operator by p² without a growing-graph estimate. Here use an actual fixed superselection lattice of the polymer representation on every scalar site, with genuine unitary step shifts. With a joint shrinking matter step μ=o(h⁵) in the normalized lattice mode units, the actual coupled polymer unitary on the entire AL geometry graph recovers the same massive continuum Fock reduced matter channel under the already controlled geometry window. The proof uses an explicit Hilbert-space sampling comparison, uniform in the growing number of sites.

## Actual coupled polymer Hamiltonian

Keep exactly the geometry-controlled scalar coefficients (true commuting AL edge-area and vertex-volume spectrum, regularized positive-volume floor off the good windows) and the fixed homogeneous reference spatial scale. Normalize scalar variables q_v=√V₀ φ_v, p_v=π_v/√V₀ in units of normalized matter fluctuation ℏ=1. For each graph choose the polymer superselection sector q_v∈μ Z, Hilbert space ℓ²((μ Z)^V) with q multiplication and unitary U_(μ,v) shifting that coordinate by μ. Replace the ordinary p_v² by
     K_(μ,v)=(2−U_(μ,v)−U_(μ,v)^*)/μ² .
This is a genuine bounded nonnegative shift generator at each fixed μ, not the square of a nonexistent infinitesimal polymer momentum. Its real symbol 4 sin²(μp/2)/μ² and local positive form are checked algebraically in Lean. The mass and gradient squares remain true q multipliers and the same area²/volume coefficients. On finite graph, conditional H_(μ,G) is self-adjoint as the positive confining quadratic multiplier (mass m>0, regularized V positive) plus bounded kinetic; the actual joint geometry spectral unitary is well-defined as before. We have not used a continuum p differentiation operator to define it.

## Actual embedding and uniform finite-particle bounds

For fixed h, embed ℓ² into L²(R^V) by mapping the basis at μj to normalized piecewise constant μ-cubes C_j centered there. Write J_μ for this isometry and S_μ=J_μ* for the exact cell-average map,
      S_μ ψ(j)=μ^(−V/2)∫_(C_j) ψ(q)dq .
The projection P_μ=J_μ S_μ is the product of the one-coordinate cell averaging orthogonal projectors. One-dimensional interval Poincaré in each factor and the exact commuting-projection union inequality give
     ||(1−P_μ)ψ|| ≤ C μ (Σ_v ||∂_(q_v)ψ||²)^(1/2),
with C independent of V. In particular S_μ is not simply evaluation of a function at a lattice point; its norm control does not decay with the number of independent coordinates.

Let ψ be any background Fock state in at most n particles, and U₀(t) its normal-ordered background massive lattice evolution. The fixed reference frequency matrix Ω has ω_min≥m>0 and ω_max≤C/h. In the background oscillator basis, each site derivative ∂_(q_v) is a sum of creation/annihilation operators with one-particle coefficient norm ≤C h^-1/2; each q_v has coefficient norm ≤C_m. Repeated action of a fixed number k changes the particle bound by at most k, giving
     ||∂_(q_v)^k ψ||≤C_(n,k) h^(−k/2)||ψ||,
     ||q_v^k ψ||≤C_(n,k,m)||ψ||,
uniformly in v and all V, also along U₀(t) since it preserves the particle bound. Thus the embedding defect is O_n(μ h^-2) (sum over V=O(h⁻³) derivatives). These are actual finite-lattice Fock estimates, not assumptions about polymer states.

## Direct generator comparison on sampled physical states

Translations by μ commute exactly through the cell averages: translating the domain C_j to its neighbor shows K_(μ,v) S_μ = S_μ (2−T_μ−T_−μ)/μ² where T are ordinary translations on L². The one-variable Fourier symbol difference from p² is bounded in absolute value by C μ² |p|⁴ for all p (Taylor small p, trivial large p estimate). Hence on a background finite-particle ψ, the kinetic comparison error at one site is ≤C μ² ||∂_(q_v)^4 ψ||=O_n(μ² h^-2). Sum over V sites, with actual conditional kinetic coefficients uniformly bounded in q-normalization inside the good geometric window, yields O_n(μ² h^-5).

For the degree-two coordinate multipliers, midpoint and cell points differ in each coordinate by at most μ/2. The exact link-square formula
  (x+dx−y−dy)²−(x−y)²=2(x−y)(dx−dy)+(dx−dy)²
bounds the multiplier discrepancy by C μ|q_v−q_w|+Cμ² (and the analogous mass term). Applying S_μ to this discrepancy is a norm contraction by Cauchy–Schwarz on each disjoint cell. Each conditional physical link stiffness in normalized q variables is ≤C h^-2; there are O(h^-3) links. The uniform coordinate moment bound gives the summed comparison error O_n(μ h^-5+μ² h^-5), without requiring neighboring scalar vacuum values to be independent. Mass terms are smaller. Thus for the conditional ordinary Schrödinger H_G from the preceding result,
     ||(H_(μ,G) S_μ−S_μ H_G)ψ||≤C_n (μ+μ²)h^-5 .
All coefficients here are measured actual geometric spectral outcomes.

Combine the previous normal-order perturbation estimate
   ||(H_G−c_G−H₀)ψ||≤C_n δ h^-5/2
on the common geometry window with this new sampling error. Duhamel, using the background evolution preserving particle count and applying the scalar reference vacuum energy subtraction consistently, gives
 ||exp[−it(H_(μ,G)−c_G)] S_μ ψ − S_μ exp(−itH₀)ψ||
      ≤C_n |t| [(μ+μ²)h^-5 +δ h^-5/2] .
The operators are self-adjoint positive up to the scalar constants, and S_μ maps the smooth Gaussian polynomial finite-particle core to the polymer Hamiltonian domain (quadratic multiplier applied to the cell averages has finite norm by the same coordinate moments). The bound extends by density after the stated finite-particle estimate. Comparing embedded J_μ outcomes adds the already controlled O(μh^-2) cell projection defect and the negligible initial sampling normalization. No whole-growing-lattice finite-difference theorem or fixed-dimensional constant is being hidden.

## Actual joint continuum limit

Take the genuine globally Gauss/spatial-diffeo-rigged AL geometry packet of the prior matter result with η=o(h^(33/2)), and common relative geometry window δ=h^(11/4). Its bad geometry probability tends to zero as before. On the good geometry spectrum the above estimate is uniform and δh^-5/2=h^1/4→0. Choose μ=o(h⁵) in the normalized q variables, so all polymer sampling errors vanish. For a product initial state of that actual gravitational packet and normalized sampled finite-particle scalar packet, the exact joint unitary gives reduced matter density converging in trace norm after J_μ embedding to the usual background Schrödinger lattice evolution. This uses spectral averaging over good geometry outcomes and the bad-window probability (unitary norm bound), with the genuine geometry-dependent normal-order phase c_G canceling from the reduced scalar density just as in the prior proof. It is not assumed to cancel from the gravitational coherent state. The background finite lattice Fock evolves with actual massive frequencies m²+Σ 4sin²(k_i h/2)/(a_i²h²), so its normal-ordered continuum Fock limit gives the desired reduced channel on the torus. Density and unitary bounds extend from finite particles to all normal matter initial states approximated under the same embeddings. The convergence is uniform on compact time intervals.

The sufficient μ hierarchy refers to normalized q_v=√V₀ φ_v; in the original site-coordinate units the corresponding step is μ_φ=μ/√V₀=o(h^3.5) in the fixed matter fluctuation normalization, with an additional √η factor if one chooses unrescaled physical quantum scalar amplitude. We make no claim of a continuum limit with fixed nonzero polymer step. This result removes the previous Schrödinger-matter limitation for an explicit polymer regulator while keeping the true AL geometric coefficient operators and their vacuum phase distinction. It remains a massive scalar on frozen smooth spatial geometry (a positive controlled Hamiltonian), not the full graph-changing gravitational/scalar constraint, not time-dependent backreaction, and not a proof that every LQG scalar polymerization has this limit.

**Grade:** finite central-shift positive identity, real half-angle symbol and actual cell-edge square discrepancy in Lean. Tensor cell-averaging comparison, uniform finite-particle bounds, coupled Duhamel and Fock convergence analytical.
