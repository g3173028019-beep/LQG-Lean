[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The actual future shear data and their constraints: independently measurable electric/magnetic Weyl memory beyond de Sitter's leading normalized ruler

The general positive-Λ small analytic Einstein–Gaussian family now admits a higher-order physical future expansion, with its genuine spatially varying matter density/current and finite nonzero original graph time propagation. The second normalized metric coefficient is completely fixed by the intrinsic future metric's Schouten tensor. At the next order there is a finite **tracefree electric Weyl datum**, with explicit density and current constraints. The normalized magnetic Weyl tensor is the intrinsic Cotton–York tensor of the future metric. The original HLL graph can read all of these at the already controlled increasing-time epoch; none is obtained by dividing the leading de Sitter curvature constant by a small arbitrary number.

## Exact next-order expansion of the genuine nonlinear continuum

Use notation of canonical-dust-general-future-gaussian.md, h=√(Λ/3), a=e^(ht), write `b=a^(-1)` in this note (not the constant launch mean b used elsewhere), q=a²γ, Θ=hI+S, E=b³ m/√detγ and j_i=b³ J_i/√detγ with J_i conserved. We have in fixed smaller analytic strips
    γ−γ_∞=O(b²),           m−m_∞=O(b²),        S=O(b²).
The exact spatial mixed gravitational equation is
    Ṡ=−3hS−h tr(S)I−tr(S)S−b² Ric(γ)+(g/2) E I.
All quantities are classical curvature tensors/metric endomorphisms in the actual synchronous material coordinates, not extrinsic time derivatives of an unrelated fixed metric. Let
    S₂=−(1/h)(Ric(γ_∞)−R(γ_∞)I/4),             ρ_∞=m_∞/√detγ_∞ .
It is the unique coefficient satisfying h S₂+h tr(S₂)I=−Ric(γ_∞), as verified by its three-dimensional trace. Subtract b² S₂ from S. Because of the already established *full spatial derivative* convergence, b²[Ric(γ)−Ric(γ_∞)]=O(b⁴); E=b³ρ_∞+O(b⁵), and the quadratic S term is O(b⁴). The actual residual Y=S−b² S₂ therefore obeys
    Ẏ=−3hY−h tr(Y)I + b³(gρ_∞/2) I + O(b⁴).
Take the trace. Its damping is −6h, yielding
    tr Y = b³ gρ_∞/(2h) + O(b⁴).
Its tracefree part has damping −3h and forcing O(b⁴). The derivative of a³Y^TF is consequently O(b), integrable from any regular time to infinity. Thus it tends to a finite analytic tracefree tensor S₃^TF with error O(b). Together
    S=b² S₂+b³ S₃+O(b⁴),       tr S₃=gρ_∞/(2h).
This is a genuine asymptotic coefficient extraction from the nonlinear equation, not an assumed late series: the integrable variation-of-constants bounds exclude an omitted b³ log b contribution. Uniform spatial derivative estimates hold on still smaller reserve strips, and the actual evolution also controls the proper-time derivative of the residual. Since γS is self-adjoint, the extracted coefficients are self-adjoint with respect to γ_∞.

The remaining two evolution equations now give
    γ=γ_∞−(b²/h)γ_∞ S₂−(2b³/(3h))γ_∞ S₃+O(b⁴),
    m=m_∞+(b²/(2h)) ∂_i(γ_∞^(ij)J_j)+O(b⁴).
The first follows by integrating γ̇=2γ S; the second follows from ṁ=−b²∂_i(γ^(ij)J_j). All factors refer to the common fixed material frame; no time-dependent relabeling is used.

## Independent future gravitational constraints

At order b² the actual scalar constraint
    R^(3)(q)+θ²−tr(Θ²)=2Λ+2gE
gives R(γ_∞)+4h tr S₂=0; at order b³ it gives 4h tr S₃=2gρ_∞, exactly the trace already obtained independently from the spatial evolution. The momentum constraint is
    ∇_j S^j_i−∂_i tr S=−g j_i.
At order b² the left side vanishes identically by the contracted Bianchi identity of γ_∞, because ∇_j Ric^j_i=(1/2)∂_iR and the Schouten subtraction is R/4. At order b³ the actual nonzero vector source constrains the boundary shear:
    ∇^(∞)_j S₃^j_i − ∂_i tr S₃ = −g J_i/√detγ_∞ .             (2)
This is a nontrivial gravitational boundary Ward constraint on the evolved geometry, not a declaration of independent free transverse data at arbitrary density. The connection correction in ∇ from γ−γ_∞ is O(b²) multiplying S=O(b²), so it cannot alter the b³ equation. The remainder bounds justify taking these ordered coefficients with spatial derivatives. At a fixed arbitrary boundary metric/matter profile we do not assert that every S₃ satisfying (2) can be reached by an admissible positive constrained initial quantum state.

## Actual four-dimensional electric and magnetic Weyl coefficients

Let the future normal n=∂t and use the curvature convention R^ρ_(σμν)=∂_μ Γ^ρ_(νσ)−∂_ν Γ^ρ_(μσ)+…, signature −+++. Define electric Weyl `Ecal^i_j=q^(ik) C_(k0j0)` and magnetic Weyl `Bcal^i_j=(1/2) ε_q^(ikl) C_(kl0j)` with the chosen oriented normal and volume form. In synchronous gauge R_(0i0j) has mixed component −Θ̇−Θ². The actual Gaussian Ricci tensor has R_ij=(Λ+gE/2)q_ij, R_00=−Λ+gE/2 and R_0i=−g j_i. Weyl trace subtraction gives exactly
    Ecal=−Ṡ−2hS−S²−(gE/6) I
        = Ric^(3)+θΘ−Θ²−(2Λ/3+2gE/3) I .
The first line shows the cancellation of the de Sitter part and of the ENTIRE b² Schouten term. The second is the independent instantaneous gravitational expression (using the actual spatial Einstein equation) suitable for a physical geometry meter without time differencing. Thus
    lim a³ Ecal = E_∞ = h[S₃−(tr S₃)I/3],
and it is tracefree by the separately verified trace equation. Its divergence is fixed by (2):
    ∇^(∞)_i E_∞^i_j = (g/3) ∂_j ρ_∞ − h g J_j/√detγ_∞ .
In particular simply setting the electric datum transverse in a free vacuum construction would miss the actual material constraints of this sector.

For the magnetic tensor Codazzi gives R_(kl0j)=R_(0jkl)=−∇_k Θ_lj+∇_l Θ_kj with Θ_lj=q_lm Θ^m_j. The full Ricci trace subtraction therefore yields
    Bcal^i_j = − ε_q^(ikl) ∇_k Θ_lj
               − (g/2) ε_q^(ikl) q_kj j_l .
With ε_q^(ikl)=b³ ε_(γ)^(ikl) and q=b^-2 γ, the explicit physical current term is O(b⁴). The contribution from hI is zero by metric compatibility, while S₂ gives the leading b³ curl. Hence
    lim a³ Bcal^i_j = B_∞^i_j
         = (1/h) ε_(γ∞)^(ikl) ∇^(∞)_k [Ric(γ_∞)_lj−R(γ_∞)γ_(∞,lj)/4].
This is the intrinsic Cotton–York tensor (with the stated orientation) of the nonlinear spatial boundary metric. In three dimensions its usual symmetry, tracefree and zero divergence follow from intrinsic curvature Bianchi and the Schouten identity. No extra independently specified magnetic curvature mode was inserted, and the actual finite-time matter-current trace terms were not omitted from the equation; they are subleading at the stated rate. The unrescaled electric and magnetic physical tides themselves decay as a^-3, compatible with de Sitter's local isotropization.

## A nonzero electric tidal memory on explicitly physical data

For an independent nontrivial check use the formal analytic reference derivative at de Sitter, with q(0)=I and isotropic expansion perturbation F= f cos(kx), k≠0 as in canonical-dust-future-intrinsic-memory.md. Momentum conservation gives J_i^(1)=2∂_iF/g and the conserved material mass limit derivative
    m_∞^(1)=6h F/g−ΔF/(g h).
At this reference transverse symmetry makes S₃^(1) diagonal with yy=zz; write its Fourier coefficients A₃,B₃,B₃. Constraint (2) at that nonzero x-mode gives −2∂_x B₃=−2∂_xF, hence B₃=f. The trace equation fixes A₃+2B₃=3f+|k|² f/(2h²), so
    (E_∞^(1))^x_x−(E_∞^(1))^y_y = |k|² f/(2h) .
This is a genuine four-dimensional tidal component transported from matter data, with no dependence on an initial transverse shear insertion; it is not a bare coordinate ruler. At linear order this scalar seed has conformally-flat intrinsic boundary metric and zero Cotton–York; the magnetic memory formula does not force a nonzero value in that special linear sector. The nonlinear analytic future-map solution preserves uniform complex coefficient bounds even for S₃, since its convergent integrated derivative tail is uniform O(b). Hence the displayed electric response derivative persists by continuity at small POSITIVE mean ordinary density and yields an actual strict nonzero boundary tidal difference for a small fixed physical inhomogeneity, along with the already computed intrinsic curvature response. The de Sitter derivative is used mathematically, not as a zero-mass graph clock launch.

## Read the true outgoing tides from the unmodified original graph

The Gaussian original unfiltered refinement of canonical-dust-general-future-gaussian.md has normalized geometry/constraint errors o(a(T_μ)^(-4)) on a reserve derivative strip at its realized epoch T_μ=c log(1/μ). The actual co-triad metric, compatible spin connection/extrinsic endomorphism, smooth spatial intrinsic curvature stencils, and original local scalar/vector physical matter readings can be combined according to the above electric instantaneous expression and Codazzi curl. These are regular geometric meters of the actual propagated configuration, not an asserted exact noncommuting graph Riemann operator or a new quantum curvature Hamiltonian. Their error o(a^-4) suffices even after multiplying by a³: the spatial derivative coefficients are smooth on the uniform normalized metric chart with actual factor a^-1 or a^-2 as appropriate, and the power cancellation is made in the readout. Thus the normalized measured electric and magnetic tidal fields tend uniformly to E_∞, B_∞ on the torus, with the stated physical boundary constraint and the verified nonzero electric mode. γ_∞ and ρ_∞/current are already resolved by the same history. A fixed-material-region average or Fourier coefficient of these gauges' orthonormal tensor contractions can be chosen as a bounded calibrated quantum meter at each μ.

Choose a single diagonal h_μ per finite graph for its entire original regular observation interval and the finite set of normalized probes, using the already established true positive-root packet concentration and no intermediate replacement by continuum data. One can first combine the bounded normalized geometric component estimates in the physical regular chart and choose their tolerated absolute errors below the actual a^-3 tidal scale; the number of probes is finite on each mesh. The fully nonuniform four-dimensional tidal response and intrinsic boundary geometry then arise from the same once-launched original physical graph's evolution. This is not a claim of regulator-independent finite-Planck curvature moments for all states or of general Brown ultraviolet stability.

**Proof scope:** stock Lean checks the three-dimensional Schouten coefficient, independent trace balance, tracefree electric Weyl formula, contracted-Bianchi cancellation of the complete a^-2 momentum term, exact nonzero de Sitter scalar-tidal Fourier response and graph error scale. The full nonlinear coefficient extraction, geometric Weyl/Codazzi identities, evolution of future constraints and physical increasing-time original graph readout are the analytic arguments above.
