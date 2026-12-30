[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Inhomogeneous full Lorentzian semiclassical scalar constraint: local nested derivative from smooth variational consistency

The preceding graph-preserving Euclidean constraint was controlled on the true entire growing AL geometry; the Lorentzian piece was then derived exactly for homogeneous diagonal Kasner using cubic symmetry to recover each local nested bracket. That argument alone cannot be extended by simply differentiating a homogeneous restriction. Here replace the symmetry by a genuine local variational consistency argument, valid for all smooth nondegenerate A,E in the specified covariantly irreducible connection class on the torus. It recovers the full inhomogeneous Lorentzian leading symbol and the actual finite graph quantum-to-classical constraint residual. This remains a graph-preserving semiclassical regularization; quantum HH closure, the graph-changing QSD operator and continuum physical constraint solution are not established.

## Smooth Gauss-corrected flux expansions, not only sup convergence

The real global Gauss correction previously used L_h=D_h*D_h with scaled gap L_h≥c h² and actual transported face flux residue r_h=O(h⁴), giving uniform correction O(h³). For spatial derivative estimates one can strengthen that result: the true face/edge sample formulas are smooth in h,x to every fixed order. Expand r_h and the smooth-sampled discrete operator L_h in powers of h; leading L_h=h² L_A+..., with invertible smooth continuum covariant elliptic Laplacian L_A. Sequentially solve smooth equations for the coefficients of
       ψ_h^(J)=Σ_(j=2..J) h^j φ_j(x)
so L_h ψ_h^(J) tends to r_h through order h^(J+2). Each new coefficient is fixed by a smooth continuum L_A equation with source formed from the previous coefficients and the actual finite stencil Taylor coefficients. The resulting residual is O(h^(J+3)) uniformly. The exact graph gradient inverse bound then gives
 ||D_h L_h⁻¹(r_h−L_h ψ_h^(J))||∞
   ≤ ||·||₂ ≤ C h⁻¹ h^(-3/2) O(h^(J+3)) = O(h^(J+.5)).
After dividing by h² for the normalized flux, this remainder can be made smaller than any fixed target power by choosing finite J. Consequently the true exact Gauss-corrected flux family has finite-order smooth expansion in h and x to any needed fixed order. The optional intrinsic root decorations can be made at a still higher power of h so their O(1) localized residuals are negligible. This avoids incorrectly taking a spatial derivative of a merely uniform O(h) normalized flux error. Nearby virtual faces continue to give an exact sampled realization of the corrected fluxes.

## Classical lattice Kbar consistency including its first smooth variation

Use the signed-direction symmetrized graph-preserving Euclidean expression of the preceding result (ordinary plaquettes suffice) and define Kbar_h=γ⁻²{H_E,h[1],V_AL}. On any smooth nondegenerate source samples, not necessarily Gauss-compatible during a test variation, the genuine AL vertex cofactor formula gives the short-link volume bracket B_i=κγ h e_i/2 in Lie-algebra matrix units, plus a smooth O(h²) expansion. Here the coframe e is that of the actual triad E. Non-Abelian Poisson brackets of normalized edge fluxes imply that the volume flow also changes the actual fluxes by O(h³) (normalized O(h)): derivative of the vertex volume is O(h), bracket with a source flux is its O(h²) coadjoint factor, and opposite endpoint action has the analogous bound. All these estimates are smooth in the underlying A,E fields and in their finite Taylor perturbations.

The continuum volume flow is Ȧ=κγ e/2,Ė=0. The actual lattice link-position derivative agrees with that continuum holonomy derivative at leading order, with a discrepancy h²R_i(x)+O(h³) of smooth same-direction coefficients R. Around an elementary oriented square the two oppositely directed occurrences of each leading h²R_i cancel, leaving O(h³): moving adjacent starting points by h changes R smoothly, and intervening true holonomy transports differ from identity by O(h). The elementary same-direction circulation cancellation and the true non-Abelian Lie-bracket variation are checked in Lean. Therefore
    d/dλ (U_ij−U_ij⁻¹)|₀
        =2h² δ_{κγ e/2} F_ij(A)+O(h³),
while dB_i/dλ=O(h²) since B_i/h is smooth in normalized flux and group data whose volume derivatives are O(h). The leading volume-flow derivative of the actual lattice H_E term comes from curvature derivative times B; the derivative of B times the loop is only O(h⁴). Summing gives
   Kbar_h→γ⁻² d/dλ H_E[A+λκγ e/2,E]|₀
          =∫ K_a^i E^a_i = Kbar[A,E].
The latter is the exact closed-slice continuum identity from the earlier Thiemann-bracket result, with unit inner lapse; it needs no imposed Gauss constraint for the test variation at fixed E. The same derivation is valid uniformly for a smoothly one-parameter modified flux array P_e(s)=P_e+h² s δE_i(x), with arbitrary fixed smooth δE and with source A held fixed: normalized modified source arrays have the same kind of smooth expansion, leading smooth triad E+sδE, remain nondegenerate for small s, and target outgoing values are obtained by the actual link transport. The smooth Taylor remainders above can be differentiated once in s with uniform bounds because they come from smooth local matrix/volume functions on a compact nondegenerate set. Thus, crucially, the **first smooth variation** of Kbar_h converges to the first smooth variation of Kbar. This statement is stronger than merely convergence of numbers on smooth backgrounds.

## Recover each genuine local electric derivative

In physical flux units, Kbar_h is a sum of local bounded-stencil functions with overall scale h²:
      Kbar_h=Σ_v h² F_v(g, P/h²),
because H_E's local symbol has scale h, V has scale h³, and the graph Poisson tensor in normalized flux variables scales h⁻². The functions F_v are fixed smooth functions near the nondegenerate data; no negative powers of h occur inside them. Differentiating the sum with respect to a single actual source flux P_e removes h², leaving a finite neighboring-stencil derivative whose value on the smooth expanded data has uniform Taylor form
      ∂ Kbar_h/∂P_(x,i)=D₀,i(x)+h D₁,i(x)+O(h²).
This is a three-vector internal component in the chosen smooth source gauge. The coefficient fields are genuinely smooth from the expanded exact Gauss-corrected data above. For any arbitrary smooth δE test, chain rule in the explicitly varied normalized source array yields
       dKbar_h/ds|₀
          =h⁻¹ Σ_x h³ Σ_i δE_i(x)·D₀,i(x)
            +Σ_x h³ Σ_i δE_i(x)·D₁,i(x) +O(h).
The left side has the finite limit just proved. Multiplying by h and passing to the limit shows the integral against D₀ vanishes for every smooth δE, hence D₀ is identically zero. This uses the full set of independent local variations, not only a symmetry-restricted homogeneous derivative. Now the second term alone converges to the continuum variational derivative. At fixed A and closed slice,
        δ_E Kbar[1]/δE^a_i=K_a^i
because the E·δΓ term is a total derivative for unit weight (the previously established torsion-free identity). Therefore D₁,i(x)=K_i(x) for all components and directions. We obtain the pointwise local result
       ∂ Kbar_h/∂P_(x,i)=h K_i(x)+O(h²)
uniformly on the true smooth Gauss samples. This argument also explains why a homogeneous scalar formula or a localized nonconstant inner lapse would be inadequate. It does not assume convergence of a functional implies convergence of arbitrary local discrete derivatives without the smooth finite-stencil expansion and arbitrary-variation test.

By the real source-trivialized graph Poisson bracket, this proves
 C_i={U_i,Kbar_h}U_i⁻¹=κγ h K_i^a τ_a+O(h²)
for the actual link. Combining the genuine volume bracket B_k=h κγ e_k/2+O(h²) with the true triple matrix contraction
    H_K,h[N]=−4/(κ⁴γ³) Σ_v N ε^(ijk) Tr(C_i C_j B_k)
(with signed-direction average as before) gives its continuum Lorentzian density, by the standard τ triple trace and coframe identity. Thus for all smooth data of the stated geometry class,
 H_h[N]=H_E,h[N]−(1+γ²) H_K,h[N]
       → H_E[N]−(1+γ²)H_K[N],
the actual real-Barbero scalar constraint for arbitrary smooth external lapse N. On genuine vacuum Einstein Cauchy data satisfying the constraints this limiting value is zero for every smooth N. No smooth interpolation of a lattice lapse into the inner Kbar is needed.

## Actual quantum finite graph constraints on the full growing AL wavepacket

Use the same full-support exact Gauss-invariant WKB state and the actual finite graph quantum nested commutators of the preceding homogeneous Lorentzian result:
 B̂_i=[Û_i,V̂]Û_i⁻¹/(iη),
 Kbar̂_h=[Ĥ_E,h[1],V̂]/(iηγ²),
 Ĉ_i=[Û_i,Kbar̂_h]Û_i⁻¹/(iη),
 then the symmetric matrix Lorentzian product and combined scalar. All traced terms are internal-Gauss-invariant and local in a bounded stencil. The high-moment finite-spin tail control depends only on smooth uniform nondegeneracy, normalized flux bounds and fixed word length, not homogeneous symmetry. Choose the product positive Casimir window, and for normalized Q choose smooth square-root replacement on an interval covering the compact positive range of the actual smooth central determinants (with a fixed uniform margin); the spin windows may also be chosen uniformly. Each normalized Q/C deviation from its local classical center has arbitrary fixed moment O_m(e_h^m) as previously, and a bounded number of actual matrix multipliers retains those moments by the finite normalized flux commutator estimate. Thus telescoping the whole local true-versus-smooth word with at most five physical volume factors and seven divisions by η again gives global raw bound O_m(h¹² e_h^m/η⁷).

Use m=24 and η=o(h²⁰) as in the homogeneous proof. On every fixed local support the smooth semiclassical commutator calculus for normalized physical variables has uniform derivative bounds on the compact geometric/symbol window. After the two nested commutators the local C symbol has scale O(1) in generic phase space, but its actual smooth central value above is O(h). The true matrix Lorentzian local term has scale h times a uniformly smooth bounded symbol, plus O(h ε_sc). The full growing WKB chart symbol error gives O(h e_h) per vertex; summing yields O(h⁻² e_h+h⁻² ε_sc)→0; global Casimir projection and true-volume tail costs also vanish. The leading local symbol is the exact classical finite graph Poisson expression just analyzed, and its Riemann sum converges to the actual continuum H[N]. Consequently the genuine symmetric graph-preserving quantum scalar has
      ||[Ĥ_h[N]−H[N]] ψ_h||→0
on this family of actual finite-graph states for each fixed smooth external lapse N, with true area/volume/physical connection concentration maintained. This is an operator state-norm residual result, not merely an approximate expectation. The same holds for finitely many lapses by a finite union/probability bound where appropriate.

This closes the smooth inhomogeneous *semiclassical scalar-expression* consistency bridge for the stated graph regulator and geometry class, including the hard Lorentzian derivative and actual square-root-volume nested commutator tails. It does not prove the quantum constraints close jointly, physical graph states are in an exact kernel, the commutator divided by η satisfies the continuum Dirac algebra, or the usual graph-changing Thiemann operator enjoys the same result. In particular individual norm residual convergence does not justify dividing the difference of two constraints by η; the HH algebra is a separate substantive question.

**Grade:** exact nonlinear su(2) curvature directional derivative and cancellation of smooth same-direction link corrections in Lean. True global finite geometry Taylor correction, first smooth variation, local stencil derivative recovery, Lorentzian density and growing graph quantum tail/semiclassical limit analytical.
