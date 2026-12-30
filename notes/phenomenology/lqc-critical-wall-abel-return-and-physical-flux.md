[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The actual critical-wall layer carries nondegenerate conserved original flux

The [critical a=c physical wall layer](lqc-critical-moving-wall-layer-actual-dynamics.md) has a genuine limiting Abel boundary condition and true geometric volume probabilities. Two further exact physical properties now follow. Its reflected boundary information is a nonlocal positive-kernel Stieltjes return that cannot have a strictly truncated time tail for a nonzero prepared profile. More importantly, the scalar derivative also converges in the original K norm, so the limiting layer has a nondegenerate conserved **actual original Wronskian**: it is not just a scalar positive volume profile. This provides a critical dynamical analogue of the true flux-carrying shallow/steep sectors on finite-ratio scalar windows, without assuming that such limiting waves give a single fixed compact-source bare threshold rigging.

## The critical return kernel, and what its boundary readout measures

Use the preceding notation: σ∈[1,R] with R>1, G_tail compact in (R+η,R+C), the limiting field F(σ,r)=∫₀^r G(σ+c s²) ds. To satisfy both zero endpoint values one imposed ∫_σ∞ G(v)/√(v−σ)dv=0. Write z=R−σ>0 and p=v−R>0 for the tail. The Abel inversion performed there can be evaluated exactly:

    G(R−z)=−1/(π√z) ∫₀∞ [√p/(p+z)] G_tail(R+p) dp.

Indeed interchange the two integrals in the inverse Abel formula, with the compact support away p=0. The inner convolution (int_0^z [(p+u)(z-u)]^{-1/2}du=2arctansqrt{z/p}) by the elementary sine substitution; differentiation in z yields √p/[√z(p+z)]. The sign is from cancellation of the outer endpoint value. The previously imposed finite compatibility moments make the formula smooth enough at z=0: its expansion is the actual moments ∫p^(−j−1/2)G_tail(R+p)dp, all of the specified low orders zero. No extra phase parameter has been fitted.

This is the true leading critical boundary derivative F_r(σ,0), read from the transported angular solution (local rescaled derivative convergence can be obtained by the differentiated estimate below; the integrated geometric measurement already follows from the previous theorem). Its kernel is nonlocal in the preparation's shifted scalar-radius profile. If the return is zero over any open z subinterval it is zero identically for z>0, by analyticity of the Stieltjes transform. Its positive compact support weight √p then makes the signed/complex representing measure unique: expand at large z to get all polynomial moments, or use Stieltjes inversion. Thus a nonzero G_tail cannot have a zero return in an open later interval. The boundary response on any exact finite continuum interval determines the whole prepared tail in this limiting transfer. This is noiseless analytic identifiability, not a proposed stable reconstruction from finitely many measurements, and not an ordinary temporal phase or spectral projector at a point.

## Strong original convergence of the scalar derivative

The previous true rescaled equation in future variable s=R−σ is

    ε F_ss−2cr F_sr−a_ε F_rr−b_ε F_r=0,

where a_ε−1,b_ε and their derivatives are exponentially small on a fixed radial support, ε=1/T₀. The actual error E=F_ε−F has zero initial value and first derivative, vanishes at r=0 and outside the discussed future causal cone, and obeys the perturbed equation with source g of order ε in L². The compatibility moment order M is chosen a little higher if necessary so g_s has the same estimate. The genuine damping energy gave ||E_r||₂=O(ε), ||E_s||₂=O(√ε).

Differentiate that actual error equation in s, put W=E_s. Its source is g_s+(a_ε)_s E_rr+(b_ε)_s E_r, and W has the same Dirichlet and support conditions. At s=0, W=0 and ε W_s=g(0) so its initial energy is O(ε). The unknown E_rr is controlled directly by the original equation:

    a_ε E_rr=ε W_s−2cr W_r−b_ε E_r−g.

Thus the exponentially small coefficient multiplying E_rr can be bounded by a tiny multiple of the differentiated energy norm and the already proved error bounds. Applying the very same future damping identity to W, using Young absorption and Gronwall, gives uniformly on the finite ratio interval

    ||E_sr||₂=O(√ε),   ||E_ss||₂=O(1),   ||E_rr||₂=O(√ε).

No second spatial derivative coercivity of the degenerate limit was presumed; the recovery uses the ε-weighted actual equation.

At fixed original x and t=−T the original scalar derivative on this radial layer is

    ∂t = ε ∂s − c r ∂r.

Also dx=−dr/(cr), ∂x=−c r∂r. On the bounded radial support, ||E_s||_{L²(dx)}≤C||E_sr||₂ by its zero value at r=0, and ||r E_r||_{L²(dx)}≤C||E_r||₂. One more x derivative is controlled by r E_sr and r E_r+r²E_rr. The exact original K bridge from the optical L² and x-derivative norms now bounds the actual scalar-derivative difference by O(√ε) in K. The comparison's εF_s part is O(ε) in that same K norm and its remaining derivative is −c r F_r. Thus both original position and scalar derivative have the stated true leading radial representations. If a boundary derivative point readout is desired, the one-dimensional H¹ bound for E_r (since E_rr is now bounded by O√ε) gives ||E_r||∞→0; the Stieltjes return is an actual scaled radial derivative limit as well.

## Genuine conserved symplectic flux and explicit nondegenerate profiles

In the radial representation write S_F(u)=∫₀∞ F(r)sin(ur)dr. The original integer-number Riemann limit proved for the position measurement extends by polarization to pairings, and now also to the scalar derivative:

    <F,G>_crit=(4/π²)∫₀∞ u conjugate(S_F(u)) S_G(u) du.

This is the exact limiting original Hilbert norm, not the flat radial or optical energy norm. It is nonnegative and strictly positive on nonzero smooth admissible real radial profiles. Let D_r=r∂r. Integration by parts with the true endpoint data gives S_{D_r F}=−S_F−u∂u S_F. The operator 1+u∂u is skew-adjoint in the u du pairing on these smooth profiles since its symmetric product is the boundary derivative of u² times the product. Thus D_r is skew in <·,·>_crit. The actual original scalar Wronskian of two true radial-layer preparations has the limit

    W_crit(F,G)
       =−c[<F,D_r G>_crit−<D_r F,G>_crit]
       =−2c <F,D_r G>_crit.

For real fields it is a real skew pairing. It is conserved through the entire σ∈[1,R] transfer because the finite-ε actual strong original waves conserve their exact Wronskian (their instantaneous H(t) is symmetric), and both position and derivative pairings have now been proved to converge at each clock. This is a true symplectic invariant, not the reduced dissipative radial derivative energy exhibited before.

There are explicitly infinitely many independent nonzero-flux preparations. At σ=R take any real F₀∈C_c^∞((r_a,r_b)), with 0<r_a<r_b finite, subject to

    ∫₀∞ F₀(r) r^(−2m−1) dr=0,       m=1,...,M.

They are finitely many linear constraints and leave an infinite-dimensional space. Its tail data G_tail(R+c r²)=F₀'(r) satisfies every previous compatibility moment: the m=0 condition is ∫F₀'=0, and m≥1 reduce after p=c r² change and integration by parts to exactly these conditions. Radial dilation preserves all of them, because ∫(rF₀') r^(−2m−1)dr=2m∫F₀ r^(−2m−1)dr. Thus the second independent radial profile F₁=D_r F₀ is equally admissible. The corresponding true limiting transfer has

    W_crit(F₀,F₁)=2c ||D_r F₀||²_crit > 0

for F₀≠0. More generally on the full real constrained test space the pairing is nondegenerate: each nonzero vector has this admissible partner. Finite symplectic Gram–Schmidt gives arbitrarily many independent real canonical pairs (and a countable family by induction), preserved by the actual finite-ratio limiting flux transport. They need not come from mutually orthogonal point-volume cutoff states.

This establishes a physical critical symplectic layer, not just a probability distribution and not a consequence of analytic continuation of the subcritical formula. Its exact return kernel is intrinsically nonlocal and its positive finite-ratio current survives the original lattice weights. The construction still varies the initial scaled critical layer with T₀, and neither proves one common global fixed self-adjoint reflection for all such families nor solves the critical fixed-compact-source ordinary raw zero measure. Those are distinct issues from the genuinely conserved original flux demonstrated here.

Lean 4.37.1 LQCCriticalWallFluxAndAbelTransfer.lean certifies the Abel substitution algebra, exact u du radial dilation skew numerator, moment invariance and strictly positive paired current. The Abel integral inversion, differentiated true evolution, and original Wronskian limit are analytic.
