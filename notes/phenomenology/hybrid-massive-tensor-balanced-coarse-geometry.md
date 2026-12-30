[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True massive hybrid tensor balanced state: resonant physical zero-mode squeezing and macroscopic metric/canonical readout scaling

Use the exact massive hybrid tensor continuum propagation and the positive infrared-balanced state constructed in the preceding packet, with high frequencies chosen from the genuine propagated all-order local adiabatic class. The original resonance is a genuine L² tensor zero mode of the actual source background, and the earlier exact first derivative-in-k² Jost matching supplies its true next coefficient. Here compute the canonical covariance in both the resonant zero-mode direction and its conjugate, then transfer it to actual long-wavelength spatial averaging of the physical tensor metric and momentum. This gives a quantitative physical difference between the realized resonance and a generic nonresonant trajectory in the chosen regular state. It does not assert that the original theory uniquely selects this balanced state, or that this effective linear result is a microscopic quantum-gravity geometry.

## 1. True zero-mode phase plane in physical-area coordinates

The actual canonical tensor mode in physical-area variables is h=μ/a and p_h=a²h' = a μ'−a' μ. This is the genuine original hybrid tensor transformation, with unit symplectic determinant at each finite slice. It is regular because the actual background a>0. In a fixed physical real polarization phase plane write Z=(h,p_h), with symplectic determinant W(v,w)=v_h w_p−v_p w_h. All exact canonical μ zero-solution identities below pass to this physical plane by the same unit-determinant transformation.

Consider an actual resonance C_h=0. Let d=d_L be the true real decaying-left canonical zero solution on the original effective background; d_R=κ d for a nonzero real κ by the true Wronskian criterion. We also use d for its real Cauchy vector in the actual physical (h,p_h) phase plane at the fixed finite slice. This never means a spatial zero Fourier mode is being quantized; it supplies the canonical leading limit of the actual nonzero modes. Since a nonzero ODE solution cannot have both Cauchy coordinates zero at one slice, choose a real phase vector c at that slice with W(d,c)=1. Define canonical readout coordinates
```
X=W(Z,c),      Y=W(d,Z),        Z=X d+Y c .
```
They are real linear canonical quadratures in the actual physical metric and momentum plane, [X,Y]=i in each true oscillator. One may propagate the basis vectors d,c by the exact physical zero-mode transfer to define these adapted coordinates on other finite slices; determinant one is preserved. This is a legitimate canonical choice of zero-direction and conjugate measurement, not a nonlinear redefinition of the tensor perturbation.

Recall the genuine earlier first derivative-in-k² Jost theorem, after removing the harmless fixed tail phases:
```
u_X,scaled = d_X+k² w_X+o(k²),   X=L,R,
w_X''+s_t w_X=−d_X,
W(d_R,w_L)+W(w_R,d_L)=−∫_R d_R d_L dη .
```
The w_X are the real first derivatives of the actual scaled canonical modes, with their established tail bounds. The expansion holds for both original canonical Cauchy coordinates, hence also after the fixed physical symplectic transformation. The restoring normalizations for the two Jost vectors are c_L=1/(√2 α_L), c_R=1/(√2 α_R) and phases +i,−i respectively. The phases have no effect on their real covariance matrices.

Set real two-component coefficient vectors
```
U=(c_L, κ c_R),
V=(c_L W(d,w_L), c_R W(d,w_R)),
A=U·U,   B=U·V,   C=V·V .
```
All these use the true original massive zero modes and their actual first energy derivative, not an arbitrary mode normalization. In adapted coordinates the rephased actual left/right Jost Cauchy vectors have expansions (with j=L or R)
```
k^(3/2) X_j(k)= U_j+O(k²),
k^(3/2) Y_j(k)= k² V_j+o(k²).
```
The leading Y coefficient follows because Y(d)=Y(κd)=0. The first coefficient in the expansion is real as proved in the earlier true derivative theorem; the remainder may be complex and is o(k²), so it does not change the leading covariance products. The real pure Jost covariance matrices in this phase basis therefore have sum P=V_L+V_R with
```
P_XX = k^-3 [A+O(k²)],
P_XY = k^-1 [B+o(1)],
P_YY = k [C+o(1)] .
```
The exact true Wronskian derivative identity gives
```
U_L V_R−U_R V_L
 = c_L c_R [W(d,w_R)−κ W(d,w_L)]
 = c_L c_R κ ∫_R d_L² dη .
```
This is finite nonzero because d_L is the genuine L² zero solution and κ≠0; it equals the signed magnitude of the actual resonance scattering coefficient up to the already fixed phase, whose absolute value is
```
|b₁| = |κ|/(2α_L α_R) ∫_R d_L² dη,     |β(k)|~|b₁|/k .
```
Accordingly
```
A>0, C>0,       AC−B²=(U_L V_R−U_R V_L)²=|b₁|²>0 .
```
In particular the conjugate direction's nonzero coefficient is guaranteed by the true source integrated zero-mode identity; it cannot vanish because of an alignment of the two Jost first derivatives.

## 2. Exact anisotropic balanced covariance and scaled canonical uncertainty

The true balanced covariance V_bal=P/(2√det P), previously proved pure positive and transported by the exact source dynamics, satisfies det P=1+|β|². At this actual resonance the expansions give the sharp directional limits
```
lim_(k→0) k² (V_bal)_XX = A/(2|b₁|),
lim_(k→0) (V_bal)_XY = B/(2|b₁|),
lim_(k→0) k^-2 (V_bal)_YY = C/(2|b₁|).
```
This is stronger than the earlier operator-norm O(k^-2) infrared regularity statement. It identifies the physical zero-mode direction and its squeezed conjugate with exact genuine source coefficients. Each finite-k covariance has det1/4; the scaled canonical quadratures (k X,k^-1 Y) preserve commutation and have the finite strictly positive limiting matrix
```
1/(2|b₁|) [[A,B],[B,C]],
```
whose determinant is exactly 1/4 by the integrated zero-mode identity. There is no arbitrary squeezed alignment: the selected large-variance direction is the actual real resonance solution d in the physical h,p_h plane; the covariance of its canonical conjugate scales oppositely.

For a generic nonresonant source the previous exact zero transfer theorem and balanced construction instead give an ordinary finite positive covariance V₀ of determinant 1/4 on the physical local phase plane. This remains finite under any fixed real symplectic change of readout axes, so no such opposing powers appear. These covariance statements hold for the actual balanced infrared prescription with high k patched to the true local UV adiabatic state as before; the patch does not affect them.

## 3. Physical TT metric and canonical long-wavelength spatial averages

On the continuum use a real symmetric Schwartz tensor spatial test F_ij(x) with nonzero physical TT projection. We retain both actual tensor polarizations and use the genuinely bounded angle-dependent TT projection Π_TT(k̂), equivalent to the sum over the two transverse polarizations in an orthonormal unit-normalization convention. Define the physical test weights
```
I_s(F)=∫ (d³q/(2π)³) |q|^s
                        ||Π_TT(q̂) F̂(q)||²,
s∈{−2,0,2}.
```
These integrals are finite (Schwartz UV, s=−2 locally integrable in three spatial dimensions), and I₀>0. The phase-space test means the same F on field and momentum or on their adapted canonical real linear combinations. This respects any angular polarization-frame ambiguity because the projector is norm bounded and the same scalar covariance applies to both actual TT polarizations. Define the actual spatial average of length scale L by F_L(x)=L^-3 F(x/L), whose Fourier transform is F̂(L k). All physical scale factors in h=μ/a and p_h are their actual finite-time values, independent of these comoving averaging scales; a physical spatial scale is proportional to L on the given slice.

At a resonance denote by X(F_L),Y(F_L) the physical linear tensor quadrature smearing in §1. The exact centered quasifree readouts have symmetrized covariance given by integrating V_bal(k) with the TT test weight. Changing variable q=Lk and applying the exact low-k covariance limits gives
```
lim_(L→∞) L Var[X(F_L)] = A I_-2/(2|b₁|),
lim_(L→∞) L³ Cov_sym[X(F_L),Y(F_L)] = B I₀/(2|b₁|),
lim_(L→∞) L⁵ Var[Y(F_L)] = C I₂/(2|b₁|).
```
For rigor, in the scaled integral on q/L sufficiently small the exact covariance bounds from §2 give domination by respectively C|q|^-2, C, C|q|². Outside this region q is at least proportional to L and the actual high-frequency patched adiabatic covariance has only polynomial growth. For the first scaled entry L^-2 times the covariance is then dominated by a fixed polynomial in |q|; for the third entry L² can be bounded by C|q|² on this region, yielding another fixed polynomial majorant. Schwartz decay of F̂ controls both. The middle entry needs no scaling besides the measure factor. Thus all three limits follow by dominated convergence over the genuine physical momentum projector, with no assumption of a special isotropic test or a restricted infrared safe test subalgebra.

For the generic nonresonant true source let Z=(h,p_h), or any fixed canonical real transformation of it, have local limit V₀. The same argument now gives the whole covariance matrix
```
lim_(L→∞) L³ Cov[Z(F_L)] = I₀ V₀ .
```
This is the ordinary L^-3 volume scaling of each physical averaged quadrature, in sharp contrast to the resonant paired L^-1 and L^-5 behavior of the exact chosen state.

At a realized true resonance arising from the lowest optical Dirichlet eigenvalue λ₁=0, the genuine physical h zero solution has no interior nodes by the ground-state nodeless property. Thus at any fixed regular slice its physical metric component d_h is nonzero. For this actually realized family, h(F_L)=d_h X(F_L)+c_h Y(F_L) has
```
lim_(L→∞) L Var[h(F_L)] = d_h² A I_-2/(2|b₁|)>0 .
```
The conjugate/cross terms are of strictly smaller integral orders. Equivalently at fixed slice its physical metric small-k power (k³ times the scalar-polarization variance, with the conventional positive overall power-spectrum normalization) scales linearly in k, versus k³ at a generic nonresonant slice with a finite positive covariance. This is a genuine long-scale physical metric readout prediction of the chosen balanced state, not a universal prediction of the source quantization. At an arbitrary different excited resonance one should retain the actual d_h coefficient rather than assert it cannot vanish at a node; the adapted canonical limits above remain true independent of this possible metric-component zero. No physical spatial zero Fourier mode is inserted.

## 4. Canonical normalized coarse mode has a positive mixed limiting state at resonance

The exact equal-time commutator for these physical TT smears is
```
[X(F_L),Y(F_L)] = i L^-3 I₀ .
```
Indeed the same test weight and physical TT projection give the canonical symplectic pairing, and its Fourier measure scales by L^-3. Thus at a true resonance the rescaled actual coarse pair
```
X_L=L^(1/2) X(F_L)/sqrt(I₀),       Y_L=L^(5/2) Y(F_L)/sqrt(I₀)
```
has canonical commutator i for every L. The limiting covariance of this one canonical mode is
```
V_coarse = 1/(2|b₁|)
   [[ A I_-2/I₀,  B ],
    [ B, C I₂/I₀ ]] .
```
It is strictly positive; the associated centered quasifree Weyl characteristic functions of the normalized canonical pairs converge by the finite covariance limits. Its determinant is
```
det V_coarse =
 [AC (I_-2 I₂/I₀²)−B²]/(4|b₁|²) > 1/4 .
```
The Cauchy–Schwarz inequality applied to |q|^-1 and |q| with measure d³q ||Π_TT F̂||²/(2π)³ gives I_-2 I₂≥I₀². Equality would require |q| exactly constant almost everywhere on the support of that nonzero weighted measure, which is absolutely continuous and cannot be supported on a single momentum sphere of measure zero; thus the inequality is strict. Since AC>0 and AC−B²=|b₁|², the strict lower bound follows. Hence even though the underlying balanced state is pure modewise, the actual canonically normalized macroscopic averaged pair tends to a **mixed** finite one-mode Gaussian state at resonance (det>1/4), due to superposition of different genuinely squeezed frequency scales. The canonical uncertainty is not lost by the opposite quantum scaling powers.

For the generic nonresonant case normalize both physical averaged phase variables by L^(3/2)/sqrt(I₀); the commutator is again i, and their limiting covariance is just V₀ of determinant 1/4. For the same real tensor test on the two canonical components the coarse limiting Gaussian is thus pure. This sharp difference uses the actual zero-mode transfer and its first k² derivative plus the true wavelength scaling in the spatial smearing, not a macroscopic fluid ansatz.

## Scope

The actual positive balanced tensor state has precise physical zero-mode versus conjugate squeezing and measurable macroscopic TT metric/momentum average scaling. At an actual realized lowest-mode resonance the physical metric variance of a broad spatial average falls as L^-1 rather than the generic L^-3, while the adapted conjugate variance falls as L^-5 and the normalized pair satisfies finite nondegenerate canonical quantum readout. The limiting coarse-state purity behavior differs as specified. These are effective linearized physical observables with the actual source scale factor and zero solutions. They are not measurements of an empirical spectrum, a derivation of microscopic LQG dynamics, or a claim of uniquely selected physical cosmological perturbation vacuum. Lean verifies the finite canonical transformation, Gram determinant, covariance and scaling arithmetic; actual source first derivative, continuum smearing limits and state positivity are analytic as above.
