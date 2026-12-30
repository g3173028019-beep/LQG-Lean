[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full quadratic rigging before projecting gravity: the nascent negative level

In the original 4n model fix γ, c₀=√(12πG)>0, genuine finite gravitational tape g, and a bounded square-integrable scalar momentum profile h continuous at 0. Work on the positive scalar-momentum half p≥0 but **do not spectrally project the kinematic gravitational test** before applying the regulated constraint C=p²−c₀²H. Its infinite-resolution positive shell has no negative-gravity solutions. The question here is whether the finite-resolution approximation to it is uniform in the self-adjoint extension when a negative level approaches zero.

Let w=π/2, β±=π/2±wκ modulo π, 0<κ<1. The lowest negative Bessel orders are κ on the plus side and 2−κ on the minus side; all the other involved orders are bounded below by one. Write b_g(ν)=∫(Ug)Jν ds/s, a known exponential times a polynomial for a finite tape. The squared norm in the newborn negative eigenstate is exactly 2κ|b_g(κ)|², tending to zero linearly if b_g(0)≠0. In the double scaling κ=λ√ε/c₀ for a fixed λ>0:
```
 lim_{ε↓0} [Q^full_{ε,β+}(g,h)−Q^full_{ε,β−}(g,h)]
       = |b_g(0)h(0)|²/c₀  ×  F(λ),
 F_box(λ)=λ sqrt(max(1−λ²,0)),
 F_Abel(λ)=λ/[√2 D sqrt(D+λ²)],     D=sqrt(1+λ⁴).
```
Q is the undressed positive quadratic-group average with box density 1_{|C|≤ε}/(2ε), or Abel lapse density ε/[π(C²+ε²)]. No subtraction of the possibly logarithmically divergent *individual* positive contributions is hidden; the difference is formed at equal finite ε before taking the limit.

## Newborn contribution: direct scalar momentum integral
The box negative readout from this mode alone is
```
 [2κ|b_g(κ)|²/(2ε)] ∫₀^{sqrt(max(ε−c₀²κ²,0))}|h(p)|² dp .
```
Rescale p=√ε y to get F_box. For Abel the same change of variable leaves (2λ/π)∫₀∞dy/[(y²+λ²)²+1]. Bounded h and the integrable quartic permit dominated convergence on the entire ray. For D=√(1+λ⁴),
```
 ∫₀∞ dy/[(y²+λ²)²+1] = π/[2√2 D√(D+λ²)] .
```
To see this directly put y=√D u, a=λ²/D. For I=∫₀∞du/(u⁴+2au²+1), u↦1/u gives also I with numerator u². Their sum becomes ∫[1+u^(−2)]du/[(u−1/u)²+2(a+1)]=π/√[2(a+1)]; this also applies to the positive-continuum bound below, with −a. All other negative modes are absent for ε<c₀² in the box and contribute at most ε‖g‖²‖h‖²/(πc₀⁴) to either Abel result, since each remaining order is ≥1 and their total projector weight is bounded by ‖g‖². This does not illegitimately sum infinitely many uniform errors for unweighted states.

## Why the positive sides cancel in this comparison
Write B±=b_g(±ik), U=(B++B−)/2, V=(B+−B−)/(2i). On k>0 the true positive row is Nβ[−sinβ U/cosh(wk)+cosβ V/sinh(wk)]. For complex g use the actual complex squared norm. In the symmetric β± pair sinβ and Nβ are equal, cosβ has opposite sign with absolute value ≤wκ. At small k, U=O(1), V=O(k), Nβ²=k tanh(wk)/[cos²β+sin²β tanh²(wk)]≤C uniformly for κ small. At large k the finite-tape raw Bessel overlaps grow only polynomially and the hyperbolic factors decay exponentially. The **entire difference of continuum densities** is therefore bounded in absolute value by Cκ times a fixed bounded weight decaying exponentially times a polynomial at infinity. This does not assert smallness of the individual densities near zero relative to the exactly vertical one.

For the positive continuum set Lε(k)=∫₀∞|h(p)|² δε(p²−c₀²k²)dp. In both regularizations Lε(k)≤C‖h‖∞²/(√ε+c₀k). For box, the root lengths give this directly after p=√ε y. For Abel, the dimensionless integral is ∫dy/[(y²−a²)²+1]=π√(D+a²)/(2√2 D), D=√(1+a⁴), a=c₀k/√ε, bounded by C/(1+a). Thus integrating the above density difference gives O(κ[1+|log ε|])=o(1). This isolates the actual negative-mode contribution in the **full**, not merely spectrally preselected, difference.

## Profile, what commutes, and what does not
F_box has compact support up to λ=1, maximum 1/2 at λ=1/√2. F_Abel has no sharp cutoff and F_Abel(λ)~1/(2λ²) at infinity; its maximum is 1/(2√2) at λ=3^(−1/4). In fact with y=λ²/D one has 2 F_Abel²=y(1−y). For the original |ν|=4 site the prefactor is 4|h(0)|²/[c₀(1+γ²)], so the finite asymmetry is not an unspecified normalization. If either vertex factor vanishes, this leading asymmetry vanishes. If b_g(κ) vanishes to order j at κ=0 then the spectrally isolated newborn term itself is of order ε^j for fixed λ with h(0)≠0 (the *full* difference may then be led by the positive O(κ log ε) remainder).

For fixed nonvertical β, every negative mode disappears as ε↓0. At fixed ε, sending the newborn order to zero first also kills its contribution because its projector weight vanishes. These two iterated limits for the **newborn term** both vanish, yet the joint limit is nonuniform and has the profiles above. There is no normalizable physical zero mode added here. When the gravitational sector is projected to positive energies **before** regularization, the asymmetry of the two resulting raw gains tends to zero in this same scaling. This distinguishes a regulator diagnostic from a new late-time cosmological state or a change of the positive physical Hilbert space.

## Absolute crossover relative to the resonant extension, not just its two-sided difference
One can isolate the positive-continuum redistribution as well. Write Q_0 for the *same* regulated, non-preprojected test at β₀=π/2 and let A=|h(0)b_g(0)|²/c₀. For both regulators and either side, in the same fixed λ scaling,
```
 lim (Q_{ε,β±}−Q_{ε,β₀}) = A [−C_reg(λ)+1_{plus} F_reg(λ)] .
```
Here C_reg>0 is the same positive continuum suppression on both sides; it is not the measured newborn weight. Denote
```
 L_box(x)=[√(x²+1)−√max(x²−1,0)]/2,
 L_Abel(x)=Re (x²+i)^(−1/2)/2,
 C_reg(λ)=(2/π)∫₀∞ λ² L_reg(x)/(x²+λ²) dx .
```
The Abel root is the principal one approached with positive imaginary part. The exact real box profile is
```
 C_box(λ)=λ/π [√(1+λ²) asinh λ + W(λ)],
 W(λ)=√(1−λ²) acos λ          for 0<λ<1,
        0                       at λ=1,
       −√(λ²−1) acosh λ        for λ>1 .
```
In particular C_box(λ)~λ/2 at the origin, while C_box=(log(2λ)+1/2+o(1))/π for λ→∞. Near the window edge λ=1 the continuum term is regular (the two real formulas continue analytically). The square-root cutoff cusp in the **full** plus-side answer arises solely from the newborn negative level; it is not a cusp in the positive scattering density. The Abel profile has no such cut. A branch-unambiguous alternative for C_Abel useful for direct evaluation is
```
 C_Abel(λ)=(1/π)Re ∫₀¹ λ² dt/[λ²+(i−λ²)t²] .
```
Equivalently integrate this scalar rational function using atan; this representation avoids passing a logarithm through its branch cut.

**Derivation of the continuum limit.** Put s=sinβ, c=cosβ, t=tanh(wk), D²=c²+s²t². The true positive density minus the exactly vertical one decomposes *identically* into
```
 [2k/sinh(πk)] · [−c²|U|² + c²|V|² −2 s c t Re(U conj V)]/D² .
```
The latter two terms are O(κ) times a fixed bounded, integrable-at-infinity envelope as before (V=O(k) at zero). Their regulator integrals vanish. In the first term 2k|U|²/sinh(πk)→2|b_g(0)|²/π, and at k=x√ε/c₀ the ratio c²/D²→λ²/(λ²+x²). The scaled scalar test tends to |h(0)|²L_reg(x) by p=y√ε, bounded by C/(1+x). For k≤1 the remaining ratio is at most Cλ²/(λ²+x²) uniformly, and k≥1 contributes O(κ²) by the exponential row bound. Dominated convergence on the scaled ray now proves the absolute finite difference. This proof retains the logarithmically diverging individual vertical gains where appropriate, not a hypothetical common finite expectation for the vertex test.

For the box quadrature, after removing λ² split √(x²±1)/(x²+λ²) into 1/√(x²±1)+(±1−λ²)/[(x²+λ²)√(x²±1)]. The first two divergent integrals are taken in their **difference**, whose upper limits asinh M−acosh M→0. The other integrals reduce to ∫₀¹dt/[λ²+(1−λ²)t²] and ∫₀¹dt/[(1+λ²)−λ²t²] by the tanh parameters of x=sinh y and x=cosh y, respectively. These give the stated piecewise real expression. For the Abel case the same first substitution gives the rational integral for any positive real square mass b², analytically continued to b²=i in the slit plane; the deformation can alternatively be justified by analytic continuation of both sides on Re b²>0 and dominated approach to i. The measure of the clipped ray and all constants use p≥0; duplicating symmetric negative scalar momenta would give a different common factor.
Stock 4.37.1 leaf ThiemannThresholdResolvedRigging (7cd2c63ffe883cbc82da1251c3bfd80b55efe8e1bb998d0d87ba731e90774852) independently checks the complex-preparation density difference in real components, exact quartic reciprocity and squared Abel/box profile bounds; the full uniform-in-extension operator/integral derivation is analytical.

Independent original first-site box readout (γ=c₀=1, ε=10⁻⁸, h=e^(−p²/2)) in check-tr-rigging-crossover.py: λ=0.5 gives actual full plus/minus differences vs vertical 0.40552 and −0.45943, vs analytic limits 0.40610 and −0.45993. At λ=2 the newborn is outside the box; both sides approach the common −1.20579 from −1.20754 and −1.20404. This diagnostic is not the proof or an extrapolated finite-error bound.
