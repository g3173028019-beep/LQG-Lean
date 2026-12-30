[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True effective massive LQC reduced homogeneous phase space at the potential-dominated bounce: regular matter-turn section and exact cusp of bounce labels

Use the original effective massive standard LQC homogeneous Hamiltonian on the positive-volume oriented branch,
```
C=−ρc v sin²(λ b)+pφ²/(2v)+v m²φ²/2,
{b,v}=4πGγ, {φ,pφ}=1,  ρc=3/(8πGγ²λ²).
```
Here v=a³ with fixed fiducial cell normalization, λ,γ positive source parameters, lapse one. This is the actual standard effective homogeneous constraint that generated the earlier true massive background and physical scalar/tensor propagation. Construct its regular local reduced space near the genuine pure-potential bounce, rather than identifying homogeneous background variations with a finite-k perturbation chart at a singular clock.

## 1. Smooth physical quotient and transverse slice

The original constrained phase space uses v>0. Near the positive-potential bounce pφ=0, φ=√(2ρc)/m, b=b_B=π/(2λ), the gradient of C never vanishes: ∂_φ C=v m²φ≠0. The original Hamiltonian flow is regular and transverse to pφ=0, because pφdot=−v m²φ≠0. Thus the pφ=0 matter-turn surface is a valid smooth local section of the constraint-flow orbits. On that section the constraint uniquely determines
```
φ=√(2ρc) sin(λb)/m
```
on the positive scalar branch near b_B. With canonical two-form orientation db∧dv/(4πGγ)+dφ∧dpφ (inverse convention chosen consistently for the Hamilton flow), its pullback to pφ=0 is precisely db∧dv/(4πGγ). This is nondegenerate. The constraint-preserved restricted form on C=0 has kernel the actual Hamiltonian flow; its two-dimensional quotient is faithfully carried by this section. In particular there is a bona fide smooth physical local pair (b_turn,v_turn), and no degree of freedom disappears when the homogeneous matter clock and Hubble clock both stall at a pure-potential bounce.

Near this point the usual b=b_B, ρ=ρc bounce section can instead be labeled by (θ_B,v_B), with
```
φ_B=√(2ρc) sinθ_B/m, pφ_B=v_B √(2ρc) cosθ_B.
```
The gravitational term vanishes on this section and the true pullback of the canonical form is
```
(2ρc/m) cos²θ_B dθ_B∧dv_B.
```
For cosθ_B≠0 this is a valid transverse section, and correctly carries the same local reduced form as the matter-turn section under the actual flow. At θ_B=π/2 the coefficient vanishes: the bounce slice is tangent to the flow there since bdot=−4πGγφdot². This is a degeneracy of the usual bounce *labels*, not of the dynamics or the physical reduced manifold.

## 2. Actual local map between these sections through a degenerate bounce

Use the actual smooth polar background equations just derived in the preceding massive-tensor IR resonance result (now allow general bounce angle near π/2). Set H0=1/(γλ), t_B=2/(3H0), M=m t_B, τ=t/t_B and v/v_B=A. The signed density coordinate is x=cot(λb), so b=b_B−arctan(x)/λ. Exact source equations are
```
x'=2cos²θ, θ'=M+[x/(1+x²)]sin2θ,
(log(v/v_B))'=2x/(1+x²).
```
Initial data x(0)=0, θ(0)=π/2+ε, v(0)=v_B select the exact nearby bounce solutions. For fixed positive M and sufficiently small real ε, solve for τ_S(ε) where θ hits π/2 (pφ=0 on the local positive matter turn). The equation has a unique nearby smooth solution, by θ'(0)=M at the central trajectory and the implicit-function theorem for this genuinely transverse section. On |τ|≤C|ε|, Taylor estimates or the integral equations give x=O(ε³), θ=π/2+ε+Mτ+O(ε⁵): x'=2sin²(θ−π/2)=O(ε²), and the phase correction is O(ε³·ε)=O(ε⁴) before integration. Consequently τ_S=−ε/M+O(ε⁵). More precisely uniformly along this small interval
```
x(τ) = (2/(3M))[(ε+Mτ)³−ε³]+O(ε⁵).
```
This follows by integrating 2(ε+Mτ)², with sin² polynomial error O(ε⁴) and the already controlled phase error. At the actual turn slice one obtains
```
x_S = −2 ε³/(3M)+O(ε⁵),
b_S−b_B = 2 ε³/(3M λ)+O(ε⁵).
```
For volume integrate its actual logarithmic derivative 2x/(1+x²)=2x+O(ε⁹), retaining the displayed cubic x profile and O(ε⁵) error. At τ_S the leading integral is
```
∫_0^(-ε/M) (4/(3M))[(ε+Mτ)³−ε³] dτ = ε⁴/M² .
```
The integrated error is O(ε⁶), also accounting for the actual turn time instead of its leading value. Thus
```
log(v_S/v_B)=ε⁴/M²+O(ε⁶),
v_S=v_B(1+ε⁴/M²+O(ε⁶)).
```
All estimates are local at fixed M>0 and follow from the actual source ODE; no independent matching prescription at the bounce has been inserted. The differential expansions are also valid because the smooth analytic source flow and smooth transverse crossing make section map analytic in the initial ε,v_B. The analytic functions have the indicated Taylor orders.

## 3. Symplectic compatibility and true regular observables

The section map is cubic in angle and quartic in volume. Pull back the genuinely smooth turn symplectic form to the bounce angle wherever ε≠0:
```
db_S∧dv_S/(4πGγ)
  = [(2/(4πGγ Mλ)) ε²+O(ε⁴)] dε∧dv_B
  = [(2ρc/m) ε²+O(ε⁴)] dε∧dv_B .
```
The last equality is exactly M=2mγλ/3 and the source critical density. Indeed the full pullbacks agree identically away from the tangent point by constrained Hamiltonian-flow preservation, with these leading coefficients an independent check. At the pure-potential point the map is still continuous and locally bijective as an orbit labeling map, but its angle differential vanishes. To see local injectivity through the central point, for ε≠0 the true symplectic identity gives db_S/dε nonzero and of positive sign (v_S/v_B>0), while b_S=b_B+cε³+O(ε⁵) is strictly increasing across zero. This map is onto a neighborhood in b_turn by continuity and strict monotonicity, and v_S/v_B positive smooth. Thus the physical reduced space itself is smooth even though the conventional parameter change loses differentiability in the inverse.

In particular the inverse bounce velocity is Hölder of exponent 1/3 in the genuinely regular b_turn coordinate, not differentiable at b_turn=b_B:
```
φdot_B=√(2ρc) cosθ_B=−√(2ρc) ε+O(ε³),
ε ∼ [3Mλ(b_turn−b_B)/2]^(1/3)
```
with real signed cube root. The bounce scalar φ_B differs from its central value at leading order ε², hence has a genuine |b_turn−b_B|^(2/3) cusp; the bounce volume v_B differs from v_turn at order |b_turn−b_B|^(4/3), and is C¹ but not C² in this chart. These are physical relational event readouts, not singularities of a finite proper-time trajectory or the underlying symplectic quotient. In contrast φ_turn=√(2ρc)sin(λb_turn)/m and v_turn both remain analytic coordinates/readouts on their regular section.

At any fixed finite-time transverse clock slice, exact background variations and their physical symplectic form are transported by the smooth Hamiltonian flow. The matter-turn b,v section supplies a regular starting pair for such variations through the potential-dominated bounce. This also distinguishes their smooth initial coordinate dependence from the cusp of an event defined by the degenerate Hubble-zero condition. Standard finite-k scalar constructions have their own physical two-form; this homogeneous calculation provides an exact separate-universe starting phase space, not a proof that a chosen hybrid or deformed finite-k variable converges to it without an additional derivation.

## Scope

This proves existence of a smooth actual homogeneous reduced symplectic chart at the simultaneous matter/Hubble turn, exact degeneracy order and local transition coefficients of the usual bounce labels, plus true regular relational readouts. It uses only the original effective Hamiltonian and no modified dynamics. It does not claim a theorem about quantizing the full reduced k=0/finite-k coupling, and does not infer that a coordinate cusp invalidates the original theory. Lean verifies finite constraint-circle and canonical pullback algebra, actual section leading-coefficient primitives and source symplectic matching. Full orbit quotient and analytic transition estimates are provided above.
