[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual massive Ω-LQC scalar curvature readout: unique Laurent/jet matching at all physical turns and bounces

The previous global physical constraint construction (deformed-massive-scalar-global-constraints.md, from the original Cailleteau et al. arXiv:1111.3535 evolution and constraints) gives the genuine smooth two-dimensional scalar phase space through all regular finite-mode turns. Here determine precisely what the conventional comoving curvature variable records there and which two coefficients must be carried across a singular curvature ODE. This is not a new boundary prescription: the matching is forced by the original finite-mode regular equations. It includes the actual potential-dominated massive bounce, where a cubic independent datum would be missed.

## 1. Exact original curvature flux

Write conformal time, G4=4πG, κ=k²/G4>0, H=a'/a, u=φ', Ψ the longitudinal potential, δ the matter perturbation and w=δ'. For every genuine massive quadratic-potential trajectory and nonzero spatial Fourier mode the original smooth constraint system is
```
H'=H²−G4 Ωu²,  u'=−2Hu−a²V_,φ,
Ψ'=−HΨ+G4 Ωuδ,  δ'=w,
w'=−2Hw−(Ωk²+a²V_,φφ−4G4Ωu²)δ+2u'Ψ,
u w+(Hu−u')δ−(u²−κ)Ψ=0.
```
At u≠0 the actual curvature is R=Ψ+Hδ/u and its exact first derivative simplifies extraordinarily:
```
R'=−κ H Ψ/u².
```
Indeed the Ψ coefficient after substituting the algebraic constraint for w is −H+H(u²−κ)/u²=−Hκ/u² and the δ coefficient is G4Ωu+H'/u−H²/u=0 by the genuine background. Away from H=0 and u=0 this gives the inverse Ψ=−u²R'/(κH), δ=(u/H)(R−Ψ). Differentiate the flux again and use Ψ'=−HΨ+G4Ωuδ to obtain precisely
```
R''+2(z'/z)R'+Ω k² R=0, z=a u/H.
```
The physical canonical two-form there is z² dR∧dR', because v=zR, and extends as the earlier smooth rank-two form. All variations here are between perturbation data at fixed actual background trajectory.

The massive background coefficients are real analytic on every finite regular conformal interval. This follows from the analytic homogeneous effective ODE for a,H,u,φ with positive a and analytic quadratic potential; no square-root H branch division is needed. The constrained perturbation ODE is linear analytic. Its physical solution germs are thus analytic three-variable germs in Ψ,δ,w. The curvature R is their meromorphic observable, with the precise matching below. In particular no logarithmic curvature branch can enter at any of the indicated regular background points despite resonant integer-difference indicial exponents.

## 2. Ordinary matter turnaround u=0, H≠0 ( including a cubic Ω=0 turn )

Set s=η−η_* and U=u'(0)≠0. At a genuine turnaround, V_,φ≠0 as V>0 and m>0. The homogeneous equation differentiated gives u''(0)=0: −2H U−2H a²V_,φ=0. Also H'(0)=H₀² and Ψ₀=U δ₀/κ by the exact original constraint. Hence
```
u=U s+O(s³), H=H₀+H₀² s+O(s²),
R=p/s+r+O(s),
p=H₀ δ₀/U,
r=U δ₀/κ+H₀ w₀/U+H₀² δ₀/U.
```
The two coefficients (p,r) determine both independent physical initial data uniquely. Explicitly δ₀=U p/H₀ and w₀=(U/H₀)[r−Uδ₀/κ−H₀p]. This remains exact if Ω=0 simultaneously; no Ω division appears. The curvature's pole is generic and therefore cannot simply be excluded as a nonphysical longitudinal divergence. Both true longitudinal Ψ,δ and the usual regular-at-this-point Mukhanov v=a(δ+uΨ/H) stay finite. The curvature itself is a singular comoving-clock observable, not two independent smooth values at the turn.

The symplectic form in these two curvature coefficients is a₀²U²/H₀² dp∧dr, since the original (δ,w) form at u=0 is a₀² dδ∧dw. Equivalently z∼a₀U s/H₀ and direct limiting of z²dR∧dR' gives the same finite nondegenerate result. The curvature ODE has indicial roots −1,0, but its entire physical two-dimensional solution space is exactly this Laurent family with matching (p,r) unchanged across the point. A prescription setting p=0 discards one physical datum, and matching a putative finite R at this point is not the original transfer.

## 3. Kinetic or mixed bounce H=0, u≠0

At a genuine effective high-density bounce Ω=−1, H'(0)=G4 u₀², so H has simple zero. The curvature is analytic as u is nonzero. Exact flux gives
```
R₀=Ψ₀, R'(0)=0, R''(0)=−k²R₀,
R'''(0)=2 k² (u'_0/u₀) R₀+2G4² κ u₀ δ₀.
```
For the last expression differentiate H/u²: (H/u²)'(0)=G4 and (H/u²)''(0)=−2G4 u'_0/u₀. Here Ω'(0)=0 follows from ρ'=−3H u²/a², while H''(0)=2G4u₀u'_0. Also Ψ'(0)=−G4u₀δ₀. Inserting in the exact flux gives the stated third derivative. Thus (R₀,R'''(0)) uniquely reconstructs the two physical data Ψ₀,δ₀; w₀ then follows from the exact constraint. The apparent equality R'(0)=0 holds for every physical solution and is not a loss of a degree of freedom.

Here z∼a₀/(G4u₀s), so the curvature indicial roots are 0,3 and the even quadratic coefficient is fixed by R₀. The canonical form is exactly a₀²/(2G4²u₀²) dR₀∧dR'''(0), consistent with the finite limit of z²dR∧dR'. Gluing the true analytic curvature germ across the bounce requires these two coefficients, not matching only R and R' there.

## 4. Genuine potential-dominated bounce H=u=0

Choose φ₀=±√(2ρc)/m, u₀=0, H₀=0, a₀>0. This is genuine massive high-density effective initial data. The smooth original ODE has a time-reflection-symmetric local background: φ,a,Ω even; u,H odd, by uniqueness under time reflection. With U=−a₀²V_,φ(φ₀)≠0, the exact original background gives
```
u=U s+O(s³),  H=G4 U² s³/3+O(s⁵),
H/u²=G4 s/3+O(s³), H/u=G4 U s²/3+O(s⁴).
```
The smooth longitudinal constraint on the same slice is κ Ψ₀=U δ₀ and w₀ independent. Even/odd physical perturbation solutions are separated by time reflection: the δ₀ solution has Ψ,δ even and w odd, while the w₀ solution has Ψ,δ odd and w even. In particular for the pure w₀ datum (δ₀=Ψ₀=0), δ=w₀s+O(s³) and Ψ'=−HΨ+G4Ωuδ gives
```
Ψ=−G4 U w₀ s³/3+O(s⁵).
```
Its cubic contribution to R=Ψ+Hδ/u cancels identically. Applying the exact curvature flux to this true odd solution yields
```
R'=G4² κ U w₀ s⁴/9+O(s⁶),
R=G4² κ U w₀ s⁵/45+O(s⁷).
```
The even solution simultaneously has R₀=U δ₀/κ and R''(0)=−k²R₀/3. Its higher even derivatives follow uniquely from the smooth physical equations; it contributes nothing to an odd derivative. Thus for the complete two-dimensional physical solution space at this actual potential-dominated bounce:
```
R₀=Uδ₀/κ,  R'(0)=R'''(0)=0,
R''(0)=−k²R₀/3,
R^(5)(0)=(24/9)G4² κ U w₀.
```
Here R is analytic (although its defining H/u expression started with 0/0), and two independent physical data are precisely (R₀,R^(5)(0)). In particular one cannot use the usual mixed-bounce cubic scalar matching: doing so would miss the independent odd physical mode. The original z∼3 a₀/(G4 U s²) has a double pole, and the actual curvature indicial roots are 0,5. The canonical form, using the smooth (δ,w) chart, is a₀² dδ₀∧dw₀ = 3a₀²/(8G4² U²) dR₀∧dR^(5)(0). Again this equals the limiting z²dR∧dR' on either side, since z²~9a₀²/(G4²U² s⁴).

The coefficient five arises from the actual degenerate massive background, not a choice of curvature ODE continuation. Both independent germs are analytic and their independent coefficients determine the original longitudinal variables by the nonsingular initial-data map. At an ordinary scalar turn two meromorphic coefficients suffice; at a generic high-density bounce the independent coefficients are orders zero and three; at the potential-dominated bounce orders zero and five. Pure signature roots at which H,u are nonzero cause no such singularity in the curvature variable, and ordinary matter turns include those coinciding exactly with a cubic signature crossing.

## Scope

This gives a direct physical-coordinate propagation and mathematically precise curvature-observable matching for every nonzero finite massive scalar mode through actual background singular charts, with nondegenerate canonical form. It does not turn the continuum Cauchy map across the Ω<0 band into a bounded/Fock-unitary map (the established ultraviolet obstruction persists), nor assert comoving curvature must be finite at a matter-clock turnaround. The source analytic constrained phase-space construction forces the matching without introducing arbitrary extra data. Lean checks exact constraint/curvature algebra, inverse reconstruction at ordinary turns, independent fifth-jet coefficient and indicial polynomials; analytic germ, time reflection and canonical-form limiting arguments are in this note.
