[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A surface measurement of the Koslowski–Sahlmann electric background

A KS background is a smooth densitized triad (momentum), not a smooth connection. Pure holonomy statistics have the same AL representation in each sector. Electric measurements can nevertheless distinguish any two different continuous classical triads in a chosen chart and internal frame, even when the two fields are arbitrarily close.

## A central readout on the polynomial core

Fix an oriented physical surface S and constant internal colour τᵢ=eᵢ/2 (unit imaginary quaternion eᵢ). In dimensionless units a geometric link adapted at the surface undergoes
    g(t) = exp(t σₛ eᵢ/4) g exp(−t σₜ eᵢ/4).
The two signs refer to the outward-oriented starting and terminating germs respectively, each in {−1,0,1}; an endpoint outside the active disk or a contained germ contributes zero. A through-crossing contributes two half insertions after subdivision. Write Tᵢ for the raw derivative with the 1/4 removed and Fᵢ=(−i/4)Tᵢ+eᵢ(b)1, with eᵢ(b)=∫_S bᵃᵢ dSₐ. The finite convention is U_b(t)=exp(i t eᵢ(b)) U₀(t).

Actual left and right multiplication on one quaternion imply [Tᵧ,[Tₓ,Tᵧ]]=4Tₓ and cyclic permutations: the commutator signs of the two sides are opposite, and σ³=σ. On a monomial of arbitrary degree, including repeated occurrences of one link, the generator is a sum over tensor slots. All terms on distinct slots commute, so the same identity holds. Pullback reverses matrix composition order on coordinates, but twice-reversing the sign has no effect here. It follows directly, without imposing a commutator axiom, that
    C(S,i) = Fᵢ + 4 [Fᵢ₊₁,[Fᵢ,Fᵢ₊₁]] = eᵢ(b) 1 .
The AL sector gives zero; the KS sector reads the c-number background independently of graph state. In the enlarged representation β_D|s,b⟩=|s,b+D⟩, hence [C(S,i),β_D]=eᵢ(D) β_D. The AL triple relation on ordinary holonomy derivations must not be imposed on the enlarged holonomy + background-exponential algebra.

## Separating two sectors by bounded surface pulses

At t=8π every quaternion endpoint factor is the identity, including a single nonzero endpoint. Therefore U₀(8π)=I on every adapted cylinder and on the AL completion by density and boundedness. In background b the action is exp(8π i eᵢ(b)) I. A single square sees its flux modulo 1/4 in these conventions, not an unwrapped number.

For unequal continuous b,c select a chart and one component (bᵃᵢ−cᵃᵢ)(p)≠0. Take a coordinate square Sₕ, normal a, side h>0, positive cyclic orientation (a+1,a+2), starting at p. Its flux difference is h² times the ordinary unit-square integral of that component at p+h u eₐ₊₁+h v eₐ₊₂. The integrand converges uniformly to the component’s nonzero value at p as h→0, while the unnormalized flux difference tends to zero. Thus on arbitrarily small true squares, 0<|δ|<1/4, so exp(8πiδ)≠1. A bounded complex-linear intertwiner of these surface flows would intertwine two different scalar multiples of the identity and therefore vanishes identically. This proof does not need a common domain for unbounded operators.

This is a fixed-frame representation statement for the ordinary configuration/flux family, not an observable on the Gauss- or Dirac-invariant Hilbert space. Adding β_D connects the sectors rather than superselecting them in the full enlarged representation. No physical Einstein equations, or continuity of AL holonomy, are claimed.

## Verification boundary

Five fresh targeted stock Lean receipts: **KSActualQuaternionPorts** (signed true quaternion multiplication); **KSSurfaceFluxTensorIdentity** (arbitrary-degree tensor with genuine cross-slot cancellation); **KSScalarTripleFluxDefect** (exact scalar and β bracket); **KSPhysicalGermFlux** (actual clipped physical disk germs on the finite adapted bank); **KSFiniteSurfaceRotor** (true finite rotations and exact four-channel formula). The native leaves do not certify the Lebesgue limits or Hilbert completions. The analytic proof and the bounded Weyl diagnostic above are separate.

Primary context: Campiglia–Varadarajan, [The Koslowski–Sahlmann representation: Quantum Configuration Space](https://arxiv.org/abs/1406.0579), §II.D and §VI.2 (70–72); [their gauge/diffeomorphism implementation](https://arxiv.org/abs/1311.6117). No novelty claim.

Three ordinary pinned Mathlib sources are now present (not compiled): KSRealSurfacePulse (true SU(2) finite matrix pulse, derivative and period), KSRealSpatialFluxTomography (Lebesgue unit-square mean and small separating flux), and KSRealBoundedSectorTest (Haar L² action, phase and zero bounded intertwiner). See also [the independent area-regulator test and repair] (archive reference: ks-area-crossing-repair.md).
