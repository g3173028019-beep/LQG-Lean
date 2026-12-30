[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# What is actually in one SU(2) connection sample? Exact factors and the sector carrying spatial momentum

Take the marked T³ Gaussian mixture from regular-volume-triads-and-sharp-sheet-limit.md, finite a,b≥0, in the physical material color frame if the Gauss-projected rotor construction is used. A is C² almost surely. There is an exact measurable-algebra and Hilbert factorization, not an independent-noise postulate:

    H = L²(ρ_background) ⊗ L²(ordinary real arc-white noise)
                       ⊗ L²(independent SU(2) heat frames, one per analytic germ).

The second factor is missing at a=0; the third is missing at b=0. All **three variables can be reconstructed** from ordinary measured holonomies. In particular the middle factor is a Gaussian Fock/chaos space over oriented embedded *curve length*, not a graviton Fock space built from three-dimensional volume. Every smooth volume-smeared triad acts on the first factor only, so measuring every smooth canonical field does not exhaust these connection degrees of freedom.

## Recovering the hidden fields from true transport

The background estimator uses countably many disjoint translates of each of countably many marked small segments and has already been proved in the preceding note. More locally, fix an analytic unoriented continuation germ C at p. Take distinct endpoints t_n→p on one side along that continuation. From the actual holonomies form their matrix Cesàro average. In the physical realization U(p,t_n)=k_(p,C) B_A(p,t_n) k_(t_n,Cn)⁻¹. Conditional on the continuous path B_A and the one endpoint frame at p, the right frames are independent and their spinor mean is m I, m=exp(−3b/4)>0. The average tends almost surely to **m k_(p,C)**, not to zero. Thus each individual virtual frame is measurable by countably many real edge readouts. One can then strip the two recovered endpoint frames from every tested analytic edge and recover the clean B_A(e) itself. Shared smooth continuations give exactly the same recovered endpoint variable from either side, whereas a genuine analytic corner can carry two independent frames.

Given the known A, the ordinary variation-of-constants ODE applied to B_A with drift −A produces B_0, the genuine length-heat transport with zero background, independent of A and of the entire virtual-frame family. Conversely apply +A to B_0 and restore the endpoint frames to recover U. Subtracting the *measured random A* is a measurable change of coordinates here, not a claim that a typical sample A lies in its own Gaussian Cameron–Martin space. No common conull event for arbitrary uncountable menus is required: each finite set of factors/edges is recovered by a countable measurement, and these variables generate the associated L² spaces.

## No Gaussian shortcut: derive the actual arc driver and the inverse ordered development

On a primitive arc with heat time t=a length_q(e), write a clean SU(2) increment as B=(c,v) in unit quaternion conventions, and set Z(B)=2v. This choice corresponds to iσ/2 Lie-algebra units. The exact finite-increment law is **not Gaussian**. The spin-one and spin-two characters give

    E Z=0;   E|Z|²=3(1−e^(−2t));
    E|Z|⁴=5(1−e^(−2t))² (2+e^(−2t)).

For the fourth formula use |2v|⁴=10−5χ_(j=1)(B)+χ_(j=2)(B). The term in Z(B₁B₂)−Z(B₁)−Z(B₂) contains 2v₁×v₂; treating the ordered product as an abelian sum at finite mesh would be wrong.

For a partition π with subarc heat times t_i define W_π=Σ_i Z(B_i). The fine clean increments are independent. If π' refines π, a subcell i' inside i has cross moment

    E[Z(B_i)·Z(B_i')]=3 e^(−3(t_i−t_i')/4)(1−e^(−2t_i')).

To see it, first integrate all other ordered factors in B_i, whose spinor means are positive scalar matrices. Disjoint coarse and fine cells have zero cross moment. Thus as the largest subcell of each partition goes to zero the two squared norms and the cross moment all tend to 6t; W_π is Cauchy in L² (for arbitrary two partitions use their common refinement). Its limit W_e is additive under subdivision and changes sign under reversal. The fourth moment bounds the Lindeberg sum by C Σ_i t_i², and rotational covariance gives covariance 2t I₃. A joint central limit theorem on the finite common refinement gives genuinely Gaussian W for any finite collection of signed marked arcs.

In particular E[Z(B_e)·W_e]=6t e^(−3t/4), so the **exact** chord-vector error when approximating the true Gaussian driver using the one unreﬁned group increment is

    E|Z(B_e)−W_e|² = 3(1−e^(−2t))+6t−12t e^(−3t/4) = 3t²+O(t³).

Conversely on a fine cell let E_i=exp(iσ·W_i/2). Each pair (B_i,E_i) is jointly rotation-invariant and independent of other cells, so E[B_i E_i⁻¹]=f_i I for a real f_i. The preceding error, E|1−Re B_i|²=O(t_i²) from the heat characters, and the Gaussian moments of W_i give E|B_i−E_i|²=O(t_i²), hence 1−f_i=O(t_i²). Integrating the *last* cell first in the ordered product and iterating gives

    E|∏_ordered B_i − ∏_ordered E_i|² = 2[1−∏_i f_i] ≤ C Σ_i t_i²

on fine meshes. Therefore ordered exponentials of the genuine Gaussian subarc increments recover the original clean holonomy B_e in L², not only its low moments. No physical Lévy-area degree of freedom was thrown away: it is encoded in the ordered refinements of the Gaussian path, not in its single total increment.

More intrinsically the one-particle real Hilbert space K is the completion of finite real color test chains supported on signed oriented analytic arcs, with inner product measured by q-length on their **overlapping subarcs**, including orientation sign and color dot product. A transverse point intersection contributes zero. W is isonormal on K after scaling by √(2a). Its finite Gaussian cylinders are total; the usual Hermite/Wiener-chaos decomposition identifies this factor with the symmetric Fock space over K_complex. This statement uses only conventional classical Gaussian probability and is not a quantum dynamics claim.

## Which measured canonical variables see which factor?

Let X=(W,k) be the recovered pair of rough factors. In the factorization the genuine unitary U_h of the integrated-volume flow translates the Gaussian A by λh, λ=e^(−2b), with its square-root density, and leaves X **exactly unchanged**. It follows not just that the Gaussian mode field is present, but that the von Neumann algebra generated by all measured smooth-background A coordinates and these thick triads is

    B(L²ρ) ⊗ I_X;      its commutant is I ⊗ B(L²(X)).

For the first assertion: commuting with all smooth-background multipliers on L²ρ gives a multiplication operator. Commuting also with smooth finite Fourier-mode shifts makes its multiplier independent of each finite set of Gaussian modes. The tail σ-field is trivial, so the commutant on the background factor is just the scalars. The double-commutant theorem proves the assertion. Thus a smooth canonical reconstruction, even of all its quantum operators, cannot distinguish the entire microscopic fluctuation sector. Ordinary finely resolved actual holonomies *do* separate its coordinates, via the preceding inverses. These are observables in the material color frame when the rotor model is used. No claim about the Hamiltonian constraint is implicit.

## Exactly which states admit strongly continuous spatial translations?

Now assume flat q and the translation-invariant torus Gaussian prior. The microscopic representation and its measure are invariant under the three-parameter torus translations, but the unitaries need not act strongly continuously on every vector. The **maximal closed subspace with strongly continuous full translation orbit** is precisely

    L²(ρ_background) ⊗ 1_W ⊗ 1_k.

Each L² vector depends on countably many underlying curve-noise coordinates and germ frames. Pick arbitrary small translations avoiding intersections between those labeled curves and the original countable set: for two compact analytic arcs the bad translation set lies in their difference, a two-dimensional Lipschitz image of zero three-dimensional measure; countable unions remain null. Avoid coincidences of germ points in the same way. Conditional on A the old and shifted *rough* coordinates are independent. Consequently for any sequence of such translations δ→0,

    <F,T_δ F> → ||E[F|A]||²,
    ||T_δ F−F||² → 2 ||F−E[F|A]||².

Here ordinary translations on the smooth Gaussian Fourier-mode factor are strongly continuous by dominated convergence on finite Fourier cylinders and density. This is an if-and-only-if rather than only a counterexample using a special spin network.

For a **single** nonzero constant direction v, the regular sector is larger: it also includes W supported on straight integral lines parallel to v, with no nonconstant germ-frame factor. More precisely it is L²ρ ⊗ Γ_s(K_parallel-v,complex) ⊗ 1_k. Along each parallel line, translations act as strongly continuous shifts on L² of its arclength (periodic for a closed rational line); second quantization preserves strong continuity. Distinct parallel flow-lines do not mix under this subgroup, including when an irrational line is immersed densely and recorded by its finite compact subarcs.

For the converse, an analytic arc not parallel on an interval to v and any other fixed analytic arc can have overlapping *subarcs* after translation tv for at most countably many real t. Locally project onto a plane transverse to v in lifts of torus charts. If the projected tangent is nonzero on an interval, choose a common local projected coordinate as parameter on both analytic branches; an overlap forces their v-heights to differ by one constant throughout an open subinterval, and analytic continuation permits at most one such constant per pair of branches. Countably many local charts, lifts and nonzero-tangent intervals suffice. An arc with identically vanishing projected tangent is precisely a parallel straight piece. Point intersections, unlike genuine subarc overlaps, contribute no covariance to W. For a countable set of nonparallel arcs, take arbitrarily small t avoiding these countably many overlap shifts and all germ-point coincidences. The old and translated residual noise then decorrelate conditionally on the smooth and parallel-line factors, giving the same norm argument. In particular two noncollinear translation directions already leave only the smooth-background subspace jointly strongly continuous. None of these selected background spatial translations is a Dirac observable by virtue of this construction.

Native LQG.Kinematics.ALRealHeatAntiDevelopment, SHA 1ad2f7796f445991a8eb6ecb8196a9edf205cb57764004c09d4443d5bb3c0e28, checks the exact non-Abelian cell error, physical doubled-spin character fourth moment, true product chord and ordered overlap telescope. Gaussian limit, Hilbert factorization, continuum-algebra commutant and regular translation sectors are the analytical arguments above. The usual Gaussian Fock decomposition is a probability-space factorization only.
