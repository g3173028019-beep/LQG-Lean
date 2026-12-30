[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original massive homogeneous inflaton: exact positive volume-initial-data physical space and stable two-slice relational readout

Primary source arXiv:1307.5222v2 Eq.(43)–(46) and Sec. IV.B. This addresses the actual original massive homogeneous constraint (the zeroth-order part of the hybrid model), whose scalar-clock limit-circle and moving-domain difficulties were established in earlier CP13 packets. Rather than assuming an instantaneous positive-frequency scalar clock exists, use the original volume recurrence and construct a precise positive dense solution space and stable inverse readout by **two adjacent actual volume slices**. All scalar field dynamics remain massive Schrödinger quantum dynamics, not scalar momentum eigenvalues or a frozen background. The perturbative full UV-renormalized volume recurrence remains separate: its counterterm and dressing are not inserted here.

## 1. True original volume recurrence and exact transfer polynomials

On the original positive semilattice v=4n, n≥1, use the actual coefficients from inflaton-instantaneous-clock-domain.md:
```
a=12πG_N, a_n=(n+1/2)√(n(n+1)), a_0=0,
g(φ)=16 L² m_scalar² φ²/a,
L=2πγ G_N√Δ,
−∂_φ² Ψ = a J_g Ψ,
(J_g Ψ)_n=(2−g(φ))n² Ψ_n−a_n Ψ_(n+1)−a_(n−1) Ψ_(n−1).
```
Thus with π=−i∂φ and
```
B_n=2n² − (π²/a) − c n² φ², c=16L²m_scalar²/a>0,
a_n Ψ_(n+1)= B_n Ψ_n−a_(n−1) Ψ_(n−1),
```
the true volume transfer has all the noncommuting scalar harmonic operators B_n. The left boundary a_0=0 leaves exactly initial f=Ψ_1. Recursively T_1=I, T_0=0, T_(n+1)=a_n^-1(B_n T_n−a_(n−1)T_(n−1)). On f∈Schwartz these are actual scalar differential-polynomial transfers, map Schwartz to itself, and define exact original constraint solutions with every volume slice normalizable. The physical initial norm ||f||_L²(φ) is positive definite on this class and follows the source volume-initial-data assignment. No unproved equality with a scalar-time Klein–Gordon norm is used.

The highest differential/polynomial oscillator order of T_n (where φ and π each count as order 1) is 2(n−1), with principal symbol
```
(-1)^(n−1) [∏_(j=1)^(n−1)(p²/a+c j² φ²)] / [∏_(j=1)^(n−1) a_j].
```
This follows by the exact recurrence; the previous T_(n−1) is strictly lower order. For massive c>0 this is globally elliptic in the full scalar phase plane away from origin, uniformly definite at each fixed n. Operator products do not commute at lower orders, but all actual ordering terms are retained.

## 2. Full scalar Hilbert Fredholm domains of each source transfer

Let oscillator scale H^s= D((1+π²+φ²)^(s/2)), s≥0 (negative scales by dual), so H^0=L². Schwartz is dense in every scale. Each fixed B_j is a real shift of a negative positive-frequency harmonic oscillator; B_j−i is an isomorphism H^(s+2)→H^s for every integer s (and real s by interpolation if desired). Indeed a fixed scalar dilation transforms its positive quadratic part to the standard oscillator with positive frequency, whose exact eigenvalues grow linearly in occupation. The oscillator scales of either fixed positive frequency are equivalent for all nonnegative integer orders by creation/annihilation polynomial bounds and inverse dilation; by duality the same holds for negative orders. The resolvent has no pole at i.

Set L_n=(B_(n−1)−i)...(B_1−i), a composed isomorphism H^(s+2(n−1))→H^s, preserving the original ordering of factors. By the volume recurrence
```
T_n = κ_n L_n + R_n,  κ_n=∏_(j=1)^(n−1) a_j^-1,
```
where R_n is a finite scalar differential polynomial of oscillator order at most 2(n−2), for n≥2 (R_1=0). This holds by expanding the shifts by i, and the lower T_(n−1) term's strictly smaller order. Such polynomials act boundedly H^s→H^(s−order) in all integer scales by oscillator ladder estimates (and duality).

Therefore T_n:H^(2(n−1))→L² is Fredholm of index zero: compose with L_n^-1 and use that R_n is lower order and the two-order gain embedding in the oscillator scale is compact by the discrete growing standard oscillator spectrum. We also get the exact graph estimate
```
||f||_(H^(2(n−1))) ≤ C_n (||T_n f||_2+||f||_2).
```
For example use L_n^-1 and bound the lower-order term by C||f||_(H^(2(n−2))), then interpolate the oscillator spectral scale to absorb any small multiple of top norm. This gives closedness of the transfer as an operator on L² with the stated domain, and Schwartz graph core.

This domain is maximal for L² distributional solutions: if f∈L² and T_n f∈L² in the distributional sense, initially R_n f∈H^(-2(n−2)). The identity κ_n L_n f=T_n f−R_n f and scale inverse of L_n give f∈H²; repeat gaining two oscillator orders until H^(2(n−1)) is reached. Likewise the finite-dimensional kernel of T_n consists of Schwartz vectors, by repeating the gain beyond that order with zero right side. These are true operator domains of the exact recurrence, not formal power counting in the continuum.

## 3. Two adjacent actual volume slices uniquely recover data with a bounded inverse, including any one-slice resonance

The exact source backwards recurrence at n≥2 has nonzero coefficient a_(n−1): two zero adjacent slices imply every earlier slice zero by induction. Thus ker T_n∩ker T_(n+1)={0} on their common domain (also distributionally). A possible one-volume kernel of T_n alone cannot hide any physical state from two consecutive volume measurements.

Define the actual two-slice map
```
S_n f=(T_n f,T_(n+1) f),   domain H^(2n).
```
It is closed, injective, and has the strong estimate
```
||f||_(H^(2n)) ≤ C_n (||T_n f||_2 + ||T_(n+1) f||_2).
```
Proof: if false take f_j normalized in H^(2n) with both outputs tending to zero. The compact embedding into L² gives an L² convergent subsequence. The top transfer graph estimate of §2 on differences now gives H^(2n) convergence. Its limit has norm one and lies in both kernels, contradiction. Thus the two-slice image is closed in the ordinary L² pair norm; its inverse is bounded not only to L² but to the full H^(2n) graph domain. This statement applies for every original massive parameter and every finite actual volume n, without requiring T_n individually invertible. It is a genuine stability result for reconstruction from a pair of actual volume slices; it does not make forward evolution a bounded map from arbitrary initial L² into ordinary later L² (T_n unbounded).

There is also a precise identification of the all-normalizable-slice solution class: any distributional solution of the true recurrence with each individual Ψ_n∈L² necessarily equals T_n Ψ_1 distributionally by induction. Applying maximal-domain result to each T_n forces Ψ_1∈∩_{n≥1} H^(2(n−1))=Schwartz. Conversely every Schwartz initial f yields that exact solution. Thus the dense positive physical initial-data core here is exactly the class of actual constraint solutions with all ordinary scalar slices normalizable, not an ad hoc test set claiming physical uniqueness on the unrestricted algebraic dual. Its L² initial completion is the source's positive Hilbert choice; most completed vectors are not ordinary L² on every later slice, as the domain distinction states.

## 4. Exact positive normalized relational scalar readouts on later volume pairs

Let the physical Hilbert space be the initial-data completion L², and retain the actual two-slice closed map S_n above. Its actual positive Gram operator G_n=S_n* S_n≥c_n I is self-adjoint, and the polar isometry
```
U_n=S_n (S_n* S_n)^(-1/2)
```
is a unitary from the initial L² onto the closed ordinary two-slice image (the inverse square root is bounded because of §3; S_n times it is the bounded isometry). It is the exact canonical linear normalization of the actual two-consecutive-volume readout, not a manual state-by-state norm rescaling. It does not claim S_n itself is unitary in the ordinary pair norm. For the chosen physical initial norm, the actual recurrence values alternatively form a Hilbert space with the pullback physical norm from S_n^-1, completed from its Schwartz image.

The ordinary scalar coordinate and scalar momentum measurements on the two geometric slices now give normalized **positive physical effects** on the initial space by compression through this isometry. For a Borel scalar interval B, if E_φ(B) denotes the ordinary coordinate PVM on L²(φ), define
```
E_(n,φ)(B)=U_n* (E_φ(B)⊕E_φ(B)) U_n.
```
The same construction for scalar momentum uses its exact Schrödinger PVM. These are normalized countably additive positive operator-valued measures, directly tied to the actual volume-pair transfer and stable inverse even where a single slice has a kernel. They need not be projections since the two-slice image may not reduce the bare coordinate readout. At the minimal initial volume the original scalar PVM itself is available. The transport of any initial self-adjoint observable via U_n is separately a self-adjoint physical observable on the closed readout image; it need not equal the compressed bare coordinate. Both definitions are explicit and preserve the chosen positive initial-data physical norm. Nothing here asserts uniqueness under all possible relational measurement prescriptions.

For domain clarity, the normalized two-slice representative U_n f is the polar normalization of the actual transfer, not the unnormalized actual pair S_n f of the same initial vector; it defines measurement effects and can alternatively be interpreted as actual pair for the filtered initial preparation G_n^-1/2 f. The true unfiltered recurrence and its pullback norm remain separately identified. This distinction matters because high scalar oscillator content makes S_n unbounded, and treating its ordinary later norms as if they were the physical norm would fail.

## 5. Generic exact one-slice transfer and why two-slice formulation avoids resonant choices

The Fredholm index zero result already implies that one-slice transfer is an isomorphism between its graph domain and L² whenever its kernel vanishes. To describe the possible resonant masses without a parameter sweep, use the unitary scalar dilation y=√m_scalar φ for positive mass. Then each B_j becomes 2j² − m_scalar D_j where D_j is a fixed positive-definite harmonic oscillator with j-dependent coefficients and positive lowest eigenvalue. Hence T_n is an analytic polynomial family in mass as bounded maps H^(2(n−1))→L² after this dilation. Its highest mass coefficient is the ordered product of invertible D_j, an isomorphism of the corresponding scales. For sufficiently large mass it is invertible by a Neumann estimate on the lower mass powers. At every positive mass it is Fredholm of index zero as above. The analytic Fredholm theorem (complexifying locally with elliptic principal coefficient, excluding zero mass; or factor the constant invertible leading product and use the lower-order compact analytic family after dividing by the nonzero mass power) gives a discrete set of positive masses where T_n may be noninvertible; no numerical scan is needed. For n=2 the formula is explicit: T_2=a_1^-1(2−(m_scalar D_1 in units)), so any kernel is the corresponding finite harmonic eigenspace. At such a resonance a true physical solution can vanish in scalar wavefunction on that single volume, while adjacent-pair inverse remains rigorous by §3. This reinforces why the pair construction is useful even without assuming a generic mass.

## Scope

This constructs a genuine positive original homogeneous quantum physical volume-initial-data space, identifies exactly its ordinary normalizable-slice solution core, and proves stable relational recovery and normalized positive scalar readouts using two actual adjacent volume slices even at resonant parameters. It avoids the prior scalar-clock instantaneous-domain obstruction. It does not identify this physical model with a full renormalized inhomogeneous constraint's zero-spectrum rigging or prove forward unitary transport in the ordinary scalar slice norm. The latter full nonuniform hybrid theory's UV-domain constructions are separate; their counterterm/dressing alter the original bare recurrence and are not silently inserted here.

Lean boundary: InflatonVolumePairPhysicalTransport.lean checks the exact original recurrence inversion, zero adjacent pair implication, principal-symbol product, shifted factor lower-order identity, and positivity. Full oscillator-scale/Fredholm domain, graph compactness, stable two-slice inverse, physical positive measurement and analytic mass family are analytic proofs.
