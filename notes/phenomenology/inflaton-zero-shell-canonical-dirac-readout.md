[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True undensitized massive inflaton zero-shell: exact energy-compensated canonical scalar Dirac observables on the actual wave channels

The original unmodified undensitized massive homogeneous constraint C has the genuine wave isometries W_± constructed in inflaton-undensitized-physical-wave-channel.md, intertwining the source with the actual large-volume oscillator comparison J=(c/4)∂_x²+H_y, H_y=p_y²+m²y², y=√V_n φ. Fixed original wave probes have ordinary positive raw zero spectral rigging. The initial-volume dictionary exists almost everywhere, but pointwise local evaluation at the distinguished E=0 remains unresolved. Here construct instead a complete canonical scalar readout **directly on the already established genuine zero-shell channels**, exactly preserving the true constraint at the operator level. This does not assume the unresolved pointwise initial-volume identification. It accounts for longitudinal momentum exchange required when the physical scalar oscillator is changed.

## 1. Actual channel fibre and exact compensation

Fix one of the actual reference sign branches with longitudinal p having fixed sign σ, and compact interval I about zero entirely below the lowest oscillator E_0=m>0. Let E_k=m(2k+1) be the true reference scalar oscillator energies, and scalar oscillator basis e_k(y). The actual channel energy is
```
E=E_k−c p²/4,  p_k(E)=σ 2√((E_k−E)/c),
j_k(E)=|dE/dp|_(p_k(E))=√[c(E_k−E)].
```
The true energy representation F from this actual free branch into L²(I,dE;ell²(k≥0)) is unitary:
```
(F u)_k(E)=û_k(p_k(E))/√j_k(E).
```
The square-root weights are the exact physical Jacobian of the spectral resolution, not a chosen normalization of the initial scalar wavefunction. Combine F with the actual isometric W wave channel and write U=W F^-1. Its range H_I^σ is a closed reducing subspace of the original self-adjoint C, with U* C U equal to E multiplication. Thus U is an exact source identification, not a moving family of prepared approximate states.

Let B be any bounded operator on the rescaled scalar oscillator Hilbert L²(R_y) identified by its oscillator basis with ell². Define the actual original constraint observable on this reducing channel by
```
D_I^σ(B) = U [∫_I^⊕ B dE] U*.
```
It strongly commutes with the source C (and all its spectral projections). On H_I^σ the map is an exact faithful unital *-representation of the bounded scalar operator algebra. As an operator on the original Hilbert space it vanishes on the reducing complement; if a channel-complement value is needed a unitary can instead be extended there by identity, or a PVM by a fixed normalized scalar measurement there. None of these distinctions alters the selected actual physical channel.

The physical effect is nontrivial even for an elementary scalar transition: on reference momentum wavefunctions the operator is the genuine energy-compensated transition
```
[D(B)u]_k(p_k(E))
 = √j_k(E) ∑_l B_kl û_l(p_l(E))/√j_l(E).
```
For a transfer l→k this changes p to the corresponding p_k(E); it does **not** leave the longitudinal momentum unchanged. Its exact conservation law is c[p_k(E)²−p_l(E)²]=4(E_k−E_l). The same energy change-of-variables proves the map bounded with norm ||B|| and unitary whenever B is unitary; the formula is interpreted in the fibre ell² sense for infinite matrices, not an uncontrolled series. In particular using the uncorrected scalar insertion B at fixed p would generally fail to preserve the constraint because it changes oscillator energy. This compensated scalar readout is constructed from the actual wave identification, and strongly commutes with C exactly.

## 2. Raw physical zero pairing and canonical scalar PVMs

Take the actual fixed original probe Ψ_f=U f, where f∈C_c^∞(int I;ell²) (smooth Hilbert-valued energy amplitude). The proven raw normalized lapse-window physical pairing is
```
lim_(ε→0) (1/(2ε))〈Ψ_f, 1_[-ε,ε](C) Ψ_g〉 = 〈f(0),g(0)〉_ell².
```
Using any of the standard approximate identity windows gives the same value; sign/original overall lapse normalization can be restored as in the earlier wave construction. Its positive null quotient completes onto ell² because any prescribed fibre vector can be produced by a scalar smooth energy cutoff identically one at zero. For the actual D(B), since B is bounded and E-independent, the same smooth probe domain is invariant and its action on zero-shell physical states is exactly B:
```
[D_I^σ(B) Ψ_f]_phys = B f(0).
```
Equivalently the filter-inserted physical pairing is 〈f(0),B g(0)〉. This supplies an exact Dirac observable interface between the actual physical zero pairing and scalar state measurement; it requires no choice of version of the local L² energy kernel at zero. It is unaffected by the unresolved equality between initial-volume and lapse spectral norms.

In particular take B to be an ordinary coordinate or momentum spectral projection or Weyl displacement of the actual rescaled oscillator y,p_y. The transported zero-shell algebra has true self-adjoint scalar y,p_y operators on their usual oscillator domains and their ordinary Schrödinger PVMs. The associated bounded Weyl operators commute strongly with the source C on the wave channel, and their zero-shell actions obey the exact canonical Weyl relations. They are source Dirac observables by construction. Their measurement interpretation is an **energy-compensated asymptotic scalar readout** in the selected true wave channel; they are not identified with an uncorrected bare scalar coordinate at one finite lattice volume. Such finite-slice identification requires the open local kernel regularity.

## 3. Actual relational large-volume speed and scalar state algebra

The earlier true near-shell fixed-wave propagation measurement showed that in oscillator level k the physical asymptotic volume variable x=√n has normalized speed magnitude |x/τ|→√(c E_k) as lapse-time then zero shell limit are taken. Here this observable is integrated with the same exact zero-shell canonical algebra: its positive operator on the actual channel is
```
S_zero = √(c H_y),
S_zero²=c(p_y²+m² y²).
```
Indeed the exact level branch momentum has speed −c p_k(0)/2; taking the magnitude yields the stated value. Bounded functions of S_zero can be inserted in the exact preceding physical pairing. The scalar y and p_y readouts need not commute with the magnitude-squared velocity; in the genuine canonical representation on the oscillator Schwartz domain
```
[S_zero²,y]=−2ic p_y,   [S_zero²,p_y]=2ic m² y.
```
This establishes an exact constraint-compatible joint dynamical relation, not independent arbitrary scalar and volume speed labels. The sign of the actual wave orientation is fixed separately; no claim that W_+ and W_- have disjoint or complete ranges follows, and the two channels must not simply be doubled into a purported full physical Hilbert space.

## Scope

The genuine fixed-probe ordinary raw zero pairing in the actual source wave channels now carries a full exact canonical scalar Dirac algebra and its original large-volume speed relation, with exact level-dependent longitudinal compensation. The construction explicitly avoids the unproved pointwise zero-energy local slice dictionary, full channel completeness, and equivalence to the independently constructed densitized initial-data clock. It also does not resolve the full inhomogeneous renormalized constraint's raw zero-shell problem. Lean verifies finite compensation, speed, Jacobian and algebraic fibre conservation; the actual wave isometries, spectral transport and physical quotient are the analytical constructions above.
