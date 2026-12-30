[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# An unscaled clock on a demonstrably populated physical |H| sector

The fluctuation-time geometry laws do not grant unscaled local Einstein propagation. There is, however, an exact **unscaled** proper-time statement on the original finite signed physical Hamiltonian, with a different, explicitly global observable. It combines the established material-inversion anti-symmetry of the actual self-adjoint source, a sharp pure-geometric winding label, and the verified nonzero production of positive AL vertex volume. It does not reinterpret signed and absolute energies as identical.

Use the massless, Λ=0 original [Han–Liu source](https://arxiv.org/pdf/2101.07659v1) on a periodic N³ material lattice, ℏ>0, and the [selected inversion/translation-compatible full self-adjoint extension](han-liu-actual-translation-and-shift-symmetric-full-extension.md). Write P for the unitary that inverts all three material coordinates, acting on both gravity and scalar data. It is self-adjoint, P²=1 and PHP=−H with the full domain. In the total-zero translation-character sector the three topological winding signs Z_i are spectral functions of the actual area Casimirs on noncontractible cuts, commute with P,H and are not changed by the following clock read. P is a **global material reflection observable**, not a local volume, not triad orientation at one vertex, and not a gravity-only operation when the scalar is present.

## The chosen exact energy shell is not empty by assumption

Let A be the normalized translation average of the straight z-Wilson ring, with invariant product Gaussian scalar. It lies in the odd-z/even-x,y winding sector, P A=A. Let P₁ be the inclusive one-square edge-area-parity effect from [the finite graph calculation](hll-actual-refinement-volume-birth.md). It is invariant under material inversion: all quadrants and ring positions are included. Set
```
g=||P₁ H A||=2√N m>0,      F=P₁HA/g .
```
F is normalized, P F=−F, carries one physical positive-volume four-valent vertex in every resolved component, and ⟨F,H A⟩=g. Both vectors have maximal edge spin 1/2 and the same scalar preparation. Thus ||HA||,||HF||≤B, explicitly from [the full single-action bound](hll-actual-finite-spin-computable-time-window.md), including all Lorentz and scalar terms.

Take ε=g/4, L=4B²/g and Q=1_[ε,L](|H|). In the low absolute-energy tail the mixed first moment has magnitude at most ε. In the upper tail it is at most B²/L, by the mixed spectral Cauchy bound on ∫E²|d⟨F,E_H A⟩|. Therefore the middle contribution has magnitude ≥g/2, and
```
||Q A|| ≥ g/(2L),      ||Q F|| ≥ g/(2L).
```
That explicit nonzero probability support is warranted by an actual geometric transition, not a guess about the spectrum. Continuous and discrete spectral parts are both allowed. Q commutes with P and the winding labels; A_Q=QA/||QA|| is still P-even. Its signed H law has exact equal positive/negative weights, and the absolute-energy law is supported in [ε,L]. Coherent projection on |H| is important; separately measuring the signed energy and forgetting the answer need not preserve its orientation coherence.

## At sharp absolute energy the clock does not freeze

On the nonzero part of |H| the sign operator S=sgn(H) is unitary and anticommutes with P. Disintegrate by |H|: at almost every actual E>0 in this measure, P pairs the positive and negative signed-energy multiplicity spaces unitarily. In these two components H=Eσ_z and P=σ_x, tensor the remaining multiplicity. In the winding-only-one-odd block the [three exact rotated area copies](hll-actual-sharp-energy-topological-area.md) give at least three such doublets per spectral fiber of |H|, wherever the representative carries that E. These are true signed ±E levels, **not** two distinct evolutions within one fixed eigenvalue of signed H. If there is no spectral atom, assertions about normal preparation use interval packets.

For any normalized P-even vector a in Q, its true signed unscaled time evolution obeys, at **every** real proper time T,
```
Pr_a(P=−1;T)= ∫_[ε,L] sin²(E T/ℏ) dν_a(E),   ν_a the |H| law.
```
This follows directly from P exp(−iTH/ℏ)=exp(+iTH/ℏ)P and the symmetric signed law. If a narrower nonempty spectral interval of half-width δ is used, the replacement by a central E incurs at most |T|δ/ℏ. The frequency 2E/ℏ concerns interference of opposite time orientations of this signed source, not a local graviton mode.

A useful guarantee is independent of how long the packet has already been evolving. Average the flip probability over an ordinary, unscaled clock window [T,T+D]:
```
(1/D) ∫_T^(T+D) Pr_a(P=−1;s) ds ≥ 1/2 − ℏ/(2 ε D).
```
For D≥2ℏ/ε this is at least 1/4 for **every starting time T**, because the integrated oscillating sine at each E is bounded by ℏ/(2ED). On A_Q, simultaneously reading the three commuting cut parities yields odd z and even x,y with certainty; the positive directional area floor is retained at all these times. The positive-volume process certified the population of the absolute-energy band, but no lower bound for a *local* positive volume at arbitrary late T is being substituted for this global reflection readout.

**Formal scope.** The companion Lean target verifies the spectral two-component involutions and the exact winding/energy sign separation and interval constants. Spectral disintegration, the full domain anti-symmetry and the time average are analytic, using the prior checked actual source matrix element.
