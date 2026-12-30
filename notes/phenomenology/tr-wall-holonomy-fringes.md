[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A common holonomy-angle detector can actually read the extension phase at the wall

The normalization, gapped high-frequency packet and u=v/√K chart are
those of tr-two-bounce-wall-law.md. Its state-fidelity test allowed a
general bounded measurement tailored to two quantum states. Here the
detector is a specific **common** measurement built out of the original
tape, independent of β and (at the symmetric wall) of the packet's
detailed profile. It is not an assertion that ordinary volume or
cosmological observations can resolve this scale.

Use the ordinary unweighted cosine-angle readout of a bare-volume tape
f_n: its normalized angle representative on I is
(2/√π) Σ f_n cos(2nb), zero cosine mode omitted. Equivalently this is
(2/√π)|D_b|^(1/2)B for the calibrated weighted angular B. Multiplication
by a bounded Borel angle function, compressed externally to the
kinematical zero-mean space then P_+, is a legitimate bounded physical
observable (events give a POVM). This is a measurement of the compact
holonomy angle, **not** a sharp self-adjoint unrestricted b operator.
For exterior b>b_* define
```
 z(b)=acosh(−cot b/γ),    X=√K z(b),
 t=(K E z(b)) mod π  in [0,π).
```
Ignore, or assign a separate outcome to, the interior; its angle
probability tends to zero in this limit. This two-scale angle detector
has an explicit weak limiting **joint** law:
```
 dPβ(X,t) = dX/(2π) · dt/π ·
       |exp(i(t+β)) Φ(v+X) + exp(−i(t+β)) Φ(v−X)|² ,   X>0 .
```
It integrates to one. Integrating out the fast phase loses the
interference term, recovering the previous β-independent marginal.
A uniform resolution in b independent of K therefore misses this
effect. On a fixed scale of X>0 the fast fringe width in b is of
order K^(−3/2).

At v=0 take any unit **real even** incoming profile F. Then Φ is
real even; the two factors in the joint law separate. The fast-angle
density on [0,π) is
```
 pβ(t)=[1+cos(2t+2β)]/π.
```
Two ordinary bounded quadrature detectors have expectations
E cos(2t)→cos(2β)/2 and E sin(2t)→−sin(2β)/2. In particular the
extension phase mod π can be read without its value being built into
the detector. For two alternatives β,β', the total variation of the
angle laws tends to (2/π)|sin(β'−β)|. The sharp equal-prior single-shot
success achievable with this angle measurement therefore tends to
**1/2+|sin(β'−β)|/π**. For horizontal versus vertical this is about
81.83%; the simple bins cos(2t)>0 and cos(2t)<0 attain it. The
unrestricted quantum optimum instead tends to one in this pair by the
previous fidelity result. These are predictions for a resolving
kinematic POVM on the shared physical models, not for a telescope or a
measurement at a finite cosmological proper time. The source paper's
selected numerical trajectories remain untouched.

## Derivation in the correct measurement norm

The normalized Fourier representative is |D_b|^(1/2)B, not just B.
For a cutoff in δ<X<L, the two carriers A_σ of
tr-two-bounce-wall-law.md satisfy in ordinary L²(db)
```
 |D_b|^(1/2) A_σ − √(KE/b'(z)) A_σ → 0.
```
Indeed partition X into fixed smooth cells of size η, centered m_j=
KE/b'(z_j) comparable to K^(3/2). For a cell, the previously established
full derivative residual is O(η K^(3/2)||A_j||₂ +
C_η K K^(-3/4)). The scalar inequality
|√λ−√m_j|≤|λ−m_j|/√m_j and the spectral theorem give an error
O(η K^(3/4)||A_j||₂+C_η K^(-1/2)). Replacing √m_j by the smooth
varying multiplier costs the same cell-width term. Summation with
bounded overlap and Cauchy–Schwarz costs O(√η) on the compact
interval. Take K→∞ then η→0. Exhausting (0,∞) is legitimate in
the physical norm already proven to tend to 1; no use of pointwise
square-root differentiation across the cusp is made.

On compact X the resulting true angle measure is arbitrarily close in
total variation to the oscillatory density
```
 (2π)^−1 |exp(i(E√K X+β)) Φ(v+X)
              +exp(−i(E√K X+β)) Φ(v−X)|² dX
```
after the angular change of variables. This follows from norm
approximation, Cauchy–Schwarz on squared moduli, the exact
(KE/b')db=E√K dX normalization, and Schwartz convergence of the two
finite-K profile weights. Compact interval cutoffs can be chosen to
discard arbitrarily little probability for every β involved. For a
continuous periodic test of t and compact X, trigonometric polynomial
approximation and the ordinary Riemann–Lebesgue lemma average this
density at t=E√K X mod π. The nonvanishing first Fourier harmonic is
precisely the retained cross term. The same averaging applied to the
absolute difference of the two oscillatory densities gives the full
angle total-variation limit (stronger than inferring it from weak
convergence). For the real even wall profile the remaining integral is
elementary: ∫₀^π |sin(2t+ψ)|dt=2 and the common X density integrates
to one. The likelihood-optimal angular decision rule chooses the
larger sinusoidal density at each t.

Scope: the actual spectral/frame/homogenization argument is analytic,
not a full Lean receipt. The source leaf binds the exact two-carrier
measurement intensity, normalized first-harmonic quadratures, and
optimal event/overlap decomposition; no continuum or beta-dependent
detector is postulated as its conclusion.
