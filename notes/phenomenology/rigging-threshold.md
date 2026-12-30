[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The scalar-frequency rigging map at the crossing

Physical model: Assanioussi–Dapor–Liegener–Pawłowski, arXiv:1906.05315v1,
§IV.1, (49)–(55) in PDF numbering (the HTML may renumber). Fix an extension
and its *positive gravitational spectral sector*. Its spectral dk realization
is input here; this does not establish the spatial eigenbasis completeness
or identify all domains of the original volume-space operator.

## Regular fibres
Set x=ω(k)=√(12πG)k>0 and denote the scalar Fourier frequency by p.
The raw quadratic constraint has eigenvalue p²−x²; the deparametrized
positive-orientation constraint has eigenvalue x−p. With the common group
volume 2π taken out, a width-2ε spectral window has height 1/(2ε).
For ε<x² the quadratic window is the disjoint union of the intervals
±[√(x²−ε),√(x²+ε)]. Differentiating the moving endpoints, for any bounded
continuous complex test F the window integral tends to
(F(k,x)+F(k,−x))/(2x). For k∈[a,b], a>0, its norm is uniformly at most
2 sup|F|/(√(12πG)a), since the length of each interval is
2ε/[√(x²+ε)+√(x²−ε)]≤2ε/x. This proves the k-integrated version by
dominated convergence. Any genuinely negative Θ spectral value has an empty
window for sufficiently small ε. The linearized constraint has one interval
[x−ε,x+ε], whose normalized integral tends to F(k,x), with no Jacobian.
To identify the quadratic **positive branch** with bare dk on shell, divide
its restricted kinematic amplitude by √(2x). Its inverse identification
multiplies by √(2x); it commutes with scalar-clock multiplication e^{ixφ}.
This window sees p as a Fourier frequency, not a sign convention for ħp.

## A normalized, finite-area input touching the genuine threshold
Take the kinematic wave constant on ω≥0, p≥0, 0<p+ω≤B, and zero elsewhere,
B>0. In dω dp its amplitude is √2/B. For dk dp multiply by
(12πG)^(1/4); all normalized numbers below are invariant under this change.
This is a preparation in the **kinematic** square-integrable space, not
a claim that an arbitrary L² representative has a well-defined raw rigging
map or that any finite-volume ket has this profile.

Let v=p+ω, y=p−ω. The Jacobian is dp dω=dy dv/2 and at 0<v≤B we have
−v≤y≤v. The two constraint eigenvalues are v y and −y. The area inside
a quadratic spectral window is ∫₀ᴮ min(v, ε/v)dv
= ε/2 + ε log(B/√ε) for 0<ε≤B². The area in the linearized window is
∫₀ᴮ min(v, ε)dv = εB−ε²/2 for 0<ε≤B.
Dividing by the triangular area B²/2 and by the width 2ε gives
Rquad=[1+log(B²/ε)]/(2B²), Rlin=(B−ε/2)/B². These ε's refer to the
respective spectral variables, which have different dimensions; B²/ε and
B/ε are dimensionless in their respective formulas. Thus raw quadratic
rigging fails on this particular input however small its ultraviolet support,
whereas deparametrized positive-frequency rigging on the same input is finite.
This is not a counterexample to equivalence after dressing the domains.

## Actual Abel-regulated lapse average (analytic, separately numerically checked)
Insert exp(−ε|N|) into the lapse integral with normalization dN/(2π).
Fubini is justified by finite packet norm and the integrable lapse cutoff.
Its Fourier transform is Kε(z)=ε/[π(ε²+z²)], not a rectangular kernel.
By symmetry p↔ω the signed spectral densities on the normalized triangle are

  gquad(z)=log(B/√|z|)/B² for 0<|z|<B²,
  glin(z)=(B−|z|)/B² for |z|<B,

both zero outside the indicated support. They follow by differentiating the
two *finite* spectral-window probabilities and contain no atom at zero since
both probabilities tend to zero. For A=B²/ε, integration by parts gives

  ∫ Kε gquad = Ti₂(A)/(π B²)
    = log A/(2 B²) + Ti₂(1/A)/(π B²),
  Ti₂(x)=∫₀ˣ arctan(u) du/u,

since the derivative of Ti₂(A)−Ti₂(1/A) is π/(2A) and it vanishes
at A=1. The boundary term at zero vanishes (u log u→0).
The remainder lies between 0 and ε/(π B⁴). In the linear case the exact
actual group average is

  ∫ Kε glin = [2B arctan(B/ε) − ε log(1+B²/ε²)]/(π B²) → 1/B.

Thus the singular quadratic behavior is **not an artifact of the shape of
the window**; its finite part depends on that shape. No literature-correction
claim: the paper explicitly chooses the linearized constraint before obtaining
its dk normalization. These are spectral-domain consequences for the selected
model, not evidence about full LQG dynamics.

## Checks
check-tr-rigging.py independently integrates in the original (ω,p) coordinates,
including a double quadrature for Abel averaging. At three regulator widths
and B=1.7 the absolute errors are below 2e−9. Restricted theorem files
ThiemannRiggingShell/Band/Shear/Vertex are **pending kernel checking** after
the workspace reset, not receipts. Analytic expressions for the Abel regulator
are independent of any eventually checked theorem about a rectangular bucket.

## Physical-state equivalence (not equivalence of undressed test vectors)
On the positive shell write c=√(12πG). Let dμ=1_{k>0}dk and dν=dμ/(2ck). The map D:L²(dμ)→L²(dν) is (Df)(k)=√(2ck) f(k). The measures have exactly the same null sets; the possibly singular endpoint k=0 has no weight in either. Substituting the actual Radon–Nikodým factor gives ‖Df‖²_ν=‖f‖²_μ, and every raw-space vector g is D[g/√(2ck)]. The same calculation, before taking integrals, identifies both the integrability domains and all matrix elements of spectral multipliers M, e.g. the true TR reflection and positive-frequency clock e^{ickφ}. Thus the high-pass/threshold interference probabilities are unchanged provided the *physical state* is transported. For a raw wave behaving as k^α the infrared quadratic-shell norm exists iff α>0, versus α>−1/2 in the linearized measure; dressing shifts α by +1/2. This is why an undressed kinematic vector whose two shell averages differ is not a counterexample to physical compatibility. ThiemannRiggingDressed gives the explicit measured sqrt map, inverse on representatives, raw form-domain and matrix-element equality; Mathlib kernel recheck still pending. This statement is for diagonal observables; it is not an intertwiner for the ν-space volume operator, which requires the independent eigenbasis transform.

## Universal threshold term and finite raw form: not limited to a flat packet

Take two Lipschitz kinematic packets ψ,χ on x=ω≥0, p≥0, x+p≤B in the flat spectral measure dx dp (dressing by the constant √c converts dk dp). In coordinates v=x+p, y=p−x write H(v,y)=conj(ψ)χ, H₀=H(0,0), and record |H(v,y)−H(v,0)|≤Lᵧ|y|, |H(v,0)−H₀|≤Lᵥv. These separate conditions also allow weights more general than products. At any nonzero |z|<B², the actual signed/off-diagonal spectral density of p²−x² is

  g_H(z) = (1/2)∫_{√|z|}^B H(v,z/v) dv/v.

Indeed dx dp=dv dy/2, −v≤y≤v, and for v>0 the spectral coordinate is z=vy with dy=dz/v. All functions here are integrable on the finite triangle and the set v=0 is null; no distributional delta identity is assumed. Introduce the finite sesquilinear functional

  J_H = (1/2)∫₀ᴮ [H(v,0)−H₀] dv/v.

It exists by the Lᵥ bound. The pointwise error satisfies

  |g_H(z)−(H₀/4) log(B²/|z|)−J_H| ≤ (Lᵧ+Lᵥ) √|z|/2.

Proof: subtract H(v,0) under the spectral integral at a=√|z|. The transverse error is at most (Lᵧ/2)|z|∫ₐᴮ v⁻² dv≤Lᵧa/2. The omitted interval (0,a) in J_H is at most Lᵥa/2. The remaining constant term integrates to H₀ log(B/a)/2. This works for complex off-diagonal forms and either sign of z.

For rectangular regularization 0<ε≤B² it follows, with an *explicit finite part*, that

  |R_box(ε)−(H₀/4)[1+log(B²/ε)]−J_H| ≤ (Lᵧ+Lᵥ)√ε/3.

For actual Abel lapse averaging with Kε(z)=ε/[π(ε²+z²)], the two main terms are

  H₀[(1/4)log(B²/ε)+ Ti₂(ε/B²)/(2π)] + J_H (2/π)atan(B²/ε).

The residual is bounded by (Lᵧ+Lᵥ)√ε/√2, since ∫_ℝ Kε(z)√|z| dz=√(2ε) (substitute z=εt; the Euler beta integral gives ∫₀∞ √t/(1+t²)dt=π/√2). Thus the raw logarithmic divergence has **rank one** on this test space: only the threshold trace conj ψ(0,0)χ(0,0) survives division by log(B²/ε). On the codimension-one subspace ψ(0,0)=0 the undivided box and Abel forms agree in the limit, giving (1/2)∫₀ᴮ conj ψ(v/2,v/2)χ(v/2,v/2) dv/v; this is the positive-shell physical measure directly. Cross forms also have finite limits if only one trace vanishes. Choosing to divide by log isolates a boundary evaluation form; this is **not** a normalizable zero eigenstate in the paper's dk space or a unique rigging scheme. No claim for both signs of the scalar momentum, arbitrary kinematic distributions, or a non-diagonal raw volume transform.

### Sign obstruction after subtracting the divergence
The original regulated quadratic-shell form is positive. Its finite part J, after removing the universal trace logarithm, is **not** a positive inner product on all these tests, and no fixed scalar vertex counterterm repairs it. At the same B choose ψδ(v,y)=max(1−v/δ,0) for 0<δ≤B, with ψδ(0,0)=1 identically. Direct integration gives

  J[ψδ,ψδ] = −3/4 + (1/2)log(δ/B).

Consequently J+c|ψ(0,0)|² is negative for suitable δ for every fixed finite c. The extra 1/4 characteristic of the rectangular rather than Abel finite-part convention is another such c, so does not affect this obstruction. All normalized kinematical rays are unaffected by rescaling the positive norm of the chosen ψδ when discussing sign. There is no impossibility result for a distinct trace-sector rescaling, a different non-scalar/cutoff-dependent prescription, or a restricted test space. Fresh stock Lean certificates: ThiemannRiggingPartitions d4d44314b6cb, ThiemannRiggingTrace b117381fa6f8 (arbitrary-partition transverse and radial estimates); ThiemannRiggingFinitePartSign a6015ee569a8 (on every dyadic refinement a true matched tent pair has 2J-sum ≤−n/2, and such preparations exist for each n at fixed B). Integrating that inequality gives J≤−n/4; closed-form logarithm above is a separate elementary analytic evaluation. Numerical checks are solely consistency checks, not kernel evidence.

## Constructive all-state lift, with no smoothness or finite energy required

There is a bounded linear way to produce **every** positive-frequency spectral
state from genuine square-integrable kinematic wavefunctions, without
extending arbitrary kinematic representatives by point evaluation on a null
curve. Use v=p+ω, y=p−ω and dv dy/2; the physical longitudinal target f
is normalized in dv (the constant v=2√(12πG)k is restored by unitary
rescaling). Fix a dimensionless reference cutoff 1, or use any fixed
positive cutoff with matching units, and put

  w(v)=min(v,1/v),  Ψ_f(v,y)=√(2v) f(v) 1_{v>0, |y|≤w(v)}.

This support is inside the actual positive (ω,p) quadrant. Its original
kinematic norm squared is 2∫min(v²,1)|f(v)|²dv≤2‖f‖². The cap at
large v is necessary to cover packets without a second moment. On a
rectangular spectral window |p²−ω²|=|vy|≤ε the allowed y-halfwidth
is min(w(v),ε/v). Thus for any two f,g the *actual* normalized kinematic
matrix element equals, for 0<ε≤1,

  R_box = ∫ conj(f(v)) g(v) min(v²/ε,1) dv,

with no additional factor of v. For the Abel lapse average the corresponding
multiplier is (2/π)atan(min(v²,1)/ε), obtained by integrating the actual
Cauchy kernel in y. Both multipliers lie in [0,1] and tend to one at
every v>0. Hence every matrix element converges by dominated convergence,
and the associated multiplication operators converge strongly on all
L²(dv). These results apply directly to g replaced by Uβg, the actual
exterior-reflected state, and to scalar-clock translations. This is a
common, explicit kinematic realization, not only a formal isometry
between on-shell weighted measures.

The convergence is **not** in operator norm: arbitrarily close to v=0
both filters are arbitrarily small at fixed ε. For example the unit
f_ε=ε^(−1/4) 1_{0<v<√ε} has rectangular readout exactly 1/3, even as
ε→0; replacing √ε by η√ε and renormalizing gives η²/3. Therefore the
radius of the strong-limit error operator is exactly 1 for every positive
ε≤1, even though any fixed physical state's error tends to zero. The
box result is already exact at finite ε on a band v≥√ε. This recovers
the entire paper's *positive spectral* Hilbert space given its gravitational
mode decomposition; it does not independently reconstruct Θ_TR on the
physical volume lattice or canonically regularize arbitrary raw test data.

Stock-Lean kernel checked true cutoff geometry, the exact normalized box
filter and exact on-band saturation/contractivity in ThiemannRiggingLiftWindow
d48c7c4ed66b; actual positive two-dimensional Tonelli slicing and continuum
DCT statements for both regulators are staged in ThiemannRiggingAllStateLift
awaiting Mathlib. The reciprocal area cutoff 1 is a wave preparation, not
an extra physical scale or a regularization imposed on all states.
