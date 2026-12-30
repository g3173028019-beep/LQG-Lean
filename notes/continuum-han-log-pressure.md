[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# An actual signed bulk coefficient at logarithmic order: −15

Han [arXiv:2612.40411v1](https://arxiv.org/abs/2612.40411), Eqs.
(1)–(3), (19)–(21), (28)–(29); real γ fixed, λ=t³/4, t in the
certified narrow band with η(t)≠0, A=3m+1. For an even four-torus B
let V=|B|, Lmax its longest lattice period and Z_m(B) the ORIGINAL
signed partition divided by the unit-value face factor on each of
the 6V plaquettes. The new rate is

       log Z_m(B)/(V log m) → −15
       whenever m→∞ and Lmax→∞, without any relative speed condition.

The original absolute integral has the same log power. In particular
this holds on Han's exponentially growing fixed-physical-size boxes.
It holds for the signed thermodynamic pressure p_m as well:
p_m/log m→−15, taking the thermodynamic limit at each m first.
Returning to the unnormalized original faces using the already
controlled F_(3m+1)(1)=(4λ)^m[C_t+o(1)], C_t>0, gives

      (log Z_raw)/V = 6m log(4λ) − 15 log m + o(log m).

This is a second bulk coefficient, not a value of the finite compensated
remainder. V o(log m) may still be an enormous error, so this does NOT
settle noncollapse/uniqueness of the pressure-independent R(2C).

### Upper on the real field: eliminate three compact-link pivots per site

Write Q_rad,p=∏_{four corners of p}q(r_e), with
q(r)=max(249/250,1−(2/3)tanh²(r/2)), and
Q_ang,p=max(50/51,|τ_p|), where τ_p is the actual normalized
fundamental compressed trace. Let P_p be the reserved four-corner
Haar cap (its product over p is ∏_v P(X_v), the physical seven-frame
star). True retained-strand estimates HanMeasuredDefectDensity,
SimultaneousCorners.all_corners and retained_generic give BOTH

  |W_p| ≤ K P_p Q_rad,p^m,             |W_p| ≤ K P_p Q_ang,p^m.

Consequently one may keep ANY fixed positive fractions of the two
exponents with sum ≤1 simultaneously. No independent-face ansatz.
Use, for example, m/2 for each. In the original polar disintegration
the radial factors and P are independent of the compact SU₂ link
columns: each relative half-frame has the form
k_i⁻¹ B_i⁻¹ B_j k_j, whose Cartan rapidity ignores the compact end
rotations. On integrating only boost variables, the previous
AllBoostVolume/AllBoostRate three-tree Gaussian bound gives per-site
cost ≤C m^(−21/2) even at any fixed positive fraction of m (integer
floor only changes C). This is 7 boosts times 3/2, not 24 independent
corners. The per-site cost factorizes in the upper envelope, not in W.

Choose any direction with period L≥2. For each of the 3 other directions
i and every transverse base x keep the genuine (time,i) plaquettes at
layers t=0,…,L−2. On integrating in DESCENDING t, the link
U_i(x,t+1) occurs precisely once in the remaining selected trace and
in no other remaining row integrating at the same layer or earlier.
The two time-directed links and all earlier spatial links can be held
fixed. Conjugate orientation just replaces U by U⁻¹. Other angular
bounds can be discarded, since ≤1. Conditional on all other data the
fundamental trace is Re tr(UA)/2 with A a product of contractions:
the identity-normalized spin-½ representation is the actual 2×2
fundamental up to a harmless fixed unitary basis. In SU₂ quaternion
coordinates this is a real linear functional ℓ·u of a uniform unit
u∈S³, with ||ℓ||≤1 (compressions still contract for EVERY U).
Rotational invariance gives, for k a fixed fraction of m,

 ∫ max(50/51,|τ|)^k dU
 ≤ (50/51)^k+(4/π)∫₀¹ t^k sqrt(1−t²)dt ≤ C(k+1)^(−3/2).

Use t^k≤exp(−k(1−t)) and sqrt(1−t²)≤sqrt(2(1−t)).
No angular independence between the other links is needed. There
are 3V(1−1/L) pivots, so taking L=Lmax yields the dimensionally
sharp bulk upper bound

             (Z_abs)^(1/V) ≤ C m^[−15+9/(2Lmax)].

The finite combinatorics do not demand cubic aspect ratios.

### Lower on a fixed seed: true n-dependent Haar pocket with gauge removed

On the seed C of any FIXED even side L≥2 choose a rooted spanning tree
of the lattice graph. In the original polar model there are 7
hyperboloid boosts and 4 compact links per site. Gauge-transform the
V−1 tree links to identity; their normalized Haar integrates to one.
The remaining compact chords are 3V+1 independent Haar variables
before weighting. The site boosts transform by simultaneous local
SU₂ conjugation, which preserves their radial near-identity ball.
This is the change of variables of HanExactGaugeLaw/HanMeasuredTreeHaar,
used on the absolute integral, not a treatment of all boosts and links
as unconstrained after weighting.

In this gauge keep all boosts and chords within c/sqrt(m) of the
identity. In regular Cartesian coordinates on H³ and SU₂ their smooth
Haar densities are bounded BELOW by positive constants in that small
ball. Product-volume cost is ≥ c_L m^{−(30V+3)/2}: there are
21V boost dimensions and 9V+3 compact chord dimensions.
There is a genuine uniform face lower bound throughout the pocket.
Only the fundamental spin row needs a quantitative Taylor bound:
z_0=1 at the identity, |z_0|≤1 everywhere and it is C² there, thus
1−z_0≤C r². For clarity, this C² assertion does not follow from
continuity alone. The finitely many fundamental compression matrix
entries in the CP¹ realization are smooth at I: differentiate their
smooth unitary-representation coefficients between the fixed minimal
spin K-finite vectors. Equivalently work in finitely many compact
spinor charts with a partition of unity: in a group neighborhood of I,
the squared transformed unit-spinor norms in all denominators are
uniformly bounded away from zero, and multiplying powers/logarithms of
these norms has two bounded group derivatives. The SU₂ insertions and
the four-matrix trace are smooth as well. This holds in Cartesian
boost coordinates B=exp(b·σ/2), not a singular axis chart at r=0.
The remaining finite low-spin rows required by HanUniformPocket
are ≥ the fixed b<1 there by continuity. The excited higher rows are
already covered by the actual occupation-tail estimate (no
differentiation bound growing with spin is required). Taking c small,
z_0≥1−1/(2m) and z_0^m≥1/2 by Bernoulli. Therefore
HanUniformPocket.averaged_lower makes every physical face ≥1/8
for sufficiently large m. In particular the modulus integral on this
whole seed is bounded below by the stated power times a fixed factor.

For even L, each pair of axes admits a transverse parity character
(v_k mod 2) from the actual periodic geometry. The previously proved
finite-rectangle result HanRectangularVacuumSign.rectangular_sign
therefore gives Z/Z_abs≥1/2 for all sufficiently large m on THIS
fixed seed, η(t)≠0. The scale for that assertion may depend on L.
It follows that for fixed even L the true signed seed root is at least
c_L m^{−(15+3/(2L⁴))}. No sign hypothesis on an arbitrary large
target box has been assumed; a positive pocket ALONE could not give
that signed lower bound.

### Long-clock propagation to all physical tori

For one of the four genuine transfer cuts, let S be transverse site
count, ρ largest absolute eigenvalue. The nuclear one-period estimate
is ∑|λ_j|≤C^S uniformly in m and all transverse sizes, from the
genuine finite one-clock absolute integral. If the OLD clock length
is fixed even L and its signed root per site ≥b>0, then

   b^(LS) ≤ Σ|λ_j|^L ≤ ρ^(L−1) C^S.

For ANY new even length N, Z(N)≥ρ^N. Hence its root per site is
≥ b^[L/(L−1)] C^[−1/(L−1)]. Replace the four axes successively,
always rotating the original Haar integral and using the correct
transfer for the current transverse sizes; no simultaneous spectral
basis. Every OLD length in this procedure is still L. Thus the
power in our common lower bound on ALL even target boxes is

   E_L = [15+3/(2L⁴)] [L/(L−1)]⁴ → 15.

The multiplicative constant depends on L and the fixed theory
parameters, NOT the target box or m after the finite-seed threshold.
Explicitly 0<E_L−15≤227/(L−1). For each ε>0 fix a sufficiently large
even seed FIRST and only then send m→∞. This yields, eventually for
all even boxes, Z_m(B)^(1/V)≥c_ε m^(−15−ε).
Combined with the independent upper this proves the advertised limit.
No unavailable uniform-in-L sign threshold or interchange of the
seed and UV limits. The same bracketing passes to the existing
thermodynamic pressure at fixed m.

**Audit:** HanAngularPivotForest f450bfb3 checks the actual S³ compact
linear trace and reversal, distinct link pivots, the physical dimension
and the gauge-fixed seed count. HanLongClockLogPressure 11ce5f45 checks
the arbitrary-moment spectral inequality, the four-axis exponent loss
and squeeze. The compact/fundamental-row differential attachment, true
Haar integrations, changing seed and asymptotic join above are analytic;
this is NOT an end-to-end kernel-verified determination of p_m.
