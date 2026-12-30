[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine Einstein–scalar relational dynamics on the Lorentzian Regge prisms

Use the homogeneous cubic flat-torus sector with positive scale a of
[Gentle's rectangular 4D geometry](https://arxiv.org/abs/1208.1502v1).
Here Λ=0; ADD a minimally coupled homogeneous massless scalar with its
affine finite-element kinetic action ∫−(∂φ)²/2 over each actual flat
spacetime prism (units 8πG=1). φ is affine in inertial slab-center
time, continuous across the glued side walls, and takes its stated
constant values at the two boundary slices. We vary the scalar too;
no continuum density or stiff-fluid equation of state is inserted.
This is a coupled classical calculation, not a deparametrization of
the full Han integral or an LQC bounce.

## First integrals of the original finite action

Set c=(a₋+a₊)/2, d=(a₊−a₋)/2, h>0, v=2d/h, w=(φ₊−φ₋)/h and
M=c(c²+d²), the geometric swept mean three-volume. Let ell(v) and
theta(v)=ell−v ell'=4n² G(b) with b=v/(2n),
G=atan(b²/r)/r, r²=1−2b², from continuum-regge-desitter-clock.md.
The signed Regge+matter slab action (fixed exterior hinge term aside) is
 h[3c ell(v)+M w²/2].
Scalar stationarity at consecutive slabs gives the actual conserved
momentum Q=Mw. Work on an expanding branch with Q≠0. The free-
strut equation is 3c theta=Mw²/2. Subtract Q Δφ BEFORE using that
first integral: the gravitational Routh slab becomes
 h[3c ell(v)−Q²/(2M)], not a positive effective potential. Hence
 theta(v)=Q²/[6 c²(c²+d²)],   S_red=3c(a₊−a₋) ell'(v).
Eliminate h through this strictly monotone positive-velocity temporal
equation, then solve the spatial stationarity of S_red. Reconstruct
φ by Δφ=Q h/M, not by evaluating a continuum logarithm. Original
three directional scale gradients at isotropy are equal, so joint
scale stationarity annihilates EACH. The homogeneous scalar, strut
and all three spatial variations therefore hold simultaneously.

## Why a genuine finite forward time step exists on the causal branch

Write x=log a, midpoint x_c, δ=x₊−x₋, w₀=Q²/(6exp(4x_c)) (this w₀
is a kinetic-energy parameter, not φ-dot). Set g(w₀)=ell'(theta⁻¹(w₀)).
Then g'=−1/v and g''=1/(v² theta'(v)). Geometric means in this
coordinate give exactly
 S_red=3exp(2x_c)sinh(δ) g(w₀/[cosh²(δ/2)cosh δ]).
Let F(x)=3exp(2x)g(Q²/(6exp(4x))). Compared with the exact one-form
integral ∫_(x₋)^x₊ F(x)dx, the symmetric slab has leading defect
 E(x_c) δ³+O(δ⁵),
 E=3 exp(2x_c)(w₀/v)[3/4−(2/3)w₀/(v theta')].
Indeed F''/(3exp(2x_c))=4g+16w₀²g'', while the midpoint expansion
of S_red/δ has coefficient 3exp(2x_c)[g/6−3w₀g'/4].
The true angle function obeys the useful integral identity
 G(b)/b²=∫₀¹[1−2b²+b⁴t²]⁻¹dt,
which is increasing throughout 0<b<1/sqrt(3). Thus v theta'/theta≥2
and the bracket in E is at least 5/12. Nondegeneracy is proved even
at finite causal slopes, not assumed from the continuum Hessian.

At an internal node x, before and after derivatives of the exact
one-form cancel. After subtracting them the two endpoint functions
are a common analytic function of the signed step, with Taylor
3E(x)δ²+O(δ³): this follows by swapping the endpoints of the odd
oriented action. Match its values at −δ_old and +δ_new. Factoring
δ² and inverting the signed square root gives a unique small forward
δ_new=δ_old+O(δ_old²). Like in the de Sitter calculation, on a
compact interior segment this prevents either jumping or accumulation
at finite scale. Actual h=(a₊−a₋)/v and Qh/M are midpoint quadratures
for da/v(a) and Q da/[a³v(a)] up to O((Δa)³), since the exact
finite-lapse arguments differ from the scale-midpoint ones by O((Δa)²).
The true finite Regge–scalar solution converges with O(h₀²) clock
and scalar errors to its finite-n trajectory; on fixed regular
a-intervals the latter has additional O(n⁻²) error to Einstein–scalar.

## Scalar time versus metric time: an exact finite-step distinction

In the n→∞ but STILL finite-time-discrete endpoint, ell=−v² and
 S_red(δ)=−sqrt(6)|Q|·2sinh(δ/2)/sqrt(cosh δ).
It depends only on the step difference, so every fixed positive δ
solves all the spatial matches, and scalar/lapse solved above. Put
R=exp δ. h multiplies by R³ each step; with a proper-time origin
chosen accordingly, a(t_i) is exactly proportional to t_i^(1/3) at
EVERY lattice node, even before refining the clock. Its normalization
at fixed Q still has O(δ²) discretization error. The actual scalar
readout, however, has slope
 (φ_(i+1)−φ_i)/(log t_(i+1)−log t_i)
 =sgn(Q)sqrt(2/3) · [2sinh(δ/2)/(δ sqrt(cosh δ))].
The factor is strictly <1 at finite δ>0: (2sinh(δ/2)/δ)²
=∫∫exp(δ(s+t))dsdt over s,t uniform on [−1/2,1/2], strictly less
than cosh δ by convex interpolation at ±1 and zero mean (interior
mass positive). Its expansion is 1−5δ²/24+O(δ⁴). An exact metric
power at discrete nodes does NOT therefore validate the matter clock.

## The actual timed matter–curvature measurement near the big bang

At fixed n and continuous proper time (the proven finite-clock limit),
 φ'=Q/a³,  G(b)=Q²/(24n² a⁴),  a'=2nb.
Define H_GR²=Q²/(6a⁶). The true circular deficits and inter-slab boost
give, with the barycentric dual areas of continuum-kasner-holonomy.md,
 k_S/H_GR²=r²,
 k_T/H_GR²=−2 r²/[1+(1−b²)G(b)],
 Rhat_00/(φ')²=r²/[1+(1−b²)G(b)].
For the last identity Rhat_00=−3k_T; differentiating G∝a⁻⁴ and the
actual rapidity derivative give the −2 in k_T. Thus all six measured
sections AND the Einstein matter relation approach their GR values
as n a²/|Q|→∞. This is a nonvacuum source match from an actual
measured conserved scalar, not a Ricci-flat consistency check. As
the timelike strut reaches b→1/sqrt(3),
 a_min⁴=Q²/(4 sqrt(3) π n²),
 Rhat_00/(φ')²→1/(3+π/sqrt(3)), rather than the GR value 1.
A strictly timelike interior b=1/2 already gives the analogous
ratio [2+(3/2)sqrt(2)atan(1/(2sqrt(2)))]⁻¹. For each n the classical
mesh ends at finite, positive scale on this chart; a_min∝n^(-1/2)
shrinks to zero. With GR time origin fixed by matching proper time at
an outer a₀>0, this boundary lies at time O(n^(-3/2)): put A=sqrt(n)a,
then dt=n^(-3/2)dA/[2b(A)] and subtract the GR integrand sqrt(6)A²/|Q|.
Their difference is O(A⁻²) at infinity and finite at the timelike
endpoint. Statements right at the boundary use nested time refinement
first. No passage through a null strut, no actual universe bounce and
no quantum claim. Core 057c90b1 checks charge/strut elimination,
Routh sign and stability margin; full finite-action/integral/limit
argument is analytic as recorded here.
