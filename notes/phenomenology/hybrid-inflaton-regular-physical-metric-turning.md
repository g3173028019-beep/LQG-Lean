[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual longitudinal reduced massive FLRW dynamics: regular kinetic crossing, exact metric readout and turning-point Fock ultraviolet limit

Use the original longitudinal reduced scalar-perturbation Hamiltonian of Fernández-Méndez, Mena Marugán, Olmedo, arXiv:1307.5222v2 Eqs. (6),(8),(9),(23),(34),(35) and its actual real T³ mode convention (1)–(3). This result concerns the model's genuine classical homogeneous massive FLRW solutions and the Fock-quantized linear perturbations propagated on them. It is a concrete physical classical-background limit of the hybrid construction, not a replacement or solution of the fully noncommuting quantum homogeneous constraint. In particular the scalar prefactor convention below is the original classical dimensionless ϕ and mass m̃ of Sec. II, not the physical-mass normalized scalar of the later quantum section.

## 1. Exact original massive background and true reduced mode coefficients

Drop bars in the original reduced variables, whose corrections to homogeneous dynamics are quadratic in perturbations; work at the retained background/linear-perturbation order. Use the original conformal lapse N₀=e^α, with primes denoting conformal η derivatives. Put
```
H=α',    u=ϕ',    M=m̃² e^(2α).
```
The source homogeneous constraint (6) and its Hamilton equations give
```
α'=−e^(−2α) π_α,  ϕ'=e^(−2α) π_ϕ,
π_ϕ'=−e^(4α)m̃²ϕ,  π_α'=−3 e^(4α)m̃²ϕ²,
H²=u²+Mϕ²,       H'=H²−3u²,       u'=−2Hu−Mϕ.
```
These are actual background equations with the source scalar normalization. The π_α expression holds on Hamiltonian constraint, as appropriate at background order. In particular, since M'=2HM,
```
u''=(2H²+6u²−M)u=−S u,     S=M−2H²−6u².
```
To see this without division by u, differentiate u', substitute M'=2HM and replace Mϕ by −u'−2Hu; the u' terms cancel, leaving [−2H'+4H²−M]u.

Let q=original barred mode f and p=original barred canonical π_f, not the scaled dimensionless oscillator quadrature of prior quantum-source notes. Let w=2π|n|/l₀>0 be its actual frequency. The exact original coefficients in (23) simplify along this genuine background to
```
g=E_(ππ)=1−3u²/w²,
h=E_(fπ)=3uu'/w²=−g'/2,
F=E_(ff)=w²+S−3u'²/w² .
```
Indeed the mixed source factor L=e^(6α)m̃²ϕ−2π_απ_ϕ satisfies e^(−4α)L=Mϕ+2Hu=−u'. The original middle non-UV expression in E_(ff) is M−(H²+15u²+3Mϕ²)/2=S by the homogeneous constraint. Thus with the actual conformal lapse, the source reduced quadratic Hamiltonian is (g p²+2hqp+F q²)/2 and Hamilton's equations are exactly
```
q'=h q+g p,       p'=−F q−h p.
```
The full original coefficient retained includes its nonzero mixed term and the w^-2 part in F; dropping either would destroy the next physical identities.

The instantaneous real Hamiltonian discriminant is
```
g F−h² = [(w²−3u²)(w²+S)−3u'²]/w².
```
Write x=w²,D=3u²,C=3u'². Its two algebraic roots in x are x±=(D−S±sqrt((D+S)²+4C))/2, with x−<D<x+ whenever u'≠0. In particular at g=0 and u'≠0 the determinant is strictly negative, not zero; the instantaneous Hamiltonian flow is finite and hyperbolic even though the momentum-squared coefficient vanishes. This is a local source Hamiltonian property, not a time-independent particle stability or growing-mode conclusion. Time-dependent canonical transformations need not preserve that instantaneous sign, and the actual propagator below is used instead.

## 2. Exact smooth canonical propagation and physical metric at a kinetic crossing

The original two-component Hamiltonian system has smooth real coefficients on every compact regular background time interval, including at g=0. Its fundamental matrix exists uniquely, is symplectic (trace zero generator), and solves the full source canonical equation. The second-order q-only equation obtained by solving p=(q'−h q)/g away from zeros instead reads
```
q''−(g'/g)q'+[gF+g''/2−g'²/(2g)−g'²/4]q=0.
```
The apparent singularity at g=0 is an elimination artifact, not a discontinuous background or a free matching rule for the original physical solution.

At a simple zero t_* of g, write g₁=g'(t_*)≠0, g₂=g''(t_*). Every true canonical solution has
```
q'(t_*)=−g₁ q(t_*)/2,
q''(t_*)=(−g₂/2+g₁²/4)q(t_*)+g₁ p(t_*).
```
For prescribed q0,p0 there is a unique smooth local solution; the equivalent (q,q'') initial readout has invertible determinant g₁. Taylor coefficients of the two q-components for initial phase-space vectors (1,0),(0,1) are respectively
```
1−g₁ τ/2+(−g₂/4+g₁²/8)τ²+O(τ³),      g₁ τ²/2+O(τ³),
```
with τ=η−η_*. Their q,q' Wronskian is exactly g(η) because the underlying phase-space fundamental determinant is one. Thus the second branch genuinely starts at order two, and matching q,q' alone cannot recover the full canonical state; matching q,q'' (or the actual metric below) does recover it at a simple crossing. This is not an alternative matching ansatz.

Define the geometric variable z=u p−u' q. Equation (35) of the original source gives the actual longitudinal scalar metric amplitude (the a_(n,ε) of its perturbed metric (34))
```
a_geom=(3e^(−α)/w²) z .
```
This is the original metric observable after solving the linear constraints, not a test oscillator substituted for it. At a kinetic crossing u²=w²/3 and hence u≠0, so the pair (q,z) determines p=(z+u'q)/u with no singularity. The original geometric readout supplies the missing canonical datum precisely where q' alone does not.

More generally the exact source equations and u''=−S u give the striking cancellations
```
z' = −w² u q                (all times),
q' = (u'/u)q + g z/u        (where u≠0).
```
For the first identity expand z'=u'p+u p'−u''q−u'q'. The p coefficient u'(1−g)−u h vanishes and the remaining q coefficient is −uF−u''−u'h=−w²u, because the actual 3u'^2/w² terms cancel identically. For the second, the coefficient h+g u'/u is just u'/u. In particular if u≠0 define X=q/u then the exact system is
```
X'=(1/u²−3/w²)z,        z'=−w²u² X .
```
Eliminate X instead of the original momentum:
```
z''−2(u'/u)z'+(w²−3u²)z=0.
```
No coefficient is singular at g=0. For a_geom itself, using z=(w²/3)e^α a_geom and H'=H²−3u², this becomes
```
a_geom''+2(H−u'/u)a_geom'
            +[w²+2(H'−H u'/u)] a_geom=0 ,
```
the smooth actual scalar longitudinal metric equation at a regular kinetic crossing. No extra gauge assumptions beyond the existing source reduction enter this derivation.

## 3. Genuine massive scalar turning point and a regular metric jet

If u=0 at some η_t and u'≠0, the scalar itself is not a good local monotone time. The original (q,p) canonical system is still smooth: g=1,h=0 there, so q'=p at that instant. The actual metric z is not divided by u and remains smooth. From the all-time exact relation z'=−w²u q and u''=−S u obtain on the true turning slice
```
z=−u'q,  z'=0,  z''=−w²u'q=w²z,  z'''=−2w²u'p.
```
The last identity differentiates z' twice and uses u''=u=0, q'=p at the turn. Therefore the real geometric jet (z,z''') is an invertible initial-data chart there, reconstructing the full canonical q,p. It is equivalent to the original linear geometry readout together with derivatives of the known e^α rescaling. It does not claim that the scalar field alone is a clock or that every arbitrary prescribed metric derivative set is allowed: the true equations require the displayed z',z'' compatibility.

Both types of crossings actually occur along one regular physical massive background. For any genuine fixed nonzero w choose at η=0 ϕ=0, any real α, u=w/√3>0, H=+u. This satisfies the original homogeneous constraint and selects the expanding classical branch (nonzero π_α). Then u'=−2Hu≠0 and g' =4H>0, so the true regular solution passes a simple kinetic crossing. In proper conformal-rescaled time dt=e^α dη write v=e^(−α)u and K=e^(−α)H; the genuine background obeys
```
φdot=v, vdot=−3Kv−m̃²ϕ, K²=v²+m̃²ϕ², Kdot=−3v².
```
As long as v>0 after this initial point, ϕ increases; on some early t₁>0, ϕ(t₁)>0, and afterwards vdot≤−m̃²ϕ(t₁)<0 while v remains positive, so it reaches zero at finite proper time. The energy K² decreases and bounds |v|,|ϕ|,K along the expanding branch, so there is no finite proper-time obstruction before this turning point and e^α remains finite positive on that interval. There K=m̃|ϕ|>0 and u' = −Mϕ≠0; this is the actual simple massive scalar turn. On a slightly extended compact interval encompassing both crossings the original physical canonical flow and geometric readout thus have the smooth behavior established above. No background is frozen in time.

## 4. Genuine simultaneous all-mode Fock evolution through both crossings

In the actual source quantization of modes (its Eq. (17)), put b=(sqrt(w) q+i p/sqrt(w))/sqrt(2), with [b,b†]=1. On the genuine time-dependent homogeneous solution the classical equations yield exactly
```
b'=−i Ω_w b + R_w conjugate(b),
Ω_w=(w g+F/w)/2 = w+(S−3u²)/(2w)−3u'²/(2w³),
R_w=h+i(wg−F/w)/2 = 3uu'/w²−i(S+3u²)/(2w)+3i u'²/(2w³).
```
For any compact regular time interval containing the two actual crossings, all background derivatives needed here are bounded. Thus uniformly Ω_w=w+O(w^-1), Ω_w'=O(w^-1), R_w,R_w'=O(w^-1). For every sufficiently large w, Ω_w≥w/2. The finite set of small frequencies, potentially with g=0 or negative at some time, has its original smooth canonical propagator just proved.

For all high modes factor out exp(−iΘ_w), Θ_w=∫Ω_w. The interaction-picture fundamental matrix has entries α̃,β̃ obeying the standard off-diagonal generator with R_w exp(2iΘ_w) and its conjugate. Its norm is bounded uniformly by exp(∫|R_w|) and its derivative by O(w^-1). In the actual integral for β̃, integrate R_w exp(2iΘ_w) conjugate(α̃) by parts using derivative of the phase, 2iΩ_w. Boundary terms are O(w^-2). The derivative of R_w/Ω_w is O(w^-2), and its product with α̃' is O(w^-3); the integrated remainder is O(w^-2) uniformly on the compact time interval. Therefore the genuine original canonical propagator gives
```
|β_w(η,η₀)|≤C/w²
```
uniformly in η on that interval. Here β is the actual Fock Bogoliubov coefficient relative to the fixed original complex structure, not a parameter from instantaneous diagonalization. The original 3d real-mode sum of |β|² converges, so the full source classical-background mode dynamics has unitary Fock implementation through the same crossings. Continuity follows from finite projections plus the uniformly summable tails of β and strong continuity of the diagonal α phases; the continuous implementer may be lifted in time up to a phase. Equal cine/sine pair actions preserve the genuine torus momentum-zero sector. This proof directly includes the full original mixed source at low modes and its given actual high-frequency coefficients, while leaving the fully quantum noncommuting background dynamics and any total signed constraint extension separate.

## 5. Actual geometry Sobolev readout and Fock pointwise turning limit

On a smooth compact background interval let the classical initial pair data have finite genuine one-particle real norm
```
Σ_(n,ε) (w |q|²+|p|²/w).
```
The uniform mode propagator estimates preserve this Hilbert space (since |b|² is half that mode norm). The exact original a_geom and a_geom' = −3e^(-α)u q−H a_geom give
```
Σ w³ |a_geom|² + Σ w |a_geom'|² ≤ C Σ (w |q|²+|p|²/w).
```
Here lower w is bounded away from zero because the original zero mode is omitted; apply the squared triangle bound to u p/w² and u' q/w² and then to the derivative. Thus genuine metric perturbations are controlled in H^(3/2) with H^(1/2) time derivative. At the actual scalar turn u=0, the field expression reduces to −3e^(-α)u' q/w², gaining another Sobolev order on that slice: Σ w^5|a_geom|² <∞. This is actual linearized geometric readout rather than the occupation of a chosen diagonalized toy oscillator.

There is a corresponding precise ultraviolet fact in the original Fock vacuum propagated from a fixed conformal time η₀ along this actual classical solution. At time η, use the Heisenberg evolved q,p from the full unitary canonical flow. In the original vacuum state, the proven β=O(w^-2), |α|²=1+|β|² give uniformly
```
Var(q)= (1/(2w))(1+O(w^-2)),
Var(p)= (w/2)(1+O(w^-2)),
Re⟨qp⟩=O(w^-2).
```
These follow directly by substituting evolved b=αb₀+βb₀† into q,p (normalization ħ=1). Thus for the actual metric mode
```
Var(a_geom)= (9e^(-2α)/2) u² w^-3 + O(w^-5)
```
uniformly over the same compact interval. At the true scalar turn u=0, more precisely
```
Var(a_geom)= (9e^(-2α)/2) u'² w^-5(1+O(w^-2)).
```
Since distinct real oscillator modes do not mix and the evolved state factorizes in their two-point correlations, the pointwise field truncated at |n|≤R with the actual harmonics of Eq. (1) has variance the sum of these expressions times Q_(n,ε)(θ)². For every pair Q_c²+Q_s²=2, so the leading lattice sums equal sums over the full nonzero Z³ lattice, independent of θ. Cube counting #(|n|≤R)=(4π/3)R³+O(R²+1) and partial summation give
```
Σ_{0<|n|≤R} w^-3 = l₀³/(2π²) log R+O(1),
Σ_{|n|>R} w^-5 = l₀⁵/(16π⁴) R^-2+O(R^-3).
```
Accordingly at any regular time with u≠0 the pointwise metric cutoff has vacuum variance
```
Var(a_geom,R(θ)) =
     [9 l₀³ e^(-2α) u²/(4π²)] log R+O(1).
```
Ordinary smeared metric fields are of course meaningful; this is the precise pointwise ultraviolet behavior of the actual source observable within the specified vacuum, not a spacetime singularity. At u=0 its pointwise limit is instead a well-defined Segal linear Fock field, since the actual one-particle coefficients have finite squared sum, with tail variance
```
[9 l₀⁵ e^(-2α) u'²/(32π⁴)] R^-2+O(R^-3).
```
The Segal field is self-adjoint on its canonical Fock realization, with finite-particle vectors a domain core by the usual field estimate and analyticity. This stronger spatial readout on the scalar turning slice is a genuine consequence of the original metric formula, not a change in vacuum or removal of physical modes.

One can quantify precisely the approach to that improved slice: for η→η_t, R→∞, the p-part of a_geom,R acting on the original vacuum has squared norm
```
[9 l₀³ e^(-2α_t) (u'_t)²/(4π²)+o(1)] (η−η_t)² log R + O(u²)
```
from the same lattice estimate and the uniformly summable high p covariance correction. Each fixed mode's p coefficient tends to zero. The q-part converges strongly to the full turning observable's vacuum vector along every joint path, since its one-particle coefficients are dominated uniformly by a square-summable O(w^-5/2) sequence and are continuous modewise. Thus the actual pointwise field one-particle vector converges strongly to the turning slice if and only if (η−η_t)² log R→0. The same sufficient strong graph convergence holds on every fixed finite total-number subspace by the standard Fock field bound. Along a path with (η−η_t)² log R→λ∈(0,∞), the p-part converges weakly to zero but retains the finite nonzero indicated norm defect, while the q-part converges strongly, so the total vacuum variance differs from the true turning variance by the indicated coefficient times λ. If the product diverges the variance diverges. This resolves the joint physical-clock/UV-limit order of this concrete observable, not a property of an arbitrary quantum homogeneous state.

## Scope

The actual Sec. II reduced massive FLRW Hamiltonian propagates through both a kinetic turning and a scalar-clock failure on a single genuine on-shell homogeneous solution, retaining all original coefficients. The true constrained metric readout gives exact invertible local canonical data at these crossings, a regular scalar metric equation where u≠0, global compact-interval all-mode Fock propagation, and a quantitative quantum geometric readout in the original propagated vacuum with a precise enhanced turning slice. No full quantum homogeneous backreaction, noncommuting cutoff extension, physical zero-shell density of the total signed hybrid operator, or bouncing effective (holonomy-corrected) background claim is inferred from this classical-background analysis. Lean verifies the original coefficient cancellations, local data matrices, geometric equations and finite variance algebra; the background existence, all-mode propagator, lattice and Fock limits are analytic.
