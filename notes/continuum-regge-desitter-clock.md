[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exponentially expanding space: an exact Regge cosmological clock and its physical resolution threshold

Consider the actual homogeneous 4-dimensional rectangular Lorentzian
prism action of [Gentle, arXiv:1208.1502v1](https://arxiv.org/abs/1208.1502v1),
now adding the ordinary cosmological volume term −Λ Σ V₄, Λ>0. The
space is a flat FLRW 3-torus of coordinate period one and n cells per
axis, locally de Sitter in the continuum, H²=Λ/3. This is a distinct
model from the spherical spatial polytopes of
[Tsuda–Fujiwara, PTEP 2021 083E01](https://doi.org/10.1093/ptep/ptab079),
and not a correction to either paper. We use the FULL spacelike and
timelike hinge action, derive actual stationary lapses and all three
spatial matches, and read curvature from actual hinge holonomy.

## Exact nonperturbative constraint and lapse elimination

In one expanding slab write endpoints a₋,a₊>0, clock h>0, middle
c=(a₋+a₊)/2, half-increment d=(a₊-a₋)/2, velocity v=2d/h,
b=v/(2n), r=sqrt(1-2b²), A=atan(b²/r), s=n⁻². For timelike struts
0<b<1/sqrt(3). As in continuum-kasner-action.md, set
 ell(v)=4 F(b,b)/s,
 theta(v)=ell(v)-v ell'(v)=4n² A/r.
The spatial side length interpolates linearly inside each inertial
prism. Its ACTUAL four-volume, summed over the torus in one slab, is
 h integral_0^1 (a₋+x(a₊−a₋))³ dx = h(c³+c d²), not h c³.
This gives the exact action 3hc ell(v)−Λ h(c³+c d²), up to the
original fixed exterior Regge boundary term. Varying h at fixed scale
endpoints, equivalent to the strut inside its strictly timelike range,
gives the original temporal equation
  3 theta(v)=Λ(c²+d²)=Λ(a₋²+a₊²)/2.
Set x=a₋², y=a₊². theta is strictly increasing at positive v, because
A and 1/r are, so v=v((x+y)/2) is the unique local expanding answer.
Eliminating h from the true stationary action gives exactly
  S_red(x,y)=(y-x) f((x+y)/2), f(z)=(3/2)ell'(v(z)).
Thus after a nontrivial strut solve the action becomes midpoint
quadrature of a one-dimensional Hamilton–Jacobi one-form. The
endpoint equations are still present; an arbitrary positive clock
does NOT extremize this quadrature. By theta'=-v ell'' one obtains
  f'(z)=−Λ/(2v), f''(z)=Λ v'(z)/(2v²)>0
on the whole expanding timelike branch, not just near the GR limit.

## Actual fully discrete solutions, not a GR sample

At an internal level x, consecutive squared-scale increments d₋,d₊>0
(now full increments in x) must obey
  G(x,-d₋)=G(x,d₊),   G(x,d)=f(x+d/2)−(d/2) f'(x+d/2).
Indeed these are the opposite endpoint derivatives of the two reduced
slabs. Since dG/dd=−d f''(x+d/2)/4, equally
  integral_0^d₊ t f''(x+t/2)dt=integral_0^d₋ t f''(x-t/2)dt.
There is a unique small positive outgoing increment on every regular
compact expanding interval, d₊=d₋+O(d₋²), uniformly in sufficiently
large n on fixed scale-factor intervals away from zero. This follows
by using d times sqrt((G(x,0)-G(x,d))/d²) as analytic local clock.
By coordinate-axis permutation symmetry at the diagonal the three
independent directional gradients of the full prism action are equal;
stationarity in the common scale annihilates each individually. Taking
stationarity of the reduced action is legitimate because the eliminated
lapse solves its original EOM. We have therefore solved all four
homogeneous prism equations, not just a chosen discrete Friedmann
constraint. Midpoint quadrature for the exact proper time
  integral_(a₋)^a₊ da/v(a²)
differs from the actual slab h=(a₊-a₋)/v((a₋²+a₊²)/2) by O((Δa)³).
The square-coordinate step bound and discrete Grönwall (or the bound
on |Δlog d| per variation of x) prevent clock collapse on the compact
interval. Thus actual finite-lapse trajectories converge at second
order to the exact finite-n proper-time law. With H fixed and fixed
initial a₀>0 the n→∞ family converges to a₀ exp(Ht), including
velocities, on every fixed regular time interval with O(n⁻²+h₀²).
No statement about unsymmetric stationary branches is needed.

## What curvature do those prisms genuinely measure?

As h→0 at fixed n the exact Friedmann relation is
  Λ(a/n)²=12 G(b),    G(b)=A/r,    a'=2nb.
Each of the three actual circular-hinge sectional curvatures of
continuum-kasner-holonomy.md is 4n² r A/c² at finite h. In fact it is
already H² r² (1+d²/c²) by the exact finite lapse above. Each of the
three boost-hinge curvatures at a time interface tends to
  k_T=a''/[a(1-b²)].
This is obtained by taking the actual rapidity difference on the two
adjacent slabs divided by the barycentric projected dual area there;
the common-term velocity is v((x+y)/2) and the two midpoint shifts
are ±v'(x)Δx/2, with successive Δx differences O((Δx)²), so the
quadratic terms cancel to second order just as on the Kasner bridge.
Differentiating the EXACT constraint gives
 G'(b)=2b/[(1-b²) r²]+2b A/r³,
 k_S=H²(1−2b²),
 k_T=H²(1−2b²)/[1+(1−b²)A/r].
All six approach H² when the physical cell a/n in Hubble units goes
to zero. In particular the actual dual-area curvature-squared tends
to 24H⁴, with equal electric and spatial sections at full resolution.

This convergence is NOT uniform over arbitrarily many e-folds with
fixed n. Already at the strict timelike interior b=1/2, k_S/H²=1/2
and k_T/H²=[2+(3/2)sqrt(2) atan(1/(2sqrt(2)))]⁻¹, both measured on
a genuine constrained solution. At the boundary b→1/sqrt(3),
  H a_*/n = sqrt(2π/sqrt(3)),
  k_S/H² → 1/3,   k_T/H² → 1/(3+π/sqrt(3)).
The proper time to the edge at fixed n,a₀ is finite. Writing l=a/n,
dl/dt=2b(l) and b(l)=Hl/2+O(l³) near zero shows
  t_*(n)=H⁻¹ log n+O(1)   (fixed a₀,Λ).
More precisely the bounded part is H⁻¹ log(l_*/a₀)
+integral_0^l_* [1/(2b(l))-1/(Hl)]dl + o(1). The last integral
converges at both endpoints. For an actual finite-lapse family the
curvature-limit claim at the boundary is nested: refine the lapse on
compact timelike intervals first, then approach b_*. No use of a null
strut as a valid free variational parameter. Discretization ceases to
resolve de Sitter when physical cells become Hubble-sized; this does
NOT end the GR solution, give a quantum bounce, or prove an EPRL
continuum limit. Stock e4e9157a verifies exact four-volume, lapse
reduction and finite circular-hinge relations; the inverse/ODE/limit
joins are the analytic derivation above, not kernel receipts.
