[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# From the original quantum constraint to one finite-clock semiclassical bounce

**What converges.** Fix γ>0, a real original separated extension β, and
a scaled scalar-clock energy E>0. Take K→∞ and measure the original
volume label n=|v|/4 in units K. On every compact interval with
0<u_-≤u≤u_+<∞, u=τ−τ_wall and τ=√(12πG)φ (the time-reversed
convention is equivalent), there are actual positive spectral packets
with the following limits, uniform on that interval:
```
     n/K → X(u)= E [ (1+γ²)/(γ sinh u) + γ sinh u ]/2
     ρ/ρ_c → d(u)/4 = γ² sinh²u / [1+γ² cosh²u]².
```
Volume convergence is **in probability**; every bounded continuous test
converges in expectation, uniformly for bounded Lipschitz tests with a
fixed constant. An unbounded mean volume is not inferred from it. The
bounded literal density converges already in mean square to its moving
value. These are genuine scalar-clock evolutions of normalized projected
states, not a sequence independently prepared at each clock. The same
estimates apply for every β, without assuming a common self-adjoint
boundary condition. Choose an interval crossing
u_B=asinh(sqrt(1+γ²)/γ): the packets contract and then expand, attaining
the limiting minimum X=E sqrt(1+γ²) and the physically sharp maximal
density ρ_c/[4(1+γ²)]. This is one controlled high-frequency bounce,
not a proof of physical passage through the finite scalar time u=0,
of two bounces in one full history, or of uniform approximation for
unbounded time or arbitrary states. Compare the effective branch and
numerical Gaussian trajectories in [Assanioussi et al., §V.2.3,
VI.2](https://arxiv.org/html/1906.05315v1); here the source of the
asymptotic evolution is their actual five-term gravitational ordering.

## 1. Centered coefficients and positive branch

Set h=1/K (a scale parameter, not dimensional Planck's constant),
A_h=h²Hβ, Hβ=Θβ/(12πG), x=hn. Before any Fourier approximation the
off-diagonal lattice coefficient from n to n+r equals
```
  d_r X sqrt(X²−(rh/2)²),    X=h(n+r/2),
  d_{±1}=g=γ²,  d_{±2}=−(1+g)/4.
```
The diagonal is d₀x² with d₀=(1−3g)/2. Since
X²−X sqrt(X²−s²)=Xs²/[X+sqrt(X²−s²)], the Weyl-midpoint substitution
X² costs ≤s² for X positive. This specifically establishes **zero
order-h subprincipal term** away from the first label. The principal
symbol from the actual bandwidth-two matrix is p(x,θ)=x²d(θ),
d(θ)=sin²θ−g(1−cosθ)². On 0<θ<2 arctan(1/γ) take the genuine
positive sheet e=x f(θ), f=√d. Hamilton's equations for e are
X'=X f', θ'=−f, Xf=E. Writing T=cot(θ/2) gives T'=sqrt(T²−g);
T=γ cosh u on this branch. The formulas stated above now follow by
substitution. At u_B, f'=0, f''=−(1+g)sin²θ_B/f<0:
the acceleration X''=−X f f'' is strictly positive. The sign choice
e^{-iτ√H} describes this branch; reversing τ, or choosing the conjugate
carrier with the other convention, yields the same observable bounce.

## 2. Smooth packet and its propagated envelope

Choose t₀ in the given interval, a normalized Schwartz envelope a₀
(e.g. exp(-y²/2)/π^(1/4)), and a fixed smooth compact cutoff χ(x)
equal to one on a neighborhood of the whole ray X(t), supported strictly
inside x>0. For y=(hn−X(t))/√h form the finite original tape
```
 B_h(t)_n = h^(1/4) χ(hn) exp[i(S(t)+θ(t)(hn−X(t)))/h] a(t,y),
 S'=θX'−e .
```
Here D_y=−i∂_y. The envelope solves the *necessary* quadratic transport
```
 i ∂_t a = (f'/2)(yD_y+D_y y)a + (X f''/2)D_y²a.
```
For example with r'=f'r, r(t₀)=1, b'=X f''/r², b(t₀)=0 the exact
solution is r^(-1/2)[exp(−i b D_y²/2)a₀](y/r).
On each compact interval r stays positive and these are uniformly
Schwartz. The sampled norms tend to one uniformly (Riemann sums or
Poisson summation); a smoothly cut off tail separated from X costs
O(h^M) for every fixed M, also after a bounded number of spatial or
time derivatives and finite shifts. These compactly supported vectors
are in Dom(A_h^m) for every fixed m, no matter which β is used.

## 3. Error estimate for the actual unbounded square root

Demodulate the packet and let ε=√h. A shift by r in n acts on a(y)
as exp(irθ)a(y+rε). Taylor expanding the exact midpoint matrix and
summing r∈{0,±1,±2} gives on each uniform Schwartz family
```
 A_h = p₀ + ε(p_x y+p_θ D_y)
       + (ε²/2)[p_xx y²+p_xθ(yD_y+D_y y)+p_θθ D_y²]+O(ε³).
```
For clarity the O(ε³) is a norm estimate on these packets, not a
full operator-norm approximation. Taylor with integral remainder
controls each shift by derivatives up to 3 times a polynomial in y.
On the support of χ the radial denominators are uniformly smooth, so
the same bound holds for any fixed number of y derivatives and weights;
outside the central region the Schwartz tails absorb the cutoff and
its derivatives. Sampling a bound C(1+|y|)^(-2) gives a uniform ℓ²
bound after multiplication by h^(1/4). In particular each application
of A_h−E² gains O(√h) on this class, with the remainders controlled in
these same seminorms; three applications give O(h^(3/2)) in norm.

This is enough to justify taking the positive square root spectrally
without imposing an unknown global pseudodifferential calculus on the
quantum extension. For j(λ)=√max(λ,0), real λ, one has globally
```
 |j(λ)−E−(λ−E²)/(2E)+(λ−E²)²/(8E³)|
       ≤ C_E |λ−E²|³ .
```
On λ≥0 the remainder equals
(λ−E²)^3(√λ+3E)/[8E³(√λ+E)^3]; on λ<0 use |λ−E²|≥E².
Thus the operator Taylor remainder on B_h is O(h^(3/2)), not just
an expectation bound; similarly ‖(1−Πβ)B_h‖ is O(h^(3/2)) since
every λ≤0 is separated from E². After substitution the linear and
Weyl-ordered quadratic coefficients are the first and second
derivatives of e=√p (the square of the linear term supplies the
necessary Hessian correction). Differentiating the proposed envelope,
S and ray cancels every term through order h:
```
   ‖(ih∂_t−j(A_h)) B_h(t)‖ ≤ C h^(3/2).
```
Duhamel and unitarity now give uniformly
‖exp[−i(t−t₀)j(A_h)/h]B_h(t₀)−B_h(t)‖≤C'√h on the interval.
Normalizing the *one* initial projected packet Πβ B_h(t₀) changes
the result by o(1) (indeed O(√h)); on that subspace j(A_h)/h is the
actual positive scalar-clock Hamiltonian. All constants use local
stencils, the fixed branch and elementary spectral inequalities, not
the far-end extension or a postulated semiclassical state evolution.

## 4. Test actual measurements, not just a solution of the ray equations

The geometric lattice distribution of B_h(t) has width O(√h) in x=hn;
norm convergence transfers probability concentration to the physical
packet even if its far tail has divergent polynomial volume moments.
The original finite-band signed density D=4ρ/ρ_c on B_h(t) differs in
norm from d(θ(t))B_h(t) by O(√h), directly from its two shifts and
slow coefficients at n≈X(t)/h. D is bounded by the independent
[all-tape factorization](tr-actual-sandwiched-density.md). Compression
to Πβ cannot increase this norm; hence expectation and variance of the
genuine physical density obey the above limit. In particular its
peak on a compact interval surrounding the turning point tends to the
same effective cap as the exact physical supremum. This result and the
negative finite-preparation counterexample are compatible; they concern
very different states.

**Verification boundary.** Stock Lean ThiemannScalarBouncePacket
5aaa59a35e68 checks the actual midpoint error, full finite-shift
expansion through its exact remainder, positive-root cubic remainder,
polarized Hamiltonian Hessian and turning-point sign algebra. The
spectral theorem, envelope, Duhamel and probability argument above
are analytic, not a complete Lean verification. One [local diagnostic
at the turning point] (archive reference: tr_bounce_residual.py) applies the unmodified
five-diagonal coefficients and the quadratic root Taylor polynomial, not
a finite-box eigenvalue model. For γ=E=1 and K=100,400,1600, respectively,
K^(3/2) times its local norm residual is 1.632,1.547,1.526; the third
spectral moment norm in the same units stays 4.503,4.028,3.912. This
supports the residual scaling but is not used to prove it.
