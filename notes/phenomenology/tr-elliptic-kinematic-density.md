[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact resolvent of the *original uncompressed* signed-density stencil, and a radial inverse-volume Green function

In the original [Assanioussi et al., arXiv:1906.05315v1, §IV.B](https://arxiv.org/html/1906.05315v1#S4.SS2), the gravitational-tape input to the relational matter density is `D=N⁻¹[Θβ/(12πG)]N⁻¹`, in units `ρ/ρc=D/4`. Its bounded closure on the kinematic tape is independent of β. The physical observable is the different operator `Πβ D Πβ` on the true positive spectral space. These observations concern the actual n-dependent coefficients, **not** a substitution of their infinite-volume limiting symbol.

* The kinematic D has purely absolutely continuous spectrum `[-4γ²,1/(1+γ²)]`, of multiplicity one on the negative interval and two on the positive interval (up to null sets). No eigenvalues, singular continuous sector or exceptional threshold atoms are hidden in the original small-volume rows.
* Every fixed-volume resolvent matrix element comes from two explicit elliptic integrals between roots of a known quartic; the generally nonconstant normalization period is not just the symbol's density-of-states factor.
* Separately, `N⁻¹` itself on the physical Laguerre radial coordinate has a Dirichlet Yukawa integral with *no* unknown spectral sum. The actual signed density is the difference of two locally positive radial energies after that smoothing.
* None of this removes the already displayed **negative discrete spectrum of the physically compressed** density. In particular a negative kinematical continuum becoming only discrete after positive-sector compression is consistent; the new pure-a.c. assertion is not licensed for the physical compressed operator.

## 1. Inverting the genuine volume, not a coordinate surrogate

The [normalized unitary radial image](tr-laguerre-liouville.md) of tape site n is proportional to `X exp(−X/2) L¹_(n−1)(X)`, `X=2s/γ`, in L²(ds/s). Laguerre's differential equation gives exactly
```
 N = −X ∂X² + X/4 = (γ/2)s (−∂s²+γ⁻²)
```
on these rows and their span; their discrete spectral basis fixes the self-adjoint realization. Solving the inhomogeneous scalar ODE, with zero Dirichlet data at s=0 and decay at infinity, therefore gives
```
 (N⁻¹ h)(s) = ∫₀∞ [exp(−|s−t|/γ)−exp(−(s+t)/γ)] h(t) dt/t.     (1)
```
Indeed the derivative jump −2/γ in the first term gives exactly the inverse-volume normalization, and the reflected term imposes the boundary condition. On a Laguerre input its known output divided by n and the integral (1) solve the same ODE with these two boundary conditions; their difference vanishes. These inputs are dense and the exact inverse has norm one. For fixed s>0 the row of (1) is square integrable in dt/t; finite-basis approximation and subsequences identify the almost-everywhere actual kernel on all L² states. This is a bounded inverse because n≥1, not an inverse of a zero-volume state.

Let y=N⁻¹h with h arbitrary kinematic. The radial original gravity operator is `H=−s²∂s²−s∂s−s²`; the closed bounded form is exactly
```
 ⟨h,Dh⟩=∫₀∞ s (|y′(s)|²−|y(s)|²) ds.                         (2)
```
On finite Laguerre inputs integrate by parts. For closure, both maps h↦√s y,√s y′ are bounded into unweighted L²(ds): their normalized kernels are `√(s/t)` times (1) or its s derivative. For s,t≥1 the ratio is bounded by C(1+√|s−t|) and both kernels decay exponentially in |s−t|. For 0<t≤min(1,s), cancellation gives O(√(st)exp(−s/γ)) for the kernels with fixed γ, while for 0<s≤min(1,t) the derivative is bounded by C√(s/t)exp(−t/γ) and the undifferentiated kernel has an extra s. The remaining mixed strips obey the same estimates; the elementary absolute row/column tests apply. Thus (2) extends without claiming y is in the strong operator domain of every Θβ for arbitrary h. The square form of tr-actual-sandwiched-density.md remains an independent discrete upper bound.

## 2. Exact original matrix resolvent as a quartic-period problem

Write `g=γ², A=1+g`, `d₀=(1−3g)/2, d_±1=g, d_±2=−A/4`. The normalized off-diagonal correction is `(2n+r)/(2√(n(n+r)))`, not one. Given any finitely supported forcing u, solve `(D−λ)f=u`, λ off the real line. Put h_n=f_n/√n, h_n=0 for n≤0, `B(z)=Σ_(n≥1) h_n z^n`, `U(z)=Σ√n u_n z^n`; the physical ℓ² norm is the analytic Dirichlet norm `Σn|h_n|²`. Define `d(z)=Σ d_r z^(−r)`, `Q(z)=z²(d(z)−λ)` with nonzero constant d₂. The exact recurrence is
```
 (d−λ) z B′ +(z d′/2) B = U(z)+b,     b=(d₁/2) h₁+d₂h₂.      (3)
```
For n≥1 take the coefficient, obtaining `Σ d_r(n+r/2)h_(n+r)−λn h_n=√n u_n`. At n=0 the displayed constant survives; the possible n=−1 term is identically zero, not a second fictitious source. The actual ODE (3) has solution
```
 B(z)= z/√Q(z) [c +∫₀^z (U(w)+b)dw/√Q(w)].                 (4)
```
Thus small-site details have not been dropped. Let y± solve `A(y₊+y₋)=2g`, `Ay₊y₋=g−1+λ`. The exact factorization is `4Q=−A(z²−2y₊z+1)(z²−2y₋z+1)`. Off the real line there are exactly two simple roots r₁,r₂ in the open disk and two outside (reciprocal pairs; collisions only at the real thresholds). To be analytic at a simple root the bracket in (4) must vanish there. Fix consistent paths from zero to the two roots and a square-root branch on their cut disk. Then
```
 b=−[∫_(r₁)^(r₂) U(w) dw/√Q(w)]/[∫_(r₁)^(r₂) dw/√Q(w)],
 c=−∫₀^(r₁) (U(w)+b)dw/√Q(w).
```
The double-root-free denominator cannot vanish: if it did, U≡0 with b=1 would give via (4) a nonzero analytic solution at both disk roots. Their local square-root singularities are removable (the remaining primitive term is odd in the local square-root coordinate before division); monodromy around each disappears and there are no other singularities inside a slightly larger disk. The resulting nonzero homogeneous ℓ² tape contradicts self-adjointness at nonreal λ. Conversely the conditions construct the true resolvent on every finite input. Choosing different continuations requires continuously transporting the paths, branches and periods together.

## 3. Limiting absorption away from the three thresholds

Take λ→E from the upper half-plane, with `−4g<E<0` or `0<E<1/A`. All roots are simple and the indicated period has a **nonzero** limiting value. Here is a direct way to see that no hidden resonance is assumed.

* On the positive interval write `y₊=cos α`, `y₋=cos β₀`, `0<α<β₀<π`. The two root limits from the disk are exp(iα) and exp(−iβ₀): linearizing `(z+1/z)/2` on a radial inward shift gives the signs; Im y₊<0 and Im y₋>0 above the real line. Transport the period to the angular arc −β₀→α on the inside, taking the limit of its small detour past −α at the boundary. On each of the two open arc segments `dw/√Q=±i dθ/√(d(exp(iθ))−E)`. The simple sign change at −α rotates the phase by a quarter turn. The two integrals have nonzero mutually perpendicular real/imaginary values and cannot cancel. The small detour around that simple root tends to zero. The interior path is homotopic to this arc, not a period winding an unrelated branch point.
* On the negative interval the inner root pair tends to r₀∈(0,1) and exp(−iβ₀). Go from r₀ along the real radius to 1 and then along the unit circle to exp(−iβ₀). Q>0 on the open radial segment since Q(1)=−E>0 and it contains no other roots. The radial contribution is nonzero real; the arc has d−E>0 before its first crossing, giving nonzero imaginary contribution. Again the limit period cannot vanish.

On a neighborhood of each such E the root integrals from the upper half-plane extend as local analytic functions of the spectral parameter: fix interior paths away from all roots except their ends, take local square-root coordinates at each moving simple endpoint and deform the short terminal pieces smoothly/holomorphically there. The regularized halves give ordinary analytic integrals; different continued sheets need not agree. The denominator just bounded is nonzero locally. The finitely many coefficients of (4) giving `⟨u,(D−λ)⁻¹u⟩` thus have continuous, finite boundary values locally, so Stieltjes inversion gives an absolutely continuous spectral measure on each open band. Finite tapes form a dense set. Outside the bands there is no spectrum by the proved norm bounds, and at the finite set of thresholds singular continuous measure cannot be supported.

At E=0 the two simple unit roots are joined by the arc through −1 avoiding the double root +1. If B were an eigenfunction then its numerator in (4) with U=0 must vanish at both simple roots: a nonzero inverse-square-root singularity is not even in Hardy H², whereas `Σn|h_n|²<∞` implies H². The nonvanishing arc integral has constant phase, so (3) forces b=c=0. At E=1/A the exact discrete square form forces `(Ch)_n=(h_(n−1)+h_(n+1))/2=(g/A)h_n`, h₀=0; its nontrivial oscillatory solutions are not in weighted ℓ². At E=−4g equality in the lower bound of the same square form requires `||Ch||=||h||`. Equality in the weighted neighbor-average bound forces h_(n−1)=h_(n+1) for every n; neither nonzero parity subsequence can have that finite norm. Thus all three threshold atoms are excluded.

Finally D differs from even-angle multiplication by `d(exp(iθ))=1/A−A(cosθ−g/A)²`, 0<θ<π, by trace class: each band correction is summably O(n⁻²); parity and zero-mode boundaries are finite rank. Kato–Rosenblum identifies the a.c. multiplicities (one negative branch and two positive branches), completing the kinematic classification. For comparison the physical compression's two positive a.c. branches were proved separately in tr-density-negative-spectrum.md; absence of *physical* embedded or singular continuous spectrum does not follow from a trace-class comparison alone.

Source `ThiemannEllipticDensity` ef995f4345d3 checks (3) at all integer rows including the true ghost/boundary terms, exact reciprocal quartic, and original radial-volume differentiation. The elliptic periods, analytic continuation and Hilbert-space conclusions are analytic, not completely kernel-checked.
