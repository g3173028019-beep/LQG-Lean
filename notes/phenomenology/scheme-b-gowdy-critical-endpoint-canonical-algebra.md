[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact critical small-θ-triad endpoint algebra of the genuine coupled scheme-B physical clock

Use the actual all-mode logarithmic-triad clock of the proven full original scheme-B continuum channel (scheme-b-gowdy-coupled-mode-bessel.md). It has exact critical Bessel order zero fixed by source constants, actual positive outgoing Fock vacuum at large θ triad, no nonzero Fock-vector limit at τ=e^(2r)→0, and sharply quantified divergent free occupation and energy. Here construct a positive **endpoint canonical field algebra and its state** by extracting the true two coefficients of the critical radial equation. The construction preserves the original zero-translation-momentum symmetry and gives all-mode Weyl convergence on an explicit test space, without assuming a regular bare Fock limit or finite total energy. It is a physical clock endpoint construction in the established genuine continuum channel, not a new continuation of the full discrete constraint beyond a singular triad.

## 1. Actual endpoint canonical coordinates for every original mode

Fix the S<0 physical transverse fibre (opposite orientation follows by conjugation with consistently reversed momentum/time orientation). Each of the two real canonical oscillators of a true pair ±m, m≥1, obeys the original critical normalized equation for x=k_m τ, k_m=a m/2:
```
q_x=p,  p_x=−(1+1/(4x²))q .
```
The actual outgoing positive mode was proved to be u(x)=c0√x H_0^(2)(x), c0=√π e^(−iπ/4)/2, with Wronskian Im(conj(u)u_x)=−1/2. In its outgoing Fock representation write q=u a+conj(u)a†, p=u_x a+conj(u_x)a† for each real oscillator.

For every finite x>0 define two actual real linear readouts
```
B_x=√x p−q/(2√x),
A_x=q/√x−(log x) B_x.
```
As a linear transformation of q,p its determinant is exactly one:
```
A_x=[(1+(log x)/2)/√x]q−√x log x p,
B_x=−q/(2√x)+√x p .
```
The actual commutator is [A_x,B_x]=i, and the inverse q=√x(A_x+log x B_x) and corresponding p exactly reconstruct the two finite-x quadratures. Thus this is a canonical finite-scale detector transformation, not a loss of the squeezed conjugate variable. It is chosen to read the constant and log coefficients of the actual Bessel equation at its critical zero, including the original mode scaling x=k_m τ. The transformation depends on m, so it is not asserted to be an ordinary local position multiplication in the angular field.

Put L0=γ_E−log 2. The exact small-x expansion of the critical Hankel mode with differentiated error gives its coefficients in these readouts:
```
b(x)=√x u_x−u/(2√x)=c0 x (H_0^(2))'(x)
       → b=−(2i/π)c0,
a(x)=u/√x−log x b(x)
       → a0=c0[1−(2i/π)L0].
```
The asymptotic errors are O(x²(1+|log x|)) in b(x) and O(x²(1+|log x|)²) in a(x). This follows from the actual small Bessel expansions; no separate unknown oscillation-phase normalization appears. In particular Im(conj(a0)b)=−1/2, as required by the actual canonical transformation. For large x, |u|+|u_x|≤C by the actual differentiable Hankel expansion, hence |a(x)|+|b(x)|≤C√x(1+log x) for x≥1, and both are bounded for 0<x≤1.

## 2. Strong all-mode canonical Weyl limit, not just individual variance

For each original pair m and its two real oscillators j=1,2, choose real test sequences f_(m,j),g_(m,j) with
```
∑_(m,j) (1+m)[1+log(2+m)]² (|f_(m,j)|²+|g_(m,j)|²)<∞ .
```
This is a dense natural space of sufficiently regular angular smearing, including every finite set of modes. At finite τ the actual detector is the field ∑(f A_(k_mτ)+g B_(k_mτ)), a Segal field with one-particle complex coefficients f a(k_mτ)+g b(k_mτ) in the true outgoing Fock representation. It is well-defined there: for any fixed τ0>0 and 0<τ≤τ0 the above mode bounds give a single dominating C√(1+m)[1+log(2+m)], with C allowed to depend on the fixed physical a,τ0. The exact canonical commutator of any two such smeared fields is the usual sum i∑(f g'−g f') since the transformation is symplectic mode by mode. No unproved all-mode operator product is made.

For each m the actual coefficients converge to (a0,b); dominated convergence in one-particle ℓ² yields
```
|| {f a(k_mτ)+g b(k_mτ)}_(m,j) − {f a0+g b}_(m,j) ||_ell² →0.
```
By strong continuity of the true regular Fock Weyl representation, the exponentials of the smeared endpoint readouts converge **strongly** as τ→0. This holds for every finite sequence of finite products of these bounded Weyl observables as well. The resulting positive state on the abstract endpoint Weyl algebra has exact characteristic function
```
ω_end(W(f,g))= exp[−(1/2) ∑_(m,j) |f_(m,j)a0+g_(m,j)b|²] .
```
Because the limiting coefficients are mode-independent finite constants, this defines a positive regular quasifree state also on the full ordinary ℓ² real endpoint smearing space, extending the dense test-space limit by its continuous covariance. It is a genuine all-original-mode endpoint state of the chosen canonical observables, not a collection of unrelated single-mode expectations. At no stage is a norm limit of the original bare squeezed vacuum claimed; the observables themselves have been canonically renormalized to extract the endpoint data.

The original translation constraint rotates the two real oscillators Q,P of each ±m pair by the same appropriate angle, with their canonical momenta rotating along with them. (The canonical variables used here are the two commuting positions of the true pair and their conjugate momenta defined in the earlier clock packet.) The transformation from q,p to A,B is identical on the two real oscillators of each pair, hence covariant with this original group action. The outgoing state and endpoint covariance are invariant. Individual field Weyl operators need not preserve the zero total momentum sector; to obtain actual physical bounded observables, average them over the original compact translation group. These averaged Weyl observables preserve the balanced sector. Strong convergence of the actual unaveraged Weyl operators proved above, boundedness by one and dominated convergence of their actions on vectors imply the same strong limit for the group-averaged physical observables and their finite products. Restricting the positive endpoint state to this genuine invariant observable algebra therefore gives a positive physical endpoint state in the original translation sector, without introducing nonphysical polarization excitations as observables.

## 3. Exact endpoint covariance and inequivalence to bare endpoint Fock

For a single real oscillator the actual limiting symmetrized covariance in A,B is explicitly
```
V_end = [[π/4 + L0²/π, L0/π],
         [L0/π,          1/π]],
det V_end=1/4 .
```
This follows by the displayed a0,b: |b|²=1/π, |a0|²=π/4+L0²/π, Re(conj(a0)b)=L0/π. Thus the endpoint Gaussian is pure with precisely the actual Heisenberg normalization, identical on the two real oscillators of each m, not a degenerate classical random limit. Its B-observable has finite nonzero variance and canonically conjugate A is retained. In particular the original power-log divergent p alone was not a complete diagnostic of the physical endpoint data.

Compare the abstract endpoint representation which would treat the bare (A,B) oscillator coordinates as ordinary unsqueezed free modes on every m. Its conventional vacuum covariance is I/2. The exact V_end is different (already the B variance 1/π differs from 1/2) for every m. Thus the endpoint state cannot be a normal density operator in that bare all-mode Fock representation. An elementary proof survives restriction to the original invariant pair observables: for one real pure Gaussian oscillator the ordinary mode vacuum probability is 1/√det(V_end+I/2). Since det V_end=1/4 and V_end≠I/2, its trace exceeds 1, so this probability is strictly below one. For the two real oscillators of each actual pair the endpoint probability of its standard pair vacuum is 1/det(V_end+I/2)<1, independent of m. This pair projection is invariant under the original mode rotation and is an allowed physical observable. By contrast any normal state in the original (also balanced) bare Fock has probability of every sufficiently high pair vacuum tending to one, because the corresponding bounded projections converge strongly to identity on finite-mode finite-particle vectors and hence on all Fock. Contradiction. Equivalently the constant nonzero squeeze across infinitely many pairs is not a Hilbert–Schmidt transformation. The limiting endpoint Weyl state above is perfectly regular on its own positive representation, but inequivalent in this sense.

## 4. Actual source preparation and interpretation

All finite-τ equations and the outgoing-state mode representation are exactly those of the previously constructed coupled log-triad clock, with a fixed physical transverse fibre. At each fixed positive τ the earlier original discrete spectral-filtered preparations recover the genuine reference physical state in bounded Fock readouts on finite r windows. In particular for any finite collection of the bounded averaged Weyl detectors with numerical τ and fixed transverse parameter, one can use a sufficiently narrow transverse reference packet and the continuity of the true finite-mode covariance, and then the established genuine source preparation and local spectral convergence. Taking these ordered physical readout limits followed by τ→0 yields the endpoint correlation values just described. For general test sequences use their one-particle truncation/dense limit in the established reference representation. No uniform-in-τ original geometric continuum comparison has been assumed, and no fixed original normalizable discrete state is claimed to realize this endpoint.

This constructs well-defined canonical endpoint physical data even though the bare free occupation, energy and Fock-vector normality fail there. It does not provide a selected continuation beyond τ=0, remove the singularity, or assert that the full θ-changing original discrete theory selects this particular endpoint algebra. The physical result is on the actual previously derived all-coupled continuum channel and its indicated prepared limits. Lean checks exact finite canonical determinant/inversion and covariance normalization; actual Bessel asymptotic coefficients, all-mode dominated continuity, physical group restriction and nonnormality proof are analytical.
