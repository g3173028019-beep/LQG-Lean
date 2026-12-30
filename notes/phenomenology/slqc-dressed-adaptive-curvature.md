[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Clock-adaptive dressed geometry: actual late-time derivatives, curvature and tensor mass

CP13 analytical continuation of slqc-dressed-adaptive-repair.md. Uses the actual formally verified Craig spectral row and sLQC moving log-volume probability results from project SolvableClockWDWSharpDetector, WDWRadiationTightness, WDWTravelingPackets and their exact physical completeness. This is a positive result for the explicitly new clock-adaptive bounded-cutoff candidate, not a claim that the original fixed cutoff solution or full Einstein equations follow. We prove the derivative control needed for physical curvature and tensor mass rather than inferring it from a leading power of the scale factor.

## True cross distribution of packets in the advancing log-volume frame

Let s=sqrt(12pi G) Delta phi>0, N=n+1, Y_s=log(4N)-s. Let f be a normalized physical smooth rapidly decaying positive-frequency spectral profile as used in the preceding packets, and write U_s for its exact quantum clock propagation (spectral phase exp(i s k_bg)). The actual moving-window theorem (SolvableClockWDWSharpDetector.sharp_window_limit) and tightness/mass (SolvableClockWDWRadiationTightness.core_tight,density_mass) prove, for every continuous bounded function G(Y),
```
< U_s f, G(Y_s) U_s f > -> int_R G(Y) |W_f(Y)|² dY,
W_f(Y)=waveEnvelope(backwardData f)(-Y).
```
This follows first for intervals, then bounded continuous test functions using compact tightness and uniform approximation on a finite compact interval. The same holds for every resolved input not necessarily normalized, with the correct norm-squared mass.

By applying polarization to f+z g with z=1,-1,i,-i, which are again resolved when f and g are, one obtains the cross version
```
< U_s f, G(Y_s) U_s g > -> int G(Y) conjugate(W_f(Y)) W_g(Y) dY.
```
Here G may be real or complex by linearity. This includes g=(i k_bg)^m f for every fixed m, because f is smooth rapidly decaying with the physical weighted norms and unweighted k-moment bounds finite. The continuum waveEnvelope in the actual future branch has exp(-iY k_bg), hence
```
W_{(i k)^m f}(Y)=(-∂_Y)^m W_f(Y).
```
This is valid in L² and as a smooth representative by Fourier integration; the actual Plancherel identity for the wave envelope is already in SolvableClockWDWConservedFlux. In particular W_f belongs to H^m for every finite m under the stated spectral hypotheses. Products of its derivatives through any fixed order needed below are L¹ by Cauchy-Schwarz.

## Derivative limits after moving the regulator with the clock

For a real or complex bounded smooth G(Y) with uniformly bounded derivatives to order m, define the actual evolving expectation a_G(s)=<U_s f,G(Y_s) U_s f>. The operator G(Y_s) is bounded and norm differentiable in s with derivatives (-1)^r G^(r)(Y_s) (one may choose one additional uniformly bounded derivative for elementary uniform difference-quotient control). The state is strongly differentiable as many times as required because k^m f is in its actual spectral Hilbert space. Differentiate a_G(s) by the ordinary product rule over the bra, the evolving cutoff and the ket, noting ∂_s U_s f=U_s(i k f). Each term has the cross weak limit just proved.

At first order the limiting integrand is
```
-G(Y)[conjugate(W_f') W_f + conjugate(W_f) W_f'] - G'(Y)|W_f|²
 = -∂_Y [G(Y)|W_f|²].
```
At second order the analogous full binomial sum is +∂_Y²[G |W_f|²]; at any fixed order m it is (-∂_Y)^m[G|W_f|²], because all three differentiated factors in the cross limit carry the same negative Y translation derivative. These functions and the lower derivatives are L¹ by the bounded G derivatives and H^m property. The integral of their total derivative is zero (use a smooth cutoff growing to one, or the vanishing boundary representative in W^{1,1}(R)). Therefore
```
lim_{s→infty} a_G^(m)(s)=0,    m≥1
```
for the actual evolving bounded expectation. This conclusion uses the joint physical cross distributions, not a formal derivative of a weak convergence assertion.

## Apply to the adaptive scale and lapse

The new regulator candidate chooses
```
A(s)=A_0 exp(s/3), A_0=a_* 4^-1/3 b, b>0,
F_s(a_N)=[1+e^(2Y_s/3)/b²]^-2,
F_s(a_N)a_N⁴/A(s)⁴=
  (e^(2Y_s/3)/b²)²/[1+e^(2Y_s/3)/b²]².
```
Both functions D_b(Y),J_b(Y) are smooth with bounded derivatives of every fixed order (rational functions of the exponential with finite positive-denominator limits; chain differentiation introduces no poles on Y real). Let d(s)=<D_b(Y_s)>, j(s)=<J_b(Y_s)>. As established in the prior packet they converge to strictly positive finite constants D,J. The new argument gives d',j',d'',j''→0.

Define a(s)=A(s)(j(s)/d(s))^(1/4). Then
```
a(s)~A_c exp(s/3),    A_c=A_0(J/D)^(1/4)>0,
a'/a=1/3+(j'/j-d'/d)/4 -> 1/3,
(a'/a)' ->0.
```
For the literal generalized lapse with adaptive cutoff N_s=C d(s) a³, or the alternative direct coefficient-normalized lapse N_s=C' a³, both have
```
N_s(s) ~ N_c exp(s),  N_s'/N_s -> 1,
N_c>0
```
with their respective constants. Thus the physical proper time tau(s)=int N_s ds tends to infinity and tau(s)~N_c exp(s), by squeezing the exponential integral. Its emergent scale factor satisfies a~const tau^(1/3) as before, but we now know the actual derivative behavior:
```
H=(1/a) da/dtau=(a'/a)/N_s,
tau H -> 1/3,
dH/dtau = [(a'/a)'-(a'/a)(N_s'/N_s)]/N_s²,
tau² dH/dtau -> -1/3.
```
The bounded positive expectations guarantee a positive regular asymptotic lapse and geometric scale; no positive unbounded LQC volume moment has been invoked.

For spatially flat FLRW, in our usual Riemann sign convention
```
R=6(dot H+2H²),
Kretschmann=12[(dot H+H²)²+H⁴].
```
Therefore
```
tau² R -> -2/3,
tau⁴ Kretschmann -> 20/27.
```
These are exactly the late flat stiff-fluid GR coefficients, not simply a power-growth comparison. Equivalently the orthonormal tidal coefficients have the corresponding classical leading behavior.

## Actual asymptotic tensor mass on the adaptive metric

Let eta be conformal time defined by d eta/d tau=1/a. Since a~A_t tau^(1/3) with A_t positive, integrate to obtain eta~3/(2 A_t) tau^(2/3). Its additive constant is immaterial at large eta. For conformal primes,
```
(a''/a)_eta = a²(dot H+2H²).
```
The preceding true derivative limits give
```
eta² (a''/a)_eta -> (9/4)(-1/3+2/9) = -1/4.
```
Thus the asymptotic canonical massless tensor mode equation mu''+[k_mode²-a''/a]mu=0 on this new adaptive dressed metric has precisely the same leading inverse-conformal-time-squared mass +1/(4 eta²) as the flat massless-scalar/stiff GR solution. It is not justified to assert the full finite-time scattering coefficients or next tail correction only from this leading coefficient; those require additional quantitative dynamical estimates.

## Scope and distinction from the original fixed cutoff

The physical state is exact in the chosen sLQC sector, the cutoff observables are bounded, and each derivative limit comes from the actual Hilbert clock and its cross spectral distributions. The *metric reconstruction* still uses the proposed new clock-adaptive prescription. The proof applies to a late-time expanding end for which the moving distribution is established; reflection yields a corresponding early contracting-end result with a suitable reflected regulator, but a smooth bounce interpolation and actual backreaction have not been derived. Agreeing with GR's asymptotic curvature and leading tensor mass is not an identification of a unique full metric or its full Einstein dynamics. The regulator's additional choice and the previously quantified fixed-cutoff failures remain physically relevant.
