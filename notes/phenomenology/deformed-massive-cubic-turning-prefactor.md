[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original massive Ω-LQC degenerate cubic signature crossings: exact physical scalar/tensor Cauchy squeezing prefactor

Use the actual regular physical scalar and tensor charts established in deformed-massive-scalar-global-constraints.md (original Cailleteau et al. arXiv:1111.3535 scalar, Linsefors et al. arXiv:1212.2852 tensor). At an actual massive φdot=0, ρ=ρc/2 turn, Ω changes sign cubically; such background data were explicitly shown admissible in the preceding packet. Previous sharp prefactor proof for simple zeros used Airy functions. Here derive the higher-order connection constant and true whole canonical Wronskian, including mixed simple/cubic boundaries. This is the original regular mathematical Cauchy continuation, not an obligatory prescription through the elliptic band.

## 1. True physical equation and odd-order turning root

Both actual regular tensor dual u and scalar high-frequency y of the prior packet have the smooth normal form
```
U'' = [k² f(η)+g_k(η)] U,   f=−Ω,
```
where on each compact region g_k and its needed derivatives are uniformly bounded (in tensor case independent of k). Near either true sign-changing boundary use inward oriented time x: f>0 for x>0 within the Euclidean band, f<0 outside. At a generic massive or massless crossing f=x f1(x), f1(0)>0; at the actual massive simultaneous scalar turnaround/signature crossing f=x³ f1(x), f1(0)>0. The preceding proof showed these are the only allowed orders for nontrivial quadratic potential and regular crossings. Coefficients are analytic or sufficiently smooth from the true background ODE. No division by f or homogeneous momentum occurs in these physical normal forms.

For a turning order m=1 or 3 define a signed smooth Liouville coordinate ζ by
```
 ζ=sgn(x)[(m+2)/2 ∫_0^|x| √|f(±u)| du]^(2/(m+2)),
f(x)=(ζ')² ζ^m,
```
using the sign of x inside f. Since f=x^m f1(x) with f1 positive smooth, ζ=x times smooth positive factor and ζ'(0)>0; explicitly the fractional integral is |x|^(m+2)/2 times smooth integral of √f1(xv), so the power removes the singularity. With U=(ζ')^-1/2 w(ζ) the true equation is
```
w_ζζ=[k² ζ^m+ĝ_k(ζ)]w
```
where the regular transformed g and Schwarzian terms are uniformly bounded on a compact single-turning-point interval. A fixed turning-point displacement caused by g_k is not needed. Rescale ξ=k^(2/(m+2))ζ with physical WKB amplitude k^-1/(m+2). For each fixed ξ interval the actual local equation converges uniformly to
```
Y_ξξ=ξ^m Y
```
because its residual is k^-4/(m+2) ĝ_k. This is a true canonical near-turning equation, not arbitrary matching at a singular coordinate.

## 2. Exact model Bessel connection constant at odd turning order

Let a=(m+2)/2, ν=1/(m+2), θ=|ξ|^a/a. On the forbidden side ξ>0 choose
```
E(ξ)=√ξ I_(-ν)(θ),    O(ξ)=√ξ I_ν(θ),
```
and on allowed ξ<0 use
```
E(ξ)=√|ξ| J_(-ν)(θ),    O(ξ)=−√|ξ| J_ν(θ).
```
Substitution in the Bessel equations verifies Y''=ξ^m Y on both regions. Their small-θ expansions give the same finite positive constant for E on either side and O proportional to ξ with the same derivative. Thus E,O extend as the unique regular independent solutions across zero (matching value and derivative, ordinary smooth ODE). These are not guessed singular solutions.

Normalize both by C=√(2a/π). On the far allowed side their leading amplitudes, with fixed canonical WKB weight |ξ|^-m/4, are
```
E/C ~ |ξ|^-m/4 cos(θ−π/4+φ),
O/C ~ −|ξ|^-m/4 cos(θ−π/4−φ),
φ=πν/2=π/(2(m+2)).
```
On the far forbidden side both normalized real modes have the same growing amplitude (1/2) ξ^-m/4 e^θ, from the exact standard I asymptotic, with matching derivative asymptotics. The incoming standard unit-Wronskian positive-frequency vector has allowed amplitude 1/√2 times e^(i(θ−π/4)) (or its conjugate for reversed physical orientation). If it is A E/C+B O/C, eliminating the opposite plane phase gives B=A e^(-2iφ); the desired plane phase coefficient is i A e^-iφ sin(2φ). Thus |A|=1/(√2 sin(2φ)). The normalized forbidden growing coefficient has modulus
```
g_m= |(A+B)/2| = 1/[2√2 sinφ].
```
For m=1, φ=π/6, g_1=1/√2, recovering the ordinary Airy result. For the actual cubic root m=3, φ=π/10, the coefficient is significantly larger. Complex-conjugating the allowed vector does not change the growing modulus. The Bessel normalizations here have the standard real Wronskians and the true physical endpoint positive normalization; no phase choice alters the coefficient.

## 3. Controlled transfer of this local model constant to the exact physical source

For completeness the approximation can be proven by direct matched intervals, without assuming a higher-order uniform Airy formula. Fix large R and let ζ0=R k^-2/(m+2). In the allowed/forbidden regions outside |ζ|≤ζ0, use exact WKB reference frequency ω=k |ζ|^(m/2), amplitude A0=ω^-1/2 and integrated WKB phases from ζ0 or −ζ0. The residual of the model WKB reference amplitude, relative to the true equation, has bound |A0''/A0|+|ĝ_k| ≤C(ζ^-2+1). Its accumulated Green error is bounded by
```
∫_(ζ0)^(fixed edge) C(ζ^-2+1)/(k ζ^(m/2)) dζ
 ≤ C R^(-(m+2)/2) + o_k(1).
```
The first term follows exactly by integrating ζ^(-2−m/2). The second bounded-potential integral is O(k^-1) for m=1, and O(k^-4/5 R^-1/2) for m=3. The same bound holds on the allowed side.

On allowed side, the WKB sine/cosine Green representation has uniformly bounded normalized oscillatory transfer, and Volterra/Gronwall using this accumulated error gives the actual allowed amplitude and normalized derivative at −ζ0 with O(R^-a)+o_k(1) relative absolute error, modulo a unit phase. Standard physical endpoint positive quadratures are consistent with that mode up to o(1): tensor exact dual and scalar chart equivalence were already proved. On the inner interval |ξ|≤R, the rescaled true differential equation is a uniform lower-order perturbation of the regular exact model, so values and derivatives converge for fixed R. To match accurately as R→∞, use the *exact Bessel model basis*: its normalized allowed amplitude and derivative give a uniformly invertible coefficient matrix for large R, so the O(R^-a) error in normalized allowed data changes the model coefficients by O(R^-a), not an ill-conditioned inverse. On the forbidden model side at +R use the same coefficient match and the exact I asymptotic to identify the true growing branch coefficient g_m as R→∞ after k→∞.

Finally on ζ≥ζ0 write the exact solution by the growing/decaying WKB Green formula with v_±=A0 exp(±I), I=∫_(ζ0)^ζ ω. Their Wronskian is 2. In the weighted norm after dividing by the growing envelope v_+, the Volterra kernel times v_+(t) is bounded by C/ω(t) because v_-(ζ)/v_+(ζ) decreases, so the same residual integral gives relative error O(R^-a)+o_k(1) in amplitude and normalized derivative. The initial WKB data at +ζ0 have a nonzero known growing amplitude g_m in the model limit; their decaying part is exponentially subleading at any fixed interior point, and residual error on the growing amplitude is bounded by the matched normalized initial size (no exponentially ill-conditioned subtraction). Thus at a fixed Euclidean point the exact originally normalized mode from this endpoint has, modulo a unit phase,
```
U ~ g_m [k√f]^-1/2 exp(k∫_turn^η√f dη),
U' ~ ± k√f U,
```
where the derivative sign is the inward physical orientation. In returning from ζ to x, (ζ')^-1/2 times the local normalization k^-1/(m+2) is exactly the required physical WKB amplitude: k^(-1/2)|ζ|^-m/4(ζ')^-1/2=(k√|f|)^-1/2. No extra root-derivative power or arbitrary turning power of k survives. This proves the universal prefactor for the original source with either admitted odd turning order.

## 4. Genuine full physical scalar/tensor squeezing coefficient

Let m_-,m_+∈{1,3} be the actual orders of the left/right massive Ω zeros and S=∫_(η_-)^(η_+)√(-Ω)dη. Evolve the normalized standard positive-frequency mode from each Lorentzian endpoint (right one backwards) to a fixed interior point. Their growing derivatives have opposite physical signs. The exact conserved canonical Wronskian thus gives
```
|β_k| ~ 2 g_(m_-) g_(m_+) e^(kS)
      = [4 sin(π/(2(m_-+2))) sin(π/(2(m_++2)))]^-1 e^(kS).
```
Because each endpoint physical mode has canonical Wronskian i, the factor is the Bogoliubov squeezing coefficient itself, not only a transfer matrix norm. In scalar case the global δ-derived physical chart and the actual MS endpoint state have the same normalized leading phase, including the possible simultaneous u,Ω turn. This is also true for the true regular tensor dual chart. Exact |α|²−|β|²=1 gives canonical largest singular value ~2|β| as before.

Cases:
- two simple roots: prefactor 1, as prior massless Airy result;
- one true cubic and one simple: prefactor (1+√5)/2, since sin(π/10)=(√5−1)/4;
- if both actual roots cubic: prefactor ((1+√5)/2)^2.
The last is conditional on such a source trajectory; only the physical possibility of a cubic crossing was needed for the connection theorem and already shown. This sharpens the whole-transfer exponential beyond leading logarithm and exhibits the exact change from generic source turning order. No phase tuning of a standard endpoint positive-frequency mode removes the nonzero growth. As in the prior packets, ordinary continuum Cauchy field propagation through this actual Euclidean region is non-Fock and lacks finite-loss Sobolev bound even though each finite mode has smooth two-dimensional physical continuation.

## Scope

The actual massive Ω-signature degeneracy has a regular finite-mode constrained scalar propagation and a calculable cubic Bessel (rather than simple Airy) physical canonical squeezing coefficient. No claim that arbitrary Cauchy continuation is the physical law of microscopic LQG or that other elliptic boundary-value prescriptions are ruled out. The source huge-k effective regime is mathematical; no microscopic phenomenological extrapolation is inferred.

Lean boundary: DeformedMassiveCubicTurningPrefactor.lean checks finite connection coefficient/golden ratio and whole Wronskian cancellation identities. Smooth signed Liouville transformation, exact Bessel model matching, uniform WKB error and actual full physical Bogoliubov prefactor are analytic proofs.
