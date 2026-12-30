[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The all-colour stationary and low-rotation area-shell law, including level diffusion

The positive-extent rotating formula is singular at η=0. One cannot get
the spin-zero horizon just by setting η=0 in its 1−e^(−2η) prefactor.
This note instead treats the actual SU(2)_k finite-level character
sum conditioned on the **individual puncture colours and their areas**.
The stationary/low-spin cases below concern the same physically marked
real-γ model as horizon-exact-rotating-rate.md; they do not assume each
puncture has spin 1/2 or fix the number of punctures.

Let b=B(0), p_a=(a+1)e^(−b A_a), μ=Σp_a A_a and
κ=Σp_a a(a+2)/(3μ)=B''(0). Fix δ>0, use K=k+2, A→∞.
When K/√(κA)→∞ and 0≤c≤C√A, the all-colour shell count is
```
 M_k([A−δ,A],c) ∼ e^(bA) (1−e^(−bδ))/(bμ)
    · √(2/π) (c+1)/(κ A)^(3/2) · exp(−(c+1)²/(2κ A)).
```
In particular the genuine fixed-spin shell (including vacuum) has
**−3/2 log A** plus a fixed normalization and log(c+1). For c∼y√A,
y>0, the logarithmic term is instead −log A; this gives the area
scale of the change, not just the separate zero and extensive limits.
The fixed physical shell contributes the same area-resolution factor as
at extensive spin, not an uncontrolled smoothing convention.

For K/√(κA) in a compact subset of (0,∞), write q=K/√(κA),
y=(c+1)/K, 0≤c≤k arbitrary. Then, uniformly over these endpoints,
```
 M_k([A−δ,A],c) ∼ e^(bA) (1−e^(−bδ))/(bμ)
       · (2π/K²) Σ_{r≥1} r exp(−π²r²/(2q²)) sin(πr y).
```
The series has strictly positive ratio to sin(π y) up to both edges
by its derivative-of-heat-kernel product below. It retains both walls:
a spin c at O(1) distance from the CS ceiling incurs the same extra
inverse square-root area order as a spin at O(1) distance from
vacuum. This is an all-colour, all-puncture statement, not the
standalone half-spin model. We do not claim uniformity to q=0,
extensive rotation c∼vA, or vanishing physical shell width.

## Typical real areas; exact handling of the internal charge parity

For an *ordered* colour sequence (a₁,...,a_n) its area is
S=Σ A_ai, and its product magnetic dimension is ∏(a_i+1).
Multiplying by e^(−bS) makes these colours independent with law p_a.
The original count is e^(bA) times the renewal sum over n in the
shell, weighted by e^(−b(A−S)) and the exact ratio
```
 R_k=(2/K) Σ_{r=1}^{K−1} sin θ_r sin((c+1)θ_r)
                       ∏ λ_ai(θ_r),
 θ_r=πr/K,   λ_a(θ)=(a+1)⁻¹ Σ_m exp(i mθ).
```
This is the original all-colour fusion character; equivalently it
follows by finite Fourier inversion of the arbitrary-colour
affine recursion in RotatingHorizonAllColorImages. The illegal
some-a>k words can be removed at a superpolynomial cost since
k≳√A and the one-letter tail is exponential. For a legal word 0≤R_k≤1
by injection into the magnetic words. In estimations unrestricted
words can simply be dropped before writing their finite character sum.

With probability outside O(A^−L) for every fixed L after summing
n≤A/A₁ in the shell, the following all hold: |n−A/μ|≤A^(2/3),
at least a fixed positive fraction of the colours are 1,
max_i a_i≤(log A)², and V_n=Σ a_i(a_i+2)/3 obeys
V_n/(κA)=1+o(1). The area and colour-1 assertions are elementary
exponential Chernoff bounds. Truncate a_i at log² A and use bounded
independent summand concentration at deviation n^(2/3) for the
polynomial a_i(a_i+2); its discarded mean is superpolynomially small.
Multiplication by the finite count of relevant n does not spoil these
bounds. Thus the bad contribution is negligible even against the
smallest retained O(A^−3/2) factor, not merely o(1).

On n-colour words the second endpoint θ≈π carries the sign
(−1)^(Σa_i+c). Wrong parity gives exactly zero. At a fixed narrow
area shell the renewal weights of the two total parities asymptotically
are equal: collect the epochs where Σa_i is even. They form an
ordinary renewal at returns of the parity chain to 0. The mean
return length is 2 (first step is even, or an odd step followed by
the first subsequent odd step); Wald gives mean physical return area
2μ. This area distribution is nonarithmetic: every single positive
even colour is a return, and their successive area spacings are
nonconstant with limit 2u; they cannot all belong to a single
discrete subgroup. By [Blackwell's positive nonlattice renewal
theorem](https://doi.org/10.1215/S0012-7094-48-01517-8), the
even renewal mass in each fixed interval of width ℓ tends to ℓ/(2μ).
The full renewal has limit ℓ/μ, so the odd mass has the same limit.
A partition of the shell then gives the e^(−b(A−S)) integral and
also deals with literal closed endpoints. This reasoning precedes
multiplication by the small angular prefactor: a raw unquantified
cancellation error between two order-A^−1/2 magnetic probabilities
would not suffice for the vacuum.

## True conditional character and both angular edges

For typical words, |λ_1(θ)|=|cos θ| and |λ_a|≤1 provide a uniform
Gaussian bound C exp(−c A dist(θ,{0,π})²). Near 0,
```
 ∏ λ_ai(θ) = exp(−V_n θ²/2 + O(n log⁸(A) θ⁴)).
```
The second moment is the exact average over m=−a,−a+2,...,a;
the fourth-order remainder follows either from its fourth moment or
|m|≤a. These expansions are uniform for θ≤L/√A for every fixed L,
with all factors positive there eventually. The opposite edge equals
the same product times its parity sign. Replace sin θ by θ,
V_n by κA, and extend L→∞ using the uniform Gaussian bound. For
K≫√A, the resulting fine mesh Riemann sum tends to the integral
of θ sin((c+1)θ) exp(−κA θ²/2); its half-line value is
√(π/2)(c+1)(κA)^−3/2 exp(−(c+1)²/(2κA)).
This statement is relative even at fixed c because
|sin((c+1)θ)|≤(c+1)θ; after dividing by (c+1)/√A the rescaled tests
extend continuously to c/√A=0. The bounded ratio C√A case cannot
suppress the leading exponential here. Averaging the two parity
branches as just proved contributes net factor 1, not 2.

If K∼q√(κA), retain the mesh instead of replacing it by an integral.
For y=(c+1)/K, sin((c+1)θ_r)=sin(πr y), and
|sin(πr y)|≤r sin(πy). This permits errors uniform *relative* to
sin(πy), including c=k and c=0. Put t=exp(−π²/(2q²)); the Jacobi
triple product gives
```
 [Σ_{r≥1} r t^(r²)sin(πr y)]/sin(πy)
 = θ₃(πy/2,t) Σ_{l≥1} t^(2l−1)/
                  (1+2t^(2l−1)cos(πy)+t^(4l−2)).
```
This is positive, continuous and uniformly bounded below on the
stated q range and 0≤y≤1, endpoints by continuity. It justifies
relative asymptotics at the walls instead of estimating an alternating
nearly cancelling image sum by its individual magnitudes.

Verification boundaries: the conditional expectation, parity renewal,
character normal limit and thermodynamic formulas are analytic. The
original finite affine character recursion is stock checked in
RotatingHorizonAllColorImages. The all-colour multiplet variance and
fourth-order input have separate finite stock coefficient checks.

RotatingHorizonTrueMagneticVariance stock Lean 4.37.1,
e2b4ef0297c6f78821850cd09548e1cafcb62f572e7adb80df1e4216456928fb,
checks the actual multiplet first/second/fourth moments and the complete
original magnetic-word sum for an arbitrary ordered list, not a posited
conditional variance.
