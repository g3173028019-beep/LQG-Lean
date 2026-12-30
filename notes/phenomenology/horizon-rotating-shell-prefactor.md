[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact shell prefactor, logarithmic correction, and the affine-wall penalty at extensive spin

For the same all-colour marked real-γ SU(2)_k ensemble and pressure as
horizon-exact-rotating-rate.md, fix 0<v<1/u, let η=η_v, b=B(η),
μ=E_p[A_a], κ=B''(η)>0 and fix physical δ>0. Take A→∞, c≤k integers
with (c−vA)/√A→y∈R. Then the integer count in the **actual fixed
area shell**, not a magnetic generating-function coefficient, satisfies
```
 M_k([A−δ,A],c)
 = e^(bA−ηc) · e^(−y²/(2κ)) / [μ√(2πκ A)]
   · [(1−e^(−bδ))/b] · (1−e^(−2η))
   · (1−e^(−2η(k−c+1))) · (1+o(1)).
```
The last factor applies even for k=c and approaches one for k−c→∞.
It is separate from the ordinary SU(2) highest-weight factor
1−e^(−2η). At fixed angular ray c=vA+O(1) this fixes the rotating
**−½ log A** correction and the normalization, with no arbitrary
coarse-graining multiplier. It is not an approximation uniform to
v=0 or the capacity endpoint. At v=0 the ordinary highest-weight
cancellation changes order, so the formula cannot be continued by
simply substituting η=0. The broader thermodynamic rate on arbitrary
c/A→v schedules needs only the elementary block proof in the earlier
note. The local-limit step below uses an external mathematical theorem,
not a physics assumption or current full Lean proof.

## Genuine affine fusion images for every integrable colour list

For an ordered list of integrable colours, let W(j) count all its
ordinary magnetic words with displacement j. Write K=k+2 and periodize
over 2K. Its fusion-path multiplicity at final charge c is exactly
```
 Σ_{l∈Z} [W(c+2Kl)−W(c+2+2Kl)] .
```
There are finitely many nonzero images. This can be obtained directly
from the true finite fusion rule, not from the half-spin reflection
principle alone. For an even 2K-periodic magnetic count P, adding
colour a replaces P(j) by the sum of P(j−a+2i), i=0,...,a. The
difference between the new c and c+2 entries telescopes to
P(c−a)−P(c+a+2). On the channel side, the allowed previous heights run
from L=|c−a| to U=min(c+a,2k−c−a) in steps 2. Their differences
P(h)−P(h+2) sum to P(L)−P(U+2), the very same expression: use parity
reflection at the lower edge or P(2k−c−a+2)=P(c+a+2) at the upper.
The vacuum periodic delta initializes this recursion. The image
identity therefore extends linearly to all lists whose areas lie in the
window. The positive upper-bound tilt alone cannot capture these two
nontrivial multiplicative factors.

## Bivariate area–charge renewal on one positive tilt

Under the true normalized tilt p_am=exp(−b A_a+ηm) consider i.i.d.
(S,Z) increments (A_a,m). Their exponential moments exist in a
neighborhood of zero, mean is (μ,vμ), and covariance matrix Σ is
positive definite (magnetic variation at one colour, distinct areas at
different colours). They are strictly aperiodic on R×Z in the mixed
lattice/nonlattice sense. If a Fourier character has modulus one on
the increment law, equal-colour magnetic labels force its angular
frequency t∈πZ. For representatives m=a it then requires
ξ(A_(a+1)−A_a)+t∈2πZ for every a. Successive areas increase by
unequal amounts tending to u (strict concavity of √((a+1)²−1)).
Discreteness forces ξ=0, then t=0 mod 2π. In particular no extra
factor of 2 from a half-spin parity sublattice is allowed.

Use the Gaussian case of the [mixed bivariate local limit theorem,
R. A. Doney (1991)](https://doi.org/10.1016/0047-259X(91)90093-H).
For fixed positive interval width ℓ, the probability of
(S_n∈[x,x+ℓ), Z_n=j) is the centered bivariate Gaussian at
(x−nμ,j−nvμ)/√n, times ℓ/n, with absolute error o(1/n) uniform in
x,j. The Gaussian density has normalization 1/(2π√detΣ).
The actual magnetic count at displacement j is e^(bA−ηj) times
the renewal probability in the shell, weighted by e^(−b(A−S_n)).
Sum over n. The local bound is O(1/n) uniformly. For
A/(2μ)≤n≤2A/μ and |nμ−A|>L√A, split the walk in two almost equal
halves. At least one half must deviate in area by ≥(|nμ−A|−δ)/2.
Condition on that half; its probability has the exponential Chernoff
bound C exp(−c(nμ−A)²/n), and the other half has translated
area–charge probability at most C/n. Summing gives at most
o_L(1)/√A uniformly in j. For the remaining n outside those
proportional cutoffs standard one-dimensional exponential bounds are
exponentially small; no n>A/A₁ contributes. Thus no unjustified
summation of uniform o(1/n) errors over O(A) steps is made.

On the central n=A/μ+t√A the Riemann integral of the bivariate normal
along the drift direction leaves the Gaussian for Z−vS, whose variance
per puncture equals μκ. Hence for (j−vA)/√A→y the result is
```
 e^(bA−ηj) · e^(−y²/(2κ)) / [μ√(2πκ A)] · (1−e^(−bδ))/b.
```
The last factor integrates the actual e^(−b(A−S_n)) weight rather
than replacing it by δ. Partition the fixed shell into intervals,
apply the local limit, then refine. Single endpoints are o(1/√A) in
the renewal probability, by bounding them in arbitrarily short
fixed intervals, so literal closed windows have the same constant.
Uniformly for arbitrary j≥0 the magnetic count is at most
C exp(bA−ηj)/√A. Lowering the large alphabet to a≤k costs exponentially
little in this comparison: n≤A/A₁ and the tilted one-letter tail is
O(poly(k)exp(−εk)), while k≥c∼vA. A union bound followed by the
finite sum over n suffices.

## Both images, not just the one positive saddle

The l=0 pair contributes (1−exp(−2η)) times the central magnetic
count. By symmetry W(j)=W(−j), the l=−1 pair is the *negative*
of the same difference starting at c+2(k−c+1). For k−c bounded its
ratio to the main difference tends to exp(−2η(k−c+1)); for k−c→∞
the uniform translated-window bound makes it negligible independently
of its rate of divergence. Both assertions combine by subsequences
if k−c oscillates. All other images have |j|≥c+εA eventually and are
exponentially smaller, with only O(1) images possible since total
magnetic displacement cannot exceed A/u. This proves the displayed
positive shell prefactor, including at the exact CS ceiling.

Stock Lean 4.37.1, RotatingHorizonAllColorImages, SHA256
97ebacf79d6bdaf65c0b8144a564f6bd93379fb014032c2b2e697d38e2d48b19:
the actual magnetic periodized vacuum, its symmetry, all-colour
convolution, lower/upper edge cancellation, and every finite fusion
row from that vacuum. The Doney limit and renewal asymptotic are not
claimed to be kernel-checked.
