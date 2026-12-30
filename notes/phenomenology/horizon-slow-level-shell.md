[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Slow or fixed Chern–Simons level: absolute all-colour shell prefactor

Complement to horizon-neutral-diffusion-shell.md. Fix δ>0, k≥2,
K=k+2, c an arbitrary integrable final marked charge. As A→∞ and
K/√A→0 (including every fixed integer level k≥2),
```
 M_k([A−δ,A],c)
 ∼ e^(b_k A) (1−e^(−b_kδ))/(b_k μ_k)
       · (2/K) sin(π/K) sin((c+1)π/K).
```
Here d_(a,k)=sin((a+1)π/K)/sin(π/K) are the genuine positive quantum
dimensions for 1≤a≤k, Σ d_(a,k) exp(−b_k A_a)=1, and μ_k is mean
area in these normalized one-letter weights. This is a **relative**
asymptotic uniform in c and valid for arbitrary slow schedules, unlike
replacing all quantum dimensions by a+1. At fixed level there is no
logarithmic A factor and the window normalization is now determined
(not just bounded above/below). At subdiffusive growing levels the
eigenphase prefactor can itself scale like K⁻³ near a wall and K⁻² in
the interior. The level-one lattice is deliberately excluded: with a
single colour the area readouts are arithmetic and arbitrary-width
shells can stay empty.

## Genuine principal-character dominance on typical words

Use the actual probability p_(k,a)=d_(a,k)e^(−b_k A_a) on colours.
The exponents stay uniformly separated from zero by b_k≥
log(√2)/A₁ from d_(1,k)≥√2; they are bounded above by b=B(0) since
d_(a,k)≤a+1. Thus colour tails are uniformly exponential and probability
of colour 1 stays bounded away from zero. For any colour a the absolute
ratio of its r-th fusion eigenvalue to d_(a,k) is at most one,
by the nonnegative fusion matrix with positive Perron eigenvector
(verified also by the earlier HorizonColoredPartition). On words with
a positive fraction of colour 1 among O(A) letters, set r̃=min(r,K−r).
The ratio product has modulus at most
```
 exp(−c₀ A(r̃²−1)/K²).
```
Indeed for θ≤π/2, (log cos θ)'=−tan θ≤−θ; use
χ₁(θ)=2 cos θ. If θ=π/2 a colour-1 factor is exactly zero. The
sine weights of the r̃ mode relative to r=1 are bounded by r̃²
using |sin(rx)|≤r sin x for x∈[0,π]. All interior modes thus
contribute relative
O(Σ_{r≥2}r² exp(−c₀A(r²−1)/K²))=o(1), uniformly at c=0,k.
The symmetric r=K−1 mode gives the parity sign exactly. Atypical
words with n not proportional to A or too few colour-1 steps have
exponentially small total tilted mass in the shell; before selecting
them the character formula has absolute bound C per word since all
normalized character ratios ≤1. This is negligible against the
minimal O(K⁻³) principal factor. The even and odd total-colour
renewal masses each tend locally to half the total as shown below.
This proves the formula with the correct factor 2/K and resolution.

## Uniform renewal for the triangular sequence (not a hidden fixed-k assumption)

For k fixed, nonlattice renewal applies: Q_1=u√3 and Q_2=u√8 are
incommensurate. For the even-parity return increments, one colour-2
return and the two colour-1 return yield incommensurate Q_2,2Q_1.
As before the mean even return area is 2μ_k, and total mean is μ_k.
For k→∞, dominated convergence in the defining pressure gives b_k→b,
p_k→p in total variation and μ_k→μ with uniform exponential tails.
Indeed d_(a,k)→a+1 at each a; the stated uniform lower bound on b_k
dominates the pressure and its moments at a subsequential limit.
The even-return laws converge in total variation too (the number of
successive punctures before parity return has uniformly geometric
tail). Their area has a uniform exponential moment by summing the
geometric excursion after a small common exponential tilt.

For completeness the needed renewal limit is uniform along each such
triangular sequence; a fixed-distribution renewal theorem alone would
not justify it. For either total or even-return increments ν_k write
U_k=Σ ν_k^{*n}. Each path advances by at least A₁, hence every U_k
charges an interval of length L by at most 1+L/A₁. Along any A_j→∞
the translates U_(k_j)(A_j+·) have vaguely convergent subsequences.
For k_j→∞ (or eventually fixed k) denote the limiting increment
law by ν. The renewal equation and uniform exponential tails imply
that every translated limit Λ satisfies Λ=ν*Λ. As a translation-bounded
measure Λ is tempered. The Fourier transform of ν is smooth, and
nonarithmeticity of its support implies `1−ν̂(t)=0` only for t=0.
Thus Λ̂ is supported at zero; the point-supported tempered-distribution
theorem implies Λ is a polynomial density, constant by translation
boundedness. The constant is pinned without relying on an asymptotic
of U_k itself: precisely one renewal epoch straddles A_j, whence
```
  1=∫_{s≤A_j} ν_(k_j)((A_j−s,∞)) U_(k_j)(ds).
```
Uniform tails and the local bounds allow a fixed distance cutoff;
total-variation convergence of increment laws and the now atomless
Lebesgue limit permit passage at the countably many discontinuities
of the tail. Removing the cutoff gives 1=const · Eν(area).
This determines every subsequential limit. Apply to both renewals;
the odd one is their difference. Partitioning the fixed shell yields
the displayed e^(−b_k(A−S)) factor with μ_k. The same argument also
proves the closed-endpoint interpretation.

## Size of the finite-level pressure gap

The analytic pressure B(η) from horizon-exact-rotating-rate.md near
η=0 has B''(0)=κ>0. The identity
d_(a,k)=Σ_m exp(iπm/K) relates b_k to B(iπ/K), up to O(exp(−c k))
from dropping a>k. The absolute high-colour tail is exponentially
small uniformly near b, and the real derivative of the positive
finite pressure in b is bounded away from zero. Thus, for growing k,
```
 b_k=b−κπ²/(2K²)+B⁽⁴⁾(0)π⁴/(24K⁴)+O(K⁻⁶),
 B⁽⁴⁾(0)= [E m⁴−6κ E(A_a m²)+3κ² E(A_a²)]/μ .
```
Expectations here include actual uniform m within each colour at the
zero tilt. In dimensionless area units u=1 one finds μ≈2.92053,
κ≈1.23183, B⁽⁴⁾(0)≈−6.73491 (illustrations, not exact decimals).
Replacing b_k by only b−κπ²/(2K²) in the *count* fails in general
when A/K⁴ is not negligible. Retaining the actual b_k gives the
uniform formula above. This supplies the fixed-k, slow-k, diffusion,
and classical-side neutral regimes with distinct physical hierarchies;
it is not a claim about arbitrary nonintegrable boundary labels.

Scope: the finite original characters and all-colour squared/fourth
moments are kernel-checked in the cited nearby modules. The renewal
compactness, complex pressure and limiting shell law are analytic.
