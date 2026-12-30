[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Composing the actual circle slices selects a noncollapsing one-loop measure
The two curved four-dimensional vacua with exactly the same boundary
remain classically distinguishable at all fine resolutions. Their raw
edge-Lebesgue one-loop visibility dies exponentially. Is that washing
out forced by their physics, or is the product integration measure
accumulating an unwanted factor at every sphere-free circle slice?
The discrete action itself gives a distinct answer once a precise
composition requirement is imposed. There is no arbitrary choice of
one compensating constant per classical solution.

## The transfer generating functions are already in the original mesh
Within a circle step j denote the horizontal AB squares by a,a' and
the original slanted AB square by b. The complete genuine Regge cell
action may be written
 L_j(a,b,a') = U_j(a,b) + V_j(b,a').
Indeed a and a' never belong to a common 4-simplex or triangle,
while the action is a sum of A times individual simplex turns plus
fixed constant multiples of single-face areas. Split terms involving
only b however convenient; their sum cannot affect mixed derivatives.
This also proves the missing local Hessian entry for off-shell data,
not just linearization at the symmetric root. A consistent intrinsic
outer boundary term only adds functions of this same support. No
microscopic link has been integrated away by this splitting.

At the two actual saddles P=U_ab and Q=V_ba' are nonzero, as directly
verified for all fine circles in continuum-regge-killing-fine-determinant.md.
Thus each half-step is an honest local variational canonical map,
p_in=−U_a, p_out=U_b, composed with the corresponding V map. The
condition U_b+V_b=0 is precisely the original slanted link equation.
With the canonical configuration half-density transported without
gain or loss at leading order, the absolute integration weights per
half step are sqrt(|U_ab|), sqrt(|V_ba'|), times their common Fourier
normalization. This can be derived locally: an incoming wavepacket
A(a) exp(iΛ W(a)) has stationary condition W'+U_a=0.
The magnitude squared after the Gaussian integral is proportional to
|A|² |weight|²/|W''+U_aa|, whereas pushforward by the actual ray map
requires |A|² |da/db|=|A|² |U_ab|/|W''+U_aa|. Requiring these to
agree for every local input fixes the modulus, not a fitted relative
branch weight. The standard generating-function determinant is the
[Van Vleck construction](https://doi.org/10.1073/pnas.14.2.178).
Changing configuration coordinates redistributes endpoint density
factors, which cancel on a closed trace. Extra phases/principal
symbols, or using some other quantum measure without this transport
requirement, are not ruled out. The composed direction is SPATIAL,
not an assumption that the complete physical Lorentzian LQG time
evolution has been shown unitary.

For the exact closed product the stationary symbol thus contributes
|P_n Q_n|^(n/2) at either homogeneous orbit. Since the raw determinant
is 2(P_nQ_n)^n[T_n(1+m_n/t_n)−1], the exponential geometry-dependent
factor cancels EXACTLY at each n. In invariant form the remaining
absolute amplitude of each orbit, up to common normalization, is
 1/sqrt(|det(1−M_n)|).
The actual monodromy M_n is independently read by linearizing the
stationarity condition after eliminating b: a_(j+1)=2(1+m_n/t_n)a_j
−a_(j−1). Its determinant is one and its trace is 2T_n(1+m_n/t_n).
This calculation is a neighbourhood trace of all 2n nonlinear original
variables at large Λ, not a scalar ansatz for the Hessian.

## Observable result and limits of uniqueness
On the short-clock geometry the limiting circle monodromy is elliptic
with angular advance ≈0.7824612; on the long-clock geometry it is
hyperbolic with exponent ≈0.4912838. These are perturbations around a
spacelike circle, not temporal graviton growth rates. These numbers
are sqrt(|2c/t|) from the already enclosed original coefficients.
The finite square-root determinant ratio of the two monodromies is
 C∈(1.5368642,1.5368644). Their canonical-slice-normalized interference
visibility therefore tends to
  2C/(1+C²)=0.91426907… .
The original action difference remains nonzero; the relative Maslov
phase remains π/2, since choosing the nonvanishing half-step density
does not remove the one-clock index difference. The caustic retains
the same one-null-direction Airy exponent at fixed n.

Thus there are two concretely distinguishable quantizations of this
particular box at the stated semiclassical order. Raw independent
squared-edge density gives vanishing fine-circle visibility; the
actual variational *unit-symbol canonical composition* gives about
91.43%, with the same curved solutions and classical clock readings.
Neither is equivalent to a common boundary counterterm. The latter
is locally forced only by its stated half-density/composition
principle in this slicing; we have not proved it is selected by an
EPRL measure, makes every triangulation equivalent, or controls a
joint limit with ℏ fixed. For the distinct issue of general Regge
Pachner moves and measures see [Dittrich & Steinhaus, 1110.6866](https://arxiv.org/abs/1110.6866).
