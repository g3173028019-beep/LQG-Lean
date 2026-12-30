[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual matter density in the original mLQC-I model: sharp cap, sign and asymptotics

**Ordering matters.** Use the actual Eq. (69) of [Assanioussi, Dapor,
Liegener and Pawłowski, 1906.05315v1, §IV](https://arxiv.org/html/1906.05315v1):
one half of V⁻¹ Θβ V⁻¹ on the gravitational tape, compressed *externally*
to the physical positive-gravity sector Πβ at a fixed scalar time as
in their Eqs. (66,67). Here Θβ in the middle is the full separated
self-adjoint extension of Eq. (24); it has both spectral signs as the
authors explicitly note. Replacing that middle factor by its positive
part, or projecting between each pair of factors, defines a **different**
ordering with nonnegative form. No claim about a sign-indefinite
classical massless scalar, their selected large-momentum numerical
trajectories, a fixed measured value of γ, or full LQG follows.

## Exact finite and infinite lattice factorization

Put g=γ², A=1+g, c=g/A, Q=1/A. N|4n⟩=n|4n⟩, H=Θβ/(12πG),
D=N⁻¹ H N⁻¹. With V=4αN, α=2πγG√Δ in ℏ=1 units, ρ/ρ_c=D/4.
For complex geometric f let h_n=f_n/√n and h₀=0, so its norm is
Σ n|h_n|². In this weighted space set (Ch)_n=(h_(n-1)+h_(n+1))/2.
The genuine, initially finite tape quadratic form is
```
 ⟨D⟩ = (1−3g)/2 Σ n|h_n|²
      +g Σ(2n+1) Re(conj(h_n)h_(n+1))
      −(A/2) Σ(n+1) Re(conj(h_n)h_(n+2))
    = Q‖h‖²_n − A‖(C−cI)h‖²_n .
```
Expand the square and shift exactly; the missing link at n=0 has zero
weight. In particular one retains the final centered row just beyond
the support of a truncated vector. The coefficients arise from the
original lapse-sandwiched five-term stencil, not just the effective
symbol. C is a contraction: Jensen on the two neighbors followed by
reindexing gives Σ n|(Ch)_n|²≤Σ n|h_n|². This proves bounded extension
of the sandwiched form to every original tape. On its natural operator
domain the product agrees weakly with this bounded closure by testing
against finite tape vectors and using symmetry of Θβ. Thus at each β
the bounded kinematic operator has the same stencil; the physical
compression Πβ D Πβ does depend on β.

The bound −4g I≤D≤QI is sharp on the full tape. The plane-wave
symbol at large n is d(θ)=sin²θ−g(1−cosθ)²
=Q−A(cosθ−c)²=4x(1−Ax), x=sin²(θ/2).
For the lower bound use Q−A(1+c)²=−4g; the full interval is essential
spectrum by escaping wave packets. The upper edge cannot be an eigenvalue:
Ch=ch with h₀=0 would force h_n proportional to sin(n arccos c),
not square summable with weight n unless identically zero.

**Sharp on the actual positive physical Hilbert space, not just the
uncompressed tape.** Take unit box waves e^(inθ) at n∈[M,M+w],
w→∞, w/M→0. D−d(θ) on these vectors tends to zero: the finitely
many edge errors are O(w^(-1/2)), interior coefficients tend uniformly
to the symbol. (H/M²−d(θ)) on these same finite vectors tends to zero
as well; replacing n/M by 1 costs O(w/M+1/M) on the bandwidth-two
neighborhood. If d(θ)>0 the negative spectral projection of this packet
has norm ≤‖(H/M²−d(θ))f‖/d(θ) by the spectral theorem for the actual
extension. Thus positive projected packets are still normalized up to
o(1), weakly null and approximate the SAME d(θ) for ΠβDΠβ. Every
d∈(0,Q] belongs to its essential spectrum and so does zero by closure.
Hence the supremal positive-sector density at every scalar time is
precisely ρ_c/[4(1+γ²)], approached but not attained; it was not a
priori legitimate simply to carry the effective maximum over. This does
not assert that [0,Q] is the full spectrum of the physical compression.

## Explicit negative physical expectation, without a negative frequency

Set γ=1 and β=π/2. Prepare f=Π⁺e₁ from the unit symmetric |ν|=4 ket;
‖f‖²=3/4. Use the [all-label normalized spectral projection](tr-volume-moment-spectrum.md)
and [independent full mixed closure](tr-mixed-plancherel.md). The
negative first column has generator (1−z)/[t(1+z+t)²], t=√(1+z²),
with coefficients √n(Π⁻e₁)_n at z^(n−1). Its denominator through
cubic order is 4+4z+5z²+3z³; hence the actual *positive* initial
h₁,h₂,h₃,h₄ are 3/4, 1/4, −1/16, −1/16. Now c=Q=1/2 and
A=2. Discard all but three nonnegative losses in the factorization:
```
 Σ_{n≤3} n |(C−I/2)h_n|²
    = (−1/4)² + 2(7/32)² + 3(1/8)² = 105/512.
 ⟨f,Df⟩/‖f‖² ≤ (3/8−2·105/512)/(3/4) = −3/64 < 0 .
```
No truncated eigenspectrum or approximate norm enters this strict sign.

In fact the **complete value is exact**. Write u_j=(-1)^j binom(2j,j)/4^j,
x_j=u_(j−1)/(4j) for j≥1. Rationalizing the negative first column gives
```
 (1−z)/[t(1+z+t)²] = [−1+z²+(1−z³)/t]/(2z²).
```
Consequently h_(2j−1)=h_(2j)=x_j, apart from h₁=x₁+1/2.
The whole norm already gives Σ(4j−1)|x_j|²=3/4−1/2=1/4. For j≥2
twice the odd-row loss is x_(j−1), and twice the even-row loss is
x_(j+1); the first two losses are −1/4 and 7/32 as above. Summing
the positive terms and reindexing removes just 2|x₂|² from the tail
weight: at j=1 the coefficient is 3, at 2 it is 5, thereafter 4j−1.
Thus
```
 4 ‖(C−I/2)h‖²_n = 4 (1/16+2·49/1024) + 1/4−2/256 = 7/8.
 ⟨D⟩_(f/‖f‖) = (3/8−2·7/32)/(3/4) = −1/12,
 ⟨ρ⟩_(f/‖f‖) / ρ_c = −1/48 .
```
The expected density is −1/6 of the positive critical bound for this
γ. A physical observable with lower bound −4g in D units therefore
has probability ≥1/48 for a negative spectral outcome on this state;
this is a lower bound, **not** the exact outcome distribution.
The state lies wholly in the positive dk sector. The inverse volume
can take that state outside the sector before the signed Θβ acts; this
is the origin of the sign. The same state interpreted with middle Θ₊
cannot be used to infer a negative expectation for that different choice.

## What a general state does at late scalar clock

For every positive physical f, both the signed density and the
Eq. (70) Hubble rate tend strongly to zero on U_τ f as τ→±∞.
To see this, first take smooth compact positive spectral amplitude. The
[original-volume strong scattering](tr-physical-volume-scattering.md)
gives two WDW waves n^(-1/2)B(±log(4n/γ)−τ) up to an ℓ² error
vanishing at large |τ|. A one-cell shift makes an O(n^(-3/2)) change
uniformly in τ since B,B' are bounded. The tail square sum tends to
zero with cutoff, and on each finite window each wave and the exact
packet vanish by the Fourier Riemann–Lebesgue lemma. Therefore every
fixed lattice shift minus identity on the evolving tape tends to zero
in norm (the boundary shift at 1 costs only a vanishing finite-site
term). Replacing the finite-band density coefficients by their limits
is compact and also vanishes on the weakly escaping packet. The constant
coefficient sum is d(0)=0; for the Hubble commutator i[N,D] it is,
up to sign, d'(0)=0. Both bounded observables thus vanish in norm, and
compression to Πβ only decreases the norm. Density and isometry extend
to all positive spectral states. In particular the probability of any
fixed nonzero-size excursion in either bounded observable tends to zero
at both scalar-time ends. No claim about positive mean volume, a universal
number of bounces, or a cosmic-time measurement is needed.

**Verification boundary.** ThiemannActualDensity c2a27542b99f
(Lean 4.37.1, stock): starting from actual reduced five-term coefficients,
telescoping square form at both edges, arbitrary real-component tape,
symbol, calibrated negative first-column jet and strict three-site bound.
Infinite Hilbert extension, spectral projection, weak-Weyl argument and
WDW late-time limit remain analytic. The tail summation is justified by
the positive convergent norm sum above, not a numerical extrapolation.

### Source and domain audit (the printed PDF and generated HTML have different numbering)
* [Original arXiv:1906.05315v1 PDF, p.16, §IV.B (ii), Eq. **(67)**](https://arxiv.org/pdf/1906.05315v1#page=16) vs HTML §IV.2 Eq. **(69)**.
  Both show signed Θβ, not |Θβ| or its positive part. Original PDF
  pp.15–16 Eqs. (64,65) give the matrix element of the whole chosen
  gravitational kinematic observable L on physical vectors. The positive
  subspace is distinguished from the full extension in §III.B (note 6).
  §VI.B, p.28 says their chosen semiclassical expectations were evaluated
  in volume representation via these kinematic actions. The PAPER does
  not present our state or assert this sign result. PDF pp.3–4 fixes
  α=2πGℏγ√Δ and V|v⟩=α|v| |v⟩ (5). ρ_c here is the *standard*
  zero-Λ LQC critical density, not the smaller TR cap.
* **The witness is in the domain of the literal operator product as
  well as its bounded closure.** On the folded tape let u=N⁻¹f.
  The explicit paired coefficients above give u_n=O(n⁻²).
  Up to a relative O(1/n) correction its real carrier has period four
  with pattern (++--): neighboring ±1 terms cancel in their sum and
  the ±2 sum is −2u_n+O(n⁻³). This follows directly from
  x_(j+1)/x_j=−(2j−1)/(2(j+1)) and the √n normalization.
  At γ=1 the three leading stencil coefficients of H/n² for the
  center, ±1, ±2 are −1,+1,−1/2; all corrections are O(1/n).
  The O(n⁻²) leading oscillation cancels exactly, so the formal
  vector H u is O(1/n) and belongs to ℓ². To establish the extension
  boundary condition rather than merely a maximal-domain estimate,
  multiply u by cutoffs that equal one up to n=M, vanish above 2M,
  and have nearest-neighbor differences O(1/M). On their transition
  layers the bandwidth-two commutator is O(n²·n⁻²/M)=O(1/M)
  per site, hence O(M⁻¹ᐟ²) in norm. The finite tapes converge to u
  in graph norm. Thus u is in the *minimal* domain, hence in Dom Θβ
  for every β. In particular the witnessed negative expectation does
  not come from applying an undefined unbounded operator.

### A second check at γ=19/80 (not the exact −1/48 example)

The negative sign is not confined to γ=1. Keep the vertical boundary
condition and take γ=19/80. The 27 finite integer coefficients q_i in
[tr_signed_density_certificate.py] (archive reference: tr_signed_density_certificate.py)
define f=Π⁺ Σ q_i√i |4i⟩. For general real γ the exact bivariate
negative projector generator is
```
 K_-(z,w)=4[g/(1+g)]²(1-z)(1-w) /
 {t_z t_w [(1+z)t_w+(1+w)t_z]²},
 t_z=√(1−2ξz+z²), ξ=(g−1)/(g+1).
```
This follows from summing the **entire** vertical tower in the Laplace
representation: Σ_{j≥1} 4j exp[-2j(ℓ_z+ℓ_w)]=1/sinh²(ℓ_z+ℓ_w).
Subtract from (1−zw)^(-2) to obtain each true √(ni)Π⁺_ni. All needed
jets are exact rational for rational g; the script scales variables
for integer coefficient extraction and checks every exact division.
Keeping 70 nonnegative loss terms gives
```
  ⟨ρ⟩_f / ρ_c  ≤ −0.000621224453783... < −1/2000 .
```
The final comparison is between exact integers. No lower estimate or
entire expectation is inferred from this cutoff and no value is fitted
to a numerical spectrum. The all-tail −1/48 belongs to the different
γ=1 preparation. For γ=1 the exact all-cutoffs tail reindex and
normalization now have an independent stock receipt 0f7693b0b51a
(ThiemannDensityTailSum); the only limiting step is positivity and
convergence of the norm sum, which makes the two explicit end
corrections vanish.

### Direct kernel certificate for the entire γ=1 value, not just the strict upper bound

ThiemannExactDensityColumn.lean, SHA256
654685f9c2b71087520fc76bec1c02b2711e835f13add6f7e3c5f9f9f4036f44,
starts from the independently obtained radical G=(1+z²)^−1/2.
The exact coefficient ODE (1+z²)G'+zG=0 forces every even/odd
coefficient and hence the *whole* positive projected column, not a
truncated spectral sample. In zero-based pair notation put x₀=1/4,
x_(j+1)=−(2j+1)x_j/(2j+4), B_j=4(j+1)²x_j². The kernel proves
B_j−B_(j+1)=(4j+3)x_j² and 4(3j+1)B_j≤1 at every natural j.
Hence the paired norm is exactly 1/4 with no input from a prior
projection norm; the actual state norm² is 3/4. With the two exceptional
losses included let U_m be the normalized density upper certificate
retaining m+2 further complete pairs. At **every** m≥0 Lean verifies
```
  0 ≤ U_m+1/48 ≤ 1/[8(3m+7)].
```
This is an explicit error that vanishes, not an extrapolation and not
merely a theorem with the desired norm as a premise. The prefix was
formed from the signed original five-band density and true projected
coefficients. Identifying the input radical with the original
self-adjoint extension, by the full continuum/tower spectral
resolution, remains the explicitly separated analytic step. For the
ordering comparison including its form domain see tr-density-ordering-transfer.md.

### Independent path from the whole spectral projector to the physical-γ certificate

For the γ=19/80 vertical witness above the radical can be inverted in
linear work per Laurent band, without a finite operator projection.
Put `A_z=1+z`, `T_z=√(A_z²−4cz)`, c=g/(1+g). From
```
 (A_z T_w + A_w T_z)(A_z T_w − A_w T_z)=4c(z−w)(1−zw)
```
the exact negative generator obeys
```
 4(z−w)²(1−zw)²K_−(z,w) = X(z)Y(w)+Y(z)X(w)−2U(z)U(w),
 X(z)=(1−z)(1+z)²/T_z,  Y(z)=(1−z)T_z,  U(z)=1−z².
```
This is an identity of the analytic power series, including the
diagonal (no arbitrary inverse chosen on z=w). Stock 4.37.1
`ThiemannPhysicalProjectorRadical` c654540a22b4 verifies the
source-based rationalization and squared-root constraints, separated
numerator and conversion of the cleared finite comparison to −1/2000.
Two independent integer ways to use this identity are provided:
`tr_density_linear_jets.py` uses adjacent column recurrences of each
inverse, while `tr_density_lean_table.py` forms the Laurent contraction
before multiplying its three univariate sources. They agree exactly
on the norm and the upper bound, not just their plotted values. Both
agree with the differently factored bivariate inversion in
`tr_signed_density_certificate.py`.

Details of the proof-carrying Laurent data: scale formal arguments by
S=27044, write x=−24156, and generate b_j=[z^j]/T_(S z) from its
Legendre recurrence `j b_j=(2j−1)x b_(j−1)−(j−1)S² b_(j−2)`.
The 27 actual integers q_j are indexed j=0,…,I−1. For each shift
r=l−k−2 in the inverse `(z−w)^−2 (1−S²zw)^−2`, make d=r+I+1.
The separated coefficient multiplying an X(z) term with index
p+I+1−d is
```
 L_Y(d)=Σ_{b≤min(d,I−1)} S^(d−b)Y_b C_(d,b),
 C_(d,b)=Σ_{l≥0;k=l+I−1−d≥0}(l+1)(k+1)q_(l+k+b),
```
and likewise for Y,X and −2U,U. Thus A_p is the sum of these three
Laurent contractions; the positive projected weighted row is
`Σ_j q_j √[(p+1)(j+1)]Π⁺_(p+1,j+1)=(p+1)q_p−A_p/(4S^(p+I+1))`.
The coefficient extraction follows by expanding (z−w)^−2 as a
Laurent series in z and ordinary series in w; the input numerator
is divisible by (z−w)² as a double power series. All negative total
powers cancel even at p=0. With T=4 S^(71+I)·71!, let H_n=T h_n.
Then P=Σq_(n−1)nH_n>0 and B=Σ_{n=1}^{70}n[6761(H_(n−1)+H_(n+1))−722H_n]².
The final exact comparison is `4·6400·(500·6400+6761)PT <500B`.
It is a strict physical upper certificate, not the full spectral mean.

At both previously exhibited points (1,vertical) and (19/80,vertical),
negativity is **not a finely tuned boundary-condition phenomenon**.
For every fixed pair of tape sites the actual signed projection matrix
is jointly continuous in (γ,β): the explicit Bessel overlaps are
polynomial in the bound-state order times exp(−ν arsinh(1/γ)), uniformly
summable on compact positive γ intervals. The newly appearing near-zero
mode has weight 2ν and vanishes continuously at the vertical crossing.
The projected norm of either finite preparation and the finite sum of
its retained nonnegative losses are finite combinations of such matrix
elements. Each is continuous and has a strict negative upper margin
at the specified point. Therefore each point has an open neighbourhood,
including nonvertical extensions, containing a negative eigenvalue of
the bounded signed physical density. This does not extend negativity
to all γ or all extensions. In particular it does not affect the
positive-middle ordering which remains positive by construction.

**Actual γ=19/80 finite certificate now passes stock Lean, not simply
Python.** `ThiemannPhysicalGammaCertificate` SHA256
e418957b700c32b9272a6c89f280bf22c9b4640188067b5a1bfc39a400009abf
with proof-carrying `ThiemannPhysicalGammaData` SHA256
19c5adb3eacb738871f06494d3438c609422dba1772287d0b8e35abdbba5a762.
The checker validates the original Legendre jet and both radical
factors, every finite Laurent coupling coefficient and each contracted
row, all required integer divisions, the positive norm and common
scale, then the final strictly negative rational upper comparison.
It uses kernel reduction, not native_decide or an oracle. No
external numerical data are trusted simply because they were generated:
each claimed coefficient has its defining local equality checked.
The earlier analytic identification of the whole tower and the infinite
Hilbert space is still separate; at this γ the full mean is not claimed
exactly known. The calibrated γ=1 case remains the one with exact −1/48.

**Subsequent completion, superseding the final “not claimed exactly known” above.** The [entire signed expectation](tr-vertical-complete-density.md) on that same 27-site projected state at γ=19/80 is −0.0018615395168099067… in units ρc; −0.0006212… was only the one-sided 70-loss bound. The [vertical negative-index theorem](tr-vertical-negative-index.md) identifies exactly one simple negative eigenvalue, without equating this expectation to it; [horizontal β=0](tr-horizontal-exact-spectrum.md) has none. The cited equation is the v1 PDF §IV.B(ii) printed (67), corresponding to the generated HTML (69).
