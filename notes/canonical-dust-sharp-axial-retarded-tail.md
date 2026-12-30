[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual retarded spatial response of the full-graph dust clocks: sharp instantaneous tails, not a group velocity

The original HLL tensor band on two equal-mass static backgrounds now yields a retarded experiment in space. At every fixed nonzero dust time a perturbation on one material plane has a response on arbitrarily remote planes. The tail is extremely small (faster than any exponential at fixed time), but its precise factorial decay constant is different on the two physical branches: their ratio is exactly 24/7. There is a finite effective cone for readings at fixed sensitivity, not a strict cone of zero commutators in this lattice linearization. This is about axial plane perturbations on the finite-spacing graph, not about causality of the Einstein continuum or a point-source signal in three spatial dimensions.

## A local observable and its generating function

Use the same exact finite Hamiltonian, both regular original Brown/Gaussian clocks, positive mass e*=2λ, λ=4248502272/64387890625, cos b*=±527/625 from canonical-dust-complete-axial-tensor-bands.md and its exact rational computational replay. In the physical transverse spin-two block all linearized Gauss and dust vector constraints vanish; this block and its rates are the same for both clocks. Write M(k) for the real-space Fourier generator in a fixed complex transverse tensor basis, not the k-dependent similarity used solely to simplify the characteristic determinant. Its entries are Laurent polynomials with spatial range at most two: the exact Hessian replay found same-polarization polynomials of degree at most 2 in cos k, mixed terms sin k times polynomials of degree at most 1. Changing between cosine/sine standing variables and running Fourier phases here uses only constant phases. The analytic continuation below is of the finite stencil, not an extrapolated fitted dispersion.

Define C_d(t) as the trace of the 4×4 real-space tensor response at displacement d. Operationally apply four canonical infinitesimal source displacements on one plane and sum their matched response readings d planes away. This can be done on a transverse one-vertex torus, with genuine transverse x,y self-loops at each z site so both ends of a loop are conjugated by the same internal gauge rotation. In smooth quaternion coordinates the two holonomy-vector functions |A_x|²−|A_y|² and A_x·A_y have independent gradients on the two link shears. Their analogous two canonical flux-momentum functions have independent gradients on the two momentum shears. The canonical momenta are smooth equivariant functions of the original link and its flux near the given nondegenerate chart, so these are actual material-plane gauge-invariant readings. Quarter-turn projection isolates precisely spin two. At the stated equal diagonal background the four gradients give an invertible local coordinate system on that block; their Poisson conjugate source directions are fixed local linear combinations. Pair readings and source displacements inversely under this common basis change, preserving the trace. The response may equivalently be obtained by taking first the small-ħ limit of true localized graph preparations with/without a small fixed classical displacement, then the derivative in the displacement. At the fluctuation level, local bounded Weyl displacement/readout obtained in the regular chart has the corresponding tangent commutator phase after fixed-time graph packet propagation. No fixed-Planck operator-norm locality theorem is inferred.

Let z=e^(ik), x=(z+z^−1)/2. Finite-range propagation gives the absolutely convergent Laurent series on every punctured complex circle
    F_t(z)=Σ_(d∈ℤ) C_d(t) z^d = tr exp(t M(k)).
The squared exponents v=Γ²/λ are roots of v²−T(x)v+U(x). Since the exponent quartet is ± for both roots,
    F_t(z)=2 cosh(t√(λv₁))+2 cosh(t√(λv₂)).
This formula is entire through eigenvalue collisions by its symmetric power series (or original matrix exponential), and C_d=C_(-d) is real. The exact quartic T has top coefficient a and U has degree 6, below degree 8 of T². From the rational original Hamiltonian replay,
    a₊=17695876370859044241408 / 127060920000000000000000,
    a₋=1505378371826550638592 / 1493614080000000000000000.
Both are strictly positive.

## Exact earliest Taylor response to every fourth plane

For P_n=v₁^n+v₂^n, P₀=2,P₁=T and P_(n+2)=T P_(n+1)−U P_n. At every n≥1 the degree is exactly 4n and its leading coefficient is a^n; the U term is two degrees too low to cancel it. Since [z^(4n)]x^(4n)=2^(−4n), for all n≥1
    C_(4n)(t)=2(λa/16)^n t^(2n)/(2n)! + O_n(t^(2n+2)).
Every lower Taylor derivative vanishes. These are actual nonzero high derivatives at arbitrary separation and not an inference from a potentially divergent mode group velocity. On finite rings choose enough sites to avoid wrapping at this order. This time expansion is for each fixed distance; we do not use it as a uniform approximation at fixed nonzero t when n grows.

## Fixed nonzero time: exact sharp large-distance law

Put G_t(z)=Σ_(d≥0) C_d(t) z^d. It is entire by the bounded finite stencil, and F_t(z)=G_t(z)+G_t(1/z)−C₀. For |z|=R→∞, uniformly |x|∼R/2, one squared root is T(1+O(x^−2))=a x⁴[1+O(x^−1)] and the second is O(x²). This follows from U/T²=O(x^−2); no arbitrary labeling at real-k collisions is required. Hence
    lim_(R→∞) R^(−2) log max_(|z|=R)|G_t(z)| = |t|√(λa)/4 =: τ_t .
For the upper bound use |cosh w|≤exp(|w|) and |x|≤(R+R^−1)/2. On positive real z=R the dominant root is positive, and its cosh grows with the claimed exponent; the other root is too small to cancel it. The bounded G_t(1/z) does not change the limit. In particular the exact response has infinite spatial support for EVERY fixed t≠0, not just all but an exceptional set of times.

The sharp tail statement in the original material separation is
    limsup_(d→∞) √d |C_d(t)|^(1/d) = √(2e τ_t).
Here e on the right is Euler's number, not the dust mass. For completeness, Cauchy's coefficient bound optimized at R²=d/[2(τ_t+ε)] gives the upper bound. If eventually |C_d|≤(b/√d)^d with b<√(2eτ_t), the largest term of the resulting absolute power series at radius R has logarithm at most b²R²/(2e), by optimizing in d. Summing through a large fixed multiple of R² gives only a polynomial prefactor, and the remainder is geometric. This contradicts the preceding growth limit. This is a limsup, not a claim that every detector, polarization, or separation avoids destructive interference.

Taking the ratio at the SAME measured proper time and same λ gives (a₊/a₋)^(1/4)=24/7 EXACTLY. The positive-cosine background has the larger far-tail rate despite the negative branch's systematically growing axial polarization; the remote-tail measurement is not ordered by the temporal growth rate of the on-plane instability. The ratio compares sharp constants of trace responses, not bulk characteristic speeds or an integer range of one step.

## Physically finite sensitivity

Write M(k)=Σ_(|j|≤2) M_j exp(ijk), S=Σ ||M_j|| in any fixed local Euclidean chart. Matrix propagation to distance d requires at least h=ceil(|d|/2) multiplications, so
    ||[exp(tM)]_d|| ≤ exp(S|t|) (S|t|)^h/h! .
For any η>0 the weighted series also gives ||[exp(tM)]_d|| ≤ exp[|t|Σ||M_j|| exp(η|j|)−η|d|]. At fixed sensitivity this supplies an effective linear-cone estimate; it is consistent with the nonzero asymptotic tail. On a very large finite periodic torus the kernel is the periodization of the infinite stack kernel; the same factorial bound controls all unwanted wrapped images for a fixed physical test. Thus arbitrarily distant nonzero responses can be approximated by a finite graph, but no finite experiment is claimed to detect arbitrarily small tails. The calculations use a static graph in material dust labels and give no superluminal spacetime interpretation.

**Verification boundary:** the exact leading coefficients came from the preceding independent, full-Hamiltonian Fourier replay. The stock Lean leaf proves the reversed-degree convolution leading term for every derivative order and certifies the exact branch ratio; the entire-function bounds and true-clock interpretation above are analytic.
