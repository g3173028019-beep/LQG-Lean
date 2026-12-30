[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Universal original-volume law as the mLQC-II cosmological constant reaches its quantum cap

Same precise original positive mLQC-II integer tape plus densitized cosmological term in ydm-positive-cosmological-clock.md. Let g=γ²>0, A=1+g, T=4A, μ=ρ_Λ/ρ_c. Approach T strictly from below and put
    B=1+2g,   δ=√((T−μ)/B).
Fix a wall parameter β in the genuine cusp trace parametrization of the previous note, and select one actual positive eigenfrequency branch whose limit is nonzero:
    κ=2m+2β/π>0,      k_μ→√B κ .
Here integer m is chosen so this lies on the corresponding positive limiting branch (β modulo π). These limiting energies follow from the **exact** finite-μ eigenfrequency equation, not from discarding near-critical volume sites. For its normalized actual quantum eigenstate, at every scalar time the distribution of the scaled **original measured** volume number converges to
    δ N   ⇒   (2κ J_κ(r)²/r) dr,        r>0.
The measure is normalized; has no atom, support entire positive axis and tail with order 1/r. Thus the volume in the stationary positive-clock mode genuinely runs to infinite original volume like (T−μ)^−1/2 in probability, even though its clock frequency remains finite. Its scaled law is non-Gaussian at fixed κ, and it has an infinite first moment even in the limit. Volume in conventional units is V=2α N. This supplies the sharp law behind the previous strong-projection vanishing at the quantum critical cosmological constant. It concerns these normalizable exact positive-energy branches, not assuming a semiclassical density matrix or universal divergence rate of all possible moving states.

## 1. Actual near-critical spectral branches and angular field

At b=π−θ the true symbol has
    T−p(π−θ) = B θ²+O(θ⁴).
The identity follows by c=−1+d and T−p(c)=2B d−g d²; d=1−cos θ. Write b₀=π−δ(1+O(δ²)). In the positive interval half-length
    L=∫_(b₀)^π db/√(p−μ) → π/(2√B).
To justify endpoint passage, substitute y=√(T−p(π−θ)); dθ/dy=1/√B+O(y²), and integrate y between 0 and √(T−μ) against 1/√(T−μ−y²). The negative-interval half-length M diverges logarithmically from the complement near π, since μ−p≈B θ² except at θ≈δ. For every fixed positive κ as chosen above, the real equation sin(kL−β)+O(e^(−2kM))=0 and its derivative estimates imply a unique root near (mπ+β)/L at sufficiently small δ, by the nonzero limiting derivative. Other exceptional very small-k levels are not needed. The selected nonzero positive root tends to √B κ.

Take the corresponding unnormalized actual even angular solution with positive-region cosine amplitude 1:
    G_δ(b)=cos(k_μ x(b))  for b₀≤b≤π,
    G_δ(b)=cos(k_μ L) cosh(k_μ y(b))/cosh(k_μ M) for 0≤b≤b₀,
and reflect b about π. Adding a constant (removing the zero Fourier coefficient) has no effect on actual volume probabilities. Define F_δ(ξ)=G_δ(π+δ ξ) on |ξ|≤π/δ, and its derivative extended by zero outside that interval. F_δ is even, with equal endpoint values. On each fixed compact interval away from |ξ|=1 this converges, with its chart derivatives, to
    F_κ(ξ)= cos(κ arcsin ξ),                                |ξ|≤1,
           cos(κπ/2) exp(−κ arcosh |ξ|),                     |ξ|≥1 .
Indeed in the positive region x=(1/√B) arcsin |ξ|+o(1); in the negative region the distance M−y=(1/√B) arcosh |ξ|+o(1). Since M diverges and k remains bounded away from zero, the hyperbolic ratio tends to exp[−k(M−y)]. At both interfaces the functions join continuously; when cos(κπ/2)=0 the outer limiting coefficient is zero, consistently with the wall producing an endpoint-node solution.

## 2. Uniform Sobolev/Fourier bounds retain the actual physical volume norm

Pointwise angular convergence alone would not suffice in the original physical norm Σ n |G_n|². We give the uniform estimates needed to transfer that norm. Write q(θ)=T−p(π−θ). On a fixed small near-critical angular neighborhood, q(θ)=B θ²(1+O(θ²)), q'(θ)=2B θ(1+O(θ²)); outside it q stays bounded away from zero. Scaled chart derivatives inside each finite ξ window give integrable singularities at moving endpoints ξ=±(π−b₀)/δ=±(1+O(δ²)):
    |F_δ'|≤C |ξ−ξ_edge|^(−1/2),     |F_δ''|≤C |ξ−ξ_edge|^(−3/2).
Constants uniform on small fixed endpoint neighborhoods: the scaled derivative of the normalized symbol there tends to ±2, so the coordinate derivative square-root prefactor is uniformly bounded. Distance coordinates give convergence of F_δ' in L¹ on compact windows including both endpoints by excluding a small neighborhood (its total mass O(√width)). This also holds for the limiting F_κ.

For |ξ|≥2 up to π/δ there is some σ₀>0 and C independent of δ such that
    |F_δ|≤C |ξ|^(−σ₀),  |F_δ'|≤C |ξ|^(−1−σ₀),  |F_δ''|≤C |ξ|^(−2−σ₀).
Proof: the forbidden-region coordinate distance from θ=δ(1+o(1)) to θ=δ|ξ| is ∫ dθ'/√(q(θ')−(T−μ)). For θ≤a fixed small angle the distance grows at least c log |ξ|−C because q≤C θ². Coshes with numerator nonnegative argument satisfy cosh(k y)/cosh(kM)≤2exp(−k(M−y)); k has a fixed positive lower bound. Beyond the fixed angular cutoff the ratio is monotone smaller than C δ^σ₀, which is ≤C' |ξ|^−σ₀ over the remaining interval. The derivative dy/dξ is bounded by C/|ξ| since q(δξ)−(T−μ)≥c δ² ξ² on |ξ|≥2 (with constants adjusted near fixed large-angle endpoints). Its derivative is bounded C/ξ² by q' and the same denominator. Differentiating the hyperbolic expression (sinh≤cosh) gives the claimed derivative bounds. These estimates require only a lower bound on the selected branch frequency; no fast-decay hypothesis on arbitrary modes. They establish F_δ'→F_κ' in L¹(ℝ) including growing domains.

For r>0 let Z_δ(r)=∫_ℝ F_δ'(ξ)e^(−irξ)dξ. On every compact r band the functions converge uniformly to Z(r) because of L¹ convergence. Two uniform envelopes give global control:
* For 0<r≤1, ∫F_δ'=0 (the two endpoint values agree), so replace exp(−irξ) by exp(−irξ)−1. For any fixed 0<σ<min(1,σ₀) the weighted L¹ integral of |ξ|^σ |F_δ'| is uniformly bounded by the endpoint and remote estimates. Thus |Z_δ(r)|≤C r^σ.
* For r≥1, remove neighborhoods of size r⁻¹ of both simple edges; the derivative mass in them is O(r^−1/2). Integrate by parts outside those neighborhoods, using the derivative-of-derivative bound whose integral is O(r^1/2), plus the uniform remote bounds and boundary endpoints. This yields |Z_δ(r)|≤C r^−1/2. (The two finite-interval endpoint derivatives vanish by evenness at b=0,2π.) 

The exact cosine coefficient in the original tape is
    ψ_n^(unnorm)=√n δ/π ·(−1)^n∫_(−π/δ)^(π/δ) F_δ(ξ) cos(nδ ξ)dξ .
Use p=nδ. Integration by parts has no boundary term because F_δ is even and pπ/δ=nπ; hence its squared modulus is
    |ψ_n^(unnorm)|² = δ/π² · |Z_δ(p)|²/p .
All comparisons here are in the actual original integer Hilbert norm, not the angular unweighted norm. On any compact band p∈[ε,R] the sum of these masses is a Riemann sum tending to π⁻²∫ |Z(p)|² dp/p, since Z_δ converges uniformly. For p<ε the bound r^σ gives sum ≤C ε^(2σ), by the elementary sum of powers 2σ−1>−1. For p>R the r^-1/2 bound gives sum ≤C/R. The total squared norm therefore converges to this finite integral over the whole ray, as do all bounded continuous tests of scaled N. It is nonzero because F_κ is nonconstant (κ>0) and its derivative is a nonzero real integrable odd function, with nonzero Fourier transform on some positive interval.

## 3. The limiting Fourier law is an actual Bessel probability

The limiting angular function is tempered and solves distributionally on the whole real line
    (ξ²−1)F''+ξ F'=κ²F .
For |ξ|<1 this is just the cosine's arcsine-coordinate differential equation; outside it is the decaying arcosh-coordinate solution. At ±1 the function is continuous with square-root cusps at worst, and the coefficient ξ²−1 vanishes, so the ODE holds in distributions (the one-sided singular derivatives create no delta, as in the exact finite-μ equation). For r>0 put Q(r)=r Fhat(r), with Fourier conventions exp(−irξ). In distributions Fhat=Z/(ir) away from zero. Fourier multiplication rules give
    r² Fhat''+3r Fhat'+(1+r²)Fhat=κ² Fhat .
Equivalently Q solves r² Q''+r Q'+(r²−κ²)Q=0 on r>0. As a local ordinary solution it is a linear combination of J_κ,Y_κ. Since |Q|=|Z|=O(r^σ) near zero, the diverging Y_κ branch is excluded for κ>0. Thus Q=c J_κ(r), c≠0 by the preceding norm argument. The standard Bessel square integral ∫₀∞ J_κ(r)² dr/r=1/(2κ) fixes the normalized probability; the unknown constant c cancels. This yields the exact limiting measure claimed, including its full normalization.

At large r the Bessel function has its familiar √(2/(πr)) oscillatory leading term, so Pr(r>R)∼2κ/(πR); calculate by squared cosine averaging and one integration by parts of its oscillatory tail. Positive moments of this limiting law exist precisely below order one. For each fixed finite-μ eigenstate the original far oscillatory u amplitudes are nonzero by the same cusp coefficients, so its original mean N also diverges (the leading ψ_n∼combination of two simple carriers/n). Thus this result is a distributional critical escape of finite-frequency **physical** states. Normalized probabilities at bounded scaled volumes do not entail finite expected volume.

The exact critical symbol and Fourier Bessel product algebra are stock-checked in YDMCriticalLambdaVolume. Full angular shrinking, physical weighted Fourier convergence and normalization are mathematical arguments, not a finite-size eigenvector extrapolation.
