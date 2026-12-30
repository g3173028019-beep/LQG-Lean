[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A charged unstable mode of an actual all-spin stationary Han background on finite physical tori

The previous exact magnetic configurations minimize the Abelian good
sector; that does NOT imply stability to the actual SU(2) variables.
Take a rectangular finite physical T⁴ and k₁₂=2, all other k=0, so
there are NO minus-center spikes. Put B=2π/(l₁l₂)>0. On the true
physical lattice n_i≈L l_i, L~exp(cm), periodic compact links are
parallel transports of the diagonal SU(2) flux connection, with its
transition functions included on wrapping links. All boosts vanish.
Every plaquette angle in plane 12 is exactly 2π/(n₁n₂), all others
zero. These are the exact finite-m, full-variation critical points,
not only saddle points of a continuum proxy. For all sufficiently
large m the Hessian of their negative log of actual absolute stack
weight has at least FOUR strictly negative independent REAL compact
link directions. The original amplitude near this all-plus background
is positive, so no sign reinterpretation enters this instability.
This is the compact color mechanism familiar from
[Nielsen and Olesen, Nucl. Phys. B 144 (1978)](https://doi.org/10.1016/0550-3213(78)90377-2),
now exhibited by actual toroidal link paths in this distinct regulator.
Not a novel instability of pure Yang–Mills, nor a vacuum instability
claim for the complete integrated Han theory.

### Honest smooth links and the physical-action normalization

For a finite smooth family of SU(2) connections A(ε) on this torus
with fixed transitions, assign its genuine compact transports to
links in chosen vertex frames and zero boosts, as above. Changing
vertex frames only conjugates closed faces. A small plaquette has
algebra angle a_i a_j[F_ij(x)+O(a)] where a_i=l_i/n_i, a=max a_i;
this holds uniformly through two parameter derivatives by the smooth
parallel-transport ODE, including across the identified cuts. Choose
holonomy convention with plaquette log +F or −F consistently: only
the invariant squared norm |F|²=−tr(F²)/2 is used here. Uniform on
bounded ε-intervals, the true plus spin log loss is
 (1/m)L_+(θ)=(1+O(m⁻¹))θ²/2+O(θ⁴),
including C² derivatives once expressed in algebra coordinates (even
analytic radial trace). This is the all-spin occupation bound, not
a Wilson-plaquette replacement at fixed cutoff. Consequently the
negative log of the ORIGINAL weight /m on this family, after removing
the same local identity normalization, converges with two parameter
derivatives to
  S(A)=(1/2)∫ Σ_(i<j)|F_ij|² d⁴x.
Indeed V a_i² a_j²/vol→1 on this physical-aspect lattice; Riemann
sum and local errors are O(a+1/m) for the standard nearest even
rounding. There is no differentiation of a partition-function limit:
these are actual deterministic smooth link families. The transverse
fields below vanish on no entire plane and vary in physical length,
so this goes beyond fixed-site perturbations or constant flux angles.

### Global charged Landau sections and a finite-amplitude gain

Use Landau gauge A_y=iσ₃ Bx, A_x=0. A charged upper-right adjoint
entry ψ sees D_y=∂_y+2iBx and D_x=∂_x. Under x→x+l₁ it acquires
exp(−2iB l₁ y); it is periodic under y→y+l₂. These boundary laws
are compatible since 2B l₁l₂=4π. There are two explicit independent
smooth, square-integrable torus solutions to (D_x−iD_y)ψ=0:

 ψ_r(x,y)=Σ_(j∈Z) exp[2πi(r+2j)y/l₂]
                 · exp[−B(x+π(r+2j)/(B l₂))²],    r=0,1.

The Gaussian sum and all derivatives converge uniformly on the compact
cell. Relabeling j checks the nontrivial winding identification;
different Fourier parity gives independence. Extend constantly in
coordinates 3,4. For ANY nonzero complex combination ψ form real
anti-Hermitian traceless connection variations a_x=E(ψ), a_y=E(−iψ),
 E(u)=[[0,u],[−conj u,0]], a₃=a₄=0. The charged condition gives BOTH
 d_A a_xy=−i(D_x−iD_y)ψ=0 and covariant divergence zero; the real
bracket is [a_x,a_y]=−2iσ₃ |ψ|². Hence exactly at every finite ε,
 F_(A+εa),xy = iσ₃ [B−2ε² |ψ|²], with other components zero.
Writing I₂=∫|ψ|² and I₄=∫|ψ|⁴, the true normalized log-weight gain
along the actual compact links therefore tends to
 lim (1/m)log[W_m(A+εa)/W_m(A)] = 2B ε² I₂−2ε⁴ I₄.
For ε²=B I₂/(2I₄), this is B² I₂²/(2I₄)>0: an explicit exponentially
better actual competitor to the Abelian stationary configuration.
No comparison of two zero-measure background weights is a vacuum
probability estimate. At ε=0 the continuum quadratic form of S is
−4B I₂, while ||a||²=2I₂, so the gauge-transverse Rayleigh value is
−2B. Full finite stationarity was separately proved, therefore the
second derivative on our smooth link paths is its true link Hessian,
independent of path acceleration. Convergence of the Hessian matrix
on the four-dimensional real coefficient space (compact unit sphere)
retains its negative definiteness/injectivity at every large cutoff.
Keeping all boost variations zero embeds this negative subspace into
the complete graph field Hessian.

For contrast choose k₁₂=k₃₄=2 with equal physical plane areas. This is
also exactly stationary at zero boosts, with no central spikes; its
limiting diagonal SU(2) curvature is self-dual, in integer charge 2.
For any fixed smooth compact perturbation preserving that bundle the
identity ||F||²=2||F⁻||²+topological term gives nonnegative continuum
second variation, hence a nonnegative limit for the corresponding
finite /m Hessian. This does NOT prove positivity for all lattice
modes or for Lorentz frame fluctuations. The separation between these
two physical backgrounds, including actual finite negative modes for
the first, does not use any assumption about the pressure-free shape
R. Core 1d73d3ce checks the charged bracket, full nonlinear energy
gain and its optimum. Smooth lattice limit and spectrum are analytic.
