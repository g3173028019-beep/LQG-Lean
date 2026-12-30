[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The original signed Han physical box: the complete scaled microscopic plaquette field

**Observable.** A=3m+1, real gamma fixed, same t band with q=|eta(t)|>0.
Use the exactly dressed SU(2) links from continuum-han-physical-boost-
gaussian.md. Orient each unit plaquette p=(x,ij), i<j. On a finite
patch, transport it to a common root by links of a tree, remove its
nearest central sign, and use the exponential coordinate
exp(i f·sigma/2). Write F_(p,m) for sqrt(m) times that 3-vector.
On the cut locus choose any bounded measurable convention. Its local
probability tends to zero. All four even periods grow on the physical
scale, and the partition is the original one, not its modulus.

On ANY fixed family of plaquettes the joint field has the unique
centered Gaussian limit, with three independent colors and exact
two-form covariance
  Cov(F^a_p,F^b_r)=4 delta_ab [P_closed]_(p,r),
where P_closed is the orthogonal projection in l²(Z⁴;Λ²) onto the
closure of the image of the cubical link curl. In particular each
component on a single physical elementary square has variance 2,
i.e. F_(p,m) tends to N(0,2 I₃). Different plaquettes are in general
correlated. The earlier result on divergence currents/finite exact
test forms alone would have permitted a spatially constant random
two-form. The finite pressure response below rules it out without
assuming clustering, ergodicity or a vanishing background flux.

This concerns the ultraviolet local fluctuation at lattice separation
fixed as m increases. It does NOT identify a massless particle or a
Yang–Mills measure at fixed nonzero PHYSICAL distances. No claim about
the O(1) finite-physical-box shape partition R(2B).

## Positive limit first; local energy from the actual fundamental row

All local signed readouts have negative Jordan mass tending to zero,
not just bounded variation (continuum-han-physical-sign-and-center.md).
The existing sub-Gaussian signed local tails yield tightness and finite
moments for each fixed transport patch. Extract a common subsequential
positive probability law on countably many finite-dimensional
coordinates of the scaled curvature and boosts. Tree-path choices have
the same limit: center-removed plaquettes are O_P(1/sqrt(m)) and any
two bounded paths differ by a fixed cubical filling. Comparing roots
amounts to a common adjoint rotation; the spare tree-link Haar
variables in the exact gauge fixing are independent of the gauge-
fixed observables and the common root distribution is rotation
invariant. Using a tree that also joins two candidate roots verifies
translation invariance of the resulting three-color field.

The source we use is an EXACTLY reflection-invariant local statistic
of the ORIGINAL undressed word: u_p=m(1-|tau_p|), where tau_p is the
actual identity-normalized spin-half compressed square. It is not a
postulated Yang–Mills action. On every fixed good chart its limit is
  u_p = |F_p|²/8
   +(1+gamma²)/4 sum_(corners of p)|y_(v,b)-y_(v,a)|²,
with y=sqrt(m) b the physical boost normal coordinates (the two
vectors compared are in one site frame). This joins the physical
magnetic Hessian and the independent Haar dressing of links from the
previous boost note. Its use, instead of tilting a dressed angle alone,
avoids an unjustified assumption about reflection after repinning.

## A spatially localized source and a sharp upper on actual signed energy

Write C for the finite bulk counterterm already computed. Let U be
a macroscopic rectangular portion of the physical torus, with volume
fraction theta bounded below independently of m. Turn on
exp(s sum_(p fully in U) u_p) in the ABSOLUTE partition, with s
positive and sufficiently small. Then
  limsup [ V^(-1)log(Z_abs(U,s)/Z) − theta*(-15log(1-s)) ] <=0.
This statement allows theta to vary with m. Here are the specific
estimates needed, so no positivity or convexity of the signed weight
is presumed. The true angular envelope has
max(50/51,|tau|)^m <= exp[-c m(1-|tau|)], c=-log(50/51)>0.
Take s<c/8. Split exponents between the existing radial, angular
and explicitly marked bad-event bounds. The extra source is paid from
the angular fraction. Thus every crossing face can still be replaced
by the full four-corner cap and a fixed radial fraction, uniformly
in whether the face is tilted. The same polylog-block factorization
and exponentially negligible bad piece used for the absolute finite
constant apply. In a uniform tilted good block its actual Gaussian
action is multiplied by 1-s: this scales all seven three-color boost
integrals and all physical compact-chord integrals by the corresponding
(1-s)^(-dimension/2). The center activity q, gauge Jacobians and
curl determinants are unchanged. The finite log-density upper is
therefore C-15 log(1-s), versus C for an untilted block. Only
O(L V/min_i(length_i)) sites in blocks meeting the macroscopic source
interface need a common all-tilted upper, L~(log m)^2; their fraction
tends to zero. The raw -15log m term was kept uniformly in every
block. Finally subtract the genuine signed physical bulk constant.
This proves the displayed upper; no lower bound for a perturbed
signed partition or exchange of thermodynamic derivatives is used.

For an integer b>=2 fix a b⁴ block D and let S_D be the sum of u_p
over its COMPLETE internal plaquettes. Reflect the bounded insertion
exp(s min(S_D,K)) for fixed K>0 in the ORIGINAL signed clock forms.
The non-dyadic repeated doubling covers one macroscopic rectangle U
by M adjoining reflected tiles, theta=M b⁴/V>=1/16. Internal sums
are preserved by each genuine reflection, including reversal of the
magnetic word. The resulting product is <=exp(s sum_(p in U)u_p)
pointwise: disjoint block interiors count each selected face at most
once and u_p>=0. It follows from the localized bound, not the looser
global source, that in the positive subsequential patch limit
  log E exp(s min(S_D,K)) <= b⁴ [-15 log(1-s)].
Indeed take the signed Schwarz inequality to its M-th root, using the
modulus only in the final replicated integral; V/M=b⁴/theta cancels
the source volume fraction. Jensen, K↑∞ and s↓0 give E S_D<=15 b⁴.
There are (b-1)² b² complete faces of each orientation. Translation
invariance and then b↑∞ give sum_(ij) E u_(0,ij)<=15. The full per-site
expectation of the boost term above is exactly 21/2: by translation
one has the 24 physical unordered different-axis corners of a single
star, with covariance 2 L_red^(-1)/(1+gamma²) in each of three
colors, and tr(L_red L_red^(-1))=7. Hence
  sum_(ij,a) E |F^a_(0,ij)|² <=36.

## No harmonic remainder survives

Here is an explicit identification that works without assumptions
about the spectrum at zero momentum. The already derived true
finite-support Haar Ward gives simultaneously
  F(da) Gaussian centered,   E[F(da)F(db)]=4<da,db>
in each color, independently across colors. Also dF=0 by the
physical cubical Bianchi identity. Let K=closure(d C_c¹) in l² and
P project onto K. For each oriented basis face e_p construct G_p
as the L²-probability limit of F(d a_n) whenever d a_n->P e_p in
l². The Ward is precisely the isometry needed for this construction;
the definition is independent of approximation. The resulting G is
centered jointly Gaussian with covariance 4P. It is translation
covariant as a function of F, dG=0 and (F-G)(da)=0 for all finite a.
Thus H=F-G satisfies dH=d*H=0. The cubical Hodge Laplacian is the
ordinary site-wise lattice Laplacian on each component. A stationary
L² field with this harmonicity is spatially constant almost surely:
multiply its equation by H(0), take expectation and use stationarity
to obtain the sum over four forward directions of nonnegative mean
squared increments equal to zero.

The spatial averages of G over growing cubes converge to 0 in L²:
its covariance is the bounded Fourier multiplier 4P, so the normalized
linear averages have variance at most 4/volume. Constant H is therefore
orthogonal to G at each site by joint stationarity, even if the state
were nonergodic. With xi_j=e^(ik_j)-1 the multiplier P at k!=0 is
(wedge xi)(contraction conjugate(xi))/|xi|² on 2-forms. It has rank
three; its ij diagonal is (|xi_i|²+|xi_j|²)/sum|xi_l|². The normalized
Brillouin integral gives 1/2 for every diagonal by coordinate symmetry.
Accordingly G alone consumes all 3 colors * 4 * rank 3 =36 units of
the preceding bound. The orthogonal H term has zero mean squared norm,
so H=0 on every face. This proves the asserted unique law, and the
entire per-site fundamental trace energy in the positive limit equals
15 rather than merely being bounded above by 15.

The Ward with any fixed bounded center/boost spectator also gives
independence of this Gaussian curvature from the limiting center-flux
and boost observables (first take finite exact probes, then their L²
approximants). Transport comparisons are in a common tree frame; this
is not an assertion that gauge-variant axes at remote physical sites
can be compared without transport. The nonperturbative separated-world
Wilson and vacuum-shape problems are still open.

HanPhysicalMaxwellPlaquette (af5002c1) checks true independent boost
contrasts on all 24 physical incidence pairs, cubical Fourier contraction,
the six face-diagonal trace and exhaustion of the nonnegative harmonic
budget. Its input joins and the probability/L²/pressure argument above
are analytic, not a kernel check of the infinite-volume physical law.
