[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The local vacuum fold actually moves: fixed total circumference, different number of real 4D fillings
Changing only the distribution of proper equatorial segment lengths, not
their sum, can remove both genuine neighbouring vacuum solutions. The
effect is determined for every physical Fourier mode; for a single
cosine we find the precise boundary between finite-width survival and
profile-induced loss even when the profile shrinks as 1/n. This is local to
the curved timelike Regge bipyramid and its n-layer spacelike circle, not
a global nonexistence claim for arbitrary 4D geometries.

## Actual boundary and a nondegenerate fold in all original variables
For mean contraction p near p*, impose the genuine boundary used in
continuum-regge-killing-nonlinear-tower.md with p_j=p+u f((j+1/2)/n).
Use the horizontal apex/ring square -3+p²/(4n²), fixed across the circle
and independent of u; all other original boundary edges follow the stated
segment law. This choice of horizontal square preserves the original
centre geometry when varying the uniform mean. A zero-average f fixes
the total proper circumference (for general smooth f one may subtract
its sampled mean; the difference tends to zero faster than any power;
a fixed nonzero cosine has exactly zero discrete average for n>k).

At d=0, l*=3.90516533663006..., p*=.02460238982685... the full raw
Regge contractions give F(l*,p*)=F_l=0, F_p=A>0, F_ll>0 and spatial
K=S_{0,vv}=2l²m=l(delta+A)/4>0. Thus the analytic regularization and
true slanted elimination still work in a fixed tube about this critical
state. The only soft physical direction at the unforced limit is the
constant proper clock, because the nonconstant periodic Jacobi operator
is -K d²/dy² with strictly positive lowest eigenvalue K(2pi)².
In particular this is not a claim based on restricting the interior to
a one-parameter symmetric subspace.

One can see the uniform finite-n fold without inverting a growing matrix.
Use the two-component TRUE shooting map from the preceding nonlinear note.
Its unforced critical monodromy in (l,pi) is [[1,1/K],[0,1]].
First solve the position return by the initial momentum (derivative 1/K);
denote the remaining momentum mismatch by H(l,p,u). At the critical point
H=H_l=0, H_p=A and H_ll=F_ll. For the first identity differentiate
pi'=S_l along the equilibrium; S_lv=0 and F_l=0. For the second,
a unit initial l change with imposed position return gives the constant
first-order l change 1 and zero momentum change, so its second-order
momentum mismatch is exactly F_ll. Thus (H,H_l) has invertible derivative
in p,l there. The fine original return maps converge with all fixed
derivatives on small tubes, as in the preceding note. Their two return
equations consequently produce a unique simple fold p_c(n,u) nearby for
a common interval of small u; its Taylor coefficients converge, and its
index orientation persists. At mean p just below this fold there are two
nearby periodic original vacua, at the fold one, and just above it none.
This is uniqueness/counting in the stated spatial phase tube. No other
remote or jagged Regge stationary geometries are excluded.

## Shift measured by the actual nonconstant spatial graviton response
For the limiting coefficient, fix the mean proper clock l temporarily
and solve the projected periodic Euler equation for its zero-mean
fluctuation. At the fold it is an elliptic isomorphism between periodic
mean-free C²,α and C⁰,α because K>0; analytic IFT extends this elimination
to l,p,u nearby. The remaining equation is the l derivative of the
relaxed action (the Lagrange multiplier for the mean).
For Fourier coefficients f_k with f_0=0, Parseval normalization
integral_0^1 |f|²=sum |f_k|², set D_k=F_l+K(2pi k)².
The actual first relaxation at mean fixed is q_k=-A f_k/D_k. Since
S_{0,v}(l,0,p)=0 at every l,p and F_pp=0, the l derivative of the
relaxed quadratic term is
 -1/2 sum_{k≠0}|f_k|² partial_l[A²/D_k].
In obtaining this one must keep the derivative of the off-shell F_l
inside D_k even though F_l ultimately vanishes at criticality. The
shift of the soft mean itself does not affect the critical p at order
u² (the linear mean shift is zero for a mean-free source). The
complete physical threshold therefore is
 p_c(infty,u)=p*+2u² sum_{k≠0}|f_k|² beta_k+O_f(u³),
 beta_k=[partial_l(A²/D_k)]_*/(4A_*)
       = -C2/k²-C4/k⁴,
 C2=(A K_l-2A_l K)_*/[4 K_*²(2pi)²],
 C4=(A F_ll)_*/[4 K_*²(2pi)⁴].
There is no hidden source phase assumption. The two weights penalize every
nonzero Fourier coefficient with the SAME sign. For fixed real, smooth,
nonconstant zero-mean f the limiting threshold falls strictly for every
sufficiently small nonzero u. For f=cos(2pi k y) its coefficient is just
beta_k, and the remainder is O(u⁴) since half a source period reverses u.
For k=1 the displacement is -.11789048937377... u² at leading order.
In particular keeping the mean tuned exactly to the former critical p*
leaves NO nearby real filling at any sufficiently fine n when this small
nonzero amplitude is held fixed. The physical mechanism is actual
relaxation of all the interior clocks; a mean-only uniform reduction
would incorrectly keep one limiting solution.

## A competing finite-size window, not a fit
At uniform boundary the previously derived finite-thickness critical
shift is p_c(n,0)=p*+alpha/n²+O(n^-4), alpha=.00002207936112482...>0
for the horizontal-edge convention above. On the even-n subsequence with
the first-harmonic source, translation by n/2 slices gives p_c(n,u)=p_c(n,-u)
exactly. Its u² coefficient converges to beta_1 and its O(u⁴) remainder
is uniform by the common analytic implicit tube. Consequently at mean
p* and u=lambda/n the finely resolved *original 12n four-simplex*
threshold satisfies
 n²[p_c(n,lambda/n)-p*] -> alpha-(C2+C4)lambda² .
There really are two local real original solutions if
 |lambda|<sqrt(alpha/(C2+C4))=.01368528562961... ,
and none nearby if |lambda| exceeds this value, eventually along the
specified even grids. At equality higher orders decide; no conclusion
is drawn from a zero leading coefficient. Two solutions, when present
on this double scaling, approach each other; this is not the fixed
finite separation of the 2%-mean-contraction experiment.

Verification: continuum-regge-killing-forced-threshold.py 23687941...
brackets the unique critical x by the monotonicity proof in the original
fold note, then encloses C2 between .11581312364542 and .11581312364555,
C4 between .00207736572828 and .00207736572830 and the above crossover.
The stock Lean leaf ReggeCircleForcedFold.lean ae064572... checks the
off-shell derivative numerator and strict sign/no cancellation for every
finite collection of occupied modes; the smooth-mode series proof uses
absolute summability and positive weights. Existence/counting and refinement
are analytical, not a blanket kernel receipt for the complete theorem.
