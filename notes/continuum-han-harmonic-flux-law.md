[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# All six finite-box harmonic fluxes: a non-Gaussian color sector from the true winding holonomies

Retain all original signs on a FIXED even lattice box C, m→∞, under
the hypotheses of continuum-han-fixed-shape-coefficient.md. Work in
the actual dressed-link spanning-tree frame, with one common global
color rotation immaterial. F_p=√m log_vec(σ_p U'_p) on each oriented
plaquette with its projective sign removed, convention exp(iF·σ/2).
This is a local Wilson curvature after actual Haar dressing; it is
not an independent draw from a prescribed Maxwell reference. In this
finite-lattice limit the joint law of the WHOLE lattice is

  F_(x,ij) ⇒ G_(x,ij) + H_ij/√V.

G is centered Gaussian, three independent colors with covariance
4P_exact for the finite periodic d₁-image, so its harmonic mode is
zero. The six genuine harmonic vectors H_ij are independent of G but
are NOT 18 independent Gaussian components. Sample n uniform on S²
in color space and a independently uniform on S³ in axis space. Given
these directions draw T an isotropic variance-four Gaussian map
 a⊥ ⊂ R⁴ → n⊥ ⊂ R³, extended by zero on a. Then
  H_ij = a_i T e_j − a_j T e_i.
This is also the limit of the actual 4 fundamental winding-group
commutators: (√(mV)/(n_i n_j)) log_vec([H_i^wind,H_j^wind]).
Sign/orientation reversal of all commutators is absorbed into centered
T. The scaled 21V boost coordinates have their independent earlier
site Gaussians; actual plaquette center signs have the positive exact
torus flux law q^{|f|}/Z_ex,C(q) with four uniform flat sign bits.
All of these and the logarithmic winding-radius exponent are
independent in the described limit. The finite signed negative part
is exponentially small here; no positivity by fiat.

**Why the harmonic law is measured rather than chosen.** On a middle
log-radius band write the rescaled four winding algebra vectors
z_i=V^(1/4) h_i/n_i as columns of a 3×4 matrix of Frobenius radius r.
Its direction tends to the rank-one sheet n aᵀ, with the simultaneous
antipodes identified. In geodesic normal coordinates the leading
transverse fluctuation is a 2×3 matrix T_raw/(√m r²) in
n⊥⊗a⊥; the true quartic weight gives T_raw independent N(0,4) on
that SIX-dimensional normal space. The manifold, its product induced
metric, and Hessian are those already derived from the four compact
commutators. Using bounded continuous insertions in precisely the
same dominated middle-band and endpoint-tail proof therefore gives
the joint normal-bundle law, not just its integrated constant.
Direct expansion yields √m(z_i×z_j)=n×(a_i T_raw e_j−a_j T_raw e_i)
+o(1), since √m r²→∞ uniformly in the interior band. The displayed
H absorbs the sign and fixed right-angle color rotation in n⊥. The
twelve-dimensional rescale has unit Jacobian at every aspect ratio;
this gives the correct √V/(n_i n_j) for each selected commutator.
Completing ALL measured compact modes DX+Jc makes their exact part
Gaussian, independent of H; their remaining harmonic constant is
√m c_ij/(n_i n_j)=H_ij/√V. This proves the claimed decomposition.

There are concrete, distinct readouts. For any two color projections
v,w the corresponding ordinary 2-forms obey H^v∧H^w=0 identically,
since both have the same spacetime factor a. All measured color
vectors lie in a common plane n⊥. By symmetry
 Cov(H_ij^α,H_kl^β)=(4/3) δ_(ij,kl) δ_αβ
for ordered i<j,k<l, but Σ_ij |H_ij|²/4 is χ² with only SIX degrees,
not 18. Thus matching all pair covariances to 18 independent normals
would give the wrong law. The second moment follows from expected
rank-2 color projector 2I/3 and rank-3 2-form projector I/2, and the
norm follows from |a∧T_row|²=|T_row|² for every row. Since true finite
exact rank is 3(V−1) per color and the 21V massive boost components
are separate, the actual full fundamental loss Σ_p m(1−|τ_p|) tends
to (1/2)χ²_(30V−3). Thus a three-degree deficiency is visible in
true finite-vacuum energy as well as the +3/2 partition power; it
is invisible to an extensive-only approximation. None of this says
that local infinite-lattice physical plaquettes have a residual
constant random curvature: here its amplitude per face is O(V^−1/2).

**A continuum field benchmark, in the UV-FIRST order only.** Take
m→∞ as above, THEN let n_i/L→l_i>0 at common lattice mesh 1/L. For
a smooth periodic test two-form φ on T_ℓ, sample φ at corresponding
fractional lattice positions (use x_i l_i/n_i on rounded tori) and
form L⁻² Σ_(x,ij) φ_ij(x)·F_(x,ij). For any finite collection of
such real tests the iterated limit is the distributional field

 G_cont + H / sqrt(vol(T_ℓ)).

Here G_cont has characteristic functional exp(−2||P_exact φ||²_L²),
per color, for the closed range of the continuum exterior derivative
on periodic one-forms, zero on harmonic modes. Indeed for each fixed
nonzero Fourier index the finite difference curl projection tends
to the continuum symbol (frequency components 2π k_i/l_i); its
operator norm is ≤1, so smooth Fourier truncation or approximation
by trigonometric polynomial gives all finite-test covariances. The
harmonic Riemann sum is vol(T)^(−1/2)∫φ·H; independence persists.
This specifies a real finite-torus stochastic curvature reference
with a global NON-Gaussian harmonic sector from non-Abelian winding,
not just the extensive Maxwell coefficient nor a guessed product of
free zero modes. It is NOT the interacting SU(2)/Han continuum
measure at fixed physical size along n_i~exp(cm). No change to that
remaining open requirement. Stock 524938cd checks Plücker, norm and
dimension readouts. The conditional Gaussian and field-limit joins
are analytic.
