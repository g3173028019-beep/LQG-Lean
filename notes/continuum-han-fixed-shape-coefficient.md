[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact four-holonomy coefficient of the true finite lattice box, not just its power

Hold the four even microscopic periods n_i fixed, V=Π n_i. Write Δ_C
for the ordinary periodic scalar lattice graph Laplacian, with its one
zero mode omitted in det' (parallel oriented edges counted also for
period 2). Let Z_ex,C(q)=Σ_{f∈im d₁(Z₂)}q^{|f|}, counting each exact
periodic central plaquette flux ONCE; P(q) is its large-volume relative
pressure. Define c_K=1/(16π²), B_γ as in the bulk counterterm note,
 D_loc=B_γ c_K³ (8π)^{9/2},    a_*=(512π)^(-1/2).
Then in the original real signed face-normalized integral,

 lim_m Z_m(C) m^{15V−3/2}/log m =
   K_C = a_* D_loc^V · Z_ex,C(q) · V^{3/2}/(det'Δ_C)^3.

Consequently the ACTUAL pressure-independent shape has the achieved
coefficient lim m^{45/2}(log m)^15 R_C(2C)=K_(2C)/K_C^16; all
local γ and Haar rates in D_loc cancel exactly. This is a full
constant on each fixed lattice box, not a fixed physical box at
Han's exponentially increasing lattice periods. The prior explicit
two-sided comparison remains the only claimed uniform statement for
varying n_i. It is unsafe to substitute n_i~exp(cm) in this formula.

### The true compact winding angle has a logarithmically uniform scale

On the true normalized signed state, let r be the maximum distance
of the four actual axial-winding links to their nearest SU(2) center
(after the genuine gauge change; arbitrary bounded distance convention
outside the central chart). Then
 −log r/log m ⇒ Uniform[0,1/4].
Use either the max radius or any equivalent Frobenius norm in the
small four-holonomy chart. Thus an ordinary one-scale quartic
rescaling cannot recover the finite-volume winding law; the entire
interval of powers matters. Global microscopic sign defects at fixed
volume are exponentially small, so the limiting law is positive.

### Linearized exact cochains and their harmonic obstruction

From continuum-han-four-toron-shape.md use Haar coordinates on the
r₀=3V−3 selected plaquettes and four winding links. On the dominant
central winding chart use algebra coordinates exp(i h·σ/2). Temporarily
write X for the selected plaquette angle columns. The integer matrix
D: R^r₀→R^{6V} reconstructs the periodic exact LINEARIZED curl from
the selected faces at trivial winds; on its own pivot rows it is I.
Its image is im d₁: varying all compact tree-gauge edges differentiates
the actual Abelian periodic curl, the four wind columns are closed, and
the selected coordinates span all remaining ranks. The same argument
over the integral lattice works by the unimodular triangular word
reconstruction, so D is an INTEGRAL lattice basis of im d₁(Z).

At zero selected faces the only remaining nontrivial exact plaquette
words are the double wraps [H_i,H_j]. Uniformly as |h|≤r→0 their
algebra angle is −h_i×h_j+O(r |h_i×h_j|), not just O(r³). For example
exp(X)exp(Y)exp(−X)=exp(Ad_exp(X)Y), with
 Ad_exp(X)Y−Y=[X,Y]+O(r|[X,Y]|); multiplication by exp(−Y) and its
local logarithm have derivative I+O(r) on these differences. An
arbitrary selected-face displacement adds D X to all plaquette angles
with error O_C(r|X|+|X|²) by smooth finite word reconstruction.
Thus on bounded scaled cost, the compact action is
 (m/8) ||D X + Jc||² + o(1), c_ij=−h_i×h_j,
where J puts c_ij on ij double-wrap faces. Such a periodic two-cochain
is closed and has its sole ij-period c_ij. Its orthogonal complement
to exacts is the unique harmonic constant in that plane,
 c_ij/(n_i n_j); this also follows by Fourier transform, since at
nonzero momentum every closed cubical two-form is exact. Gaussian
completion therefore yields per color the normal prefactor
 (8π/m)^{r₀/2}/sqrt(det(DᵀD)), and residual energy
  (m/8) Σ_{i<j} V/(n_i n_j)² |h_i×h_j|².
This completes the ACTUAL normal modes, including their center shift;
freezing selected plaquettes at I instead would give a wrong aspect-
ratio and wrong harmonic weight. Set h_i=n_i V⁻¹⁄⁴ z_i. The effective
quartic becomes (m/8)Σ|z_i×z_j|² and its twelve-dimensional Jacobian
is exactly one (Πn_i=V). The maximum norm of winding coordinates and
the Frobenius norm of z differ only by fixed factors for this box.

### The marginal winding sphere and the exact normalization

For a real 3×4 matrix z of four columns let S(z)=Σ|z_i×z_j|². On
its unit Frobenius sphere S¹¹, the zero locus is the smooth rank-one
manifold N=(S²×S³)/simultaneous antipodes. Its induced metric is the
product unit metric and vol(N)=4π³. Every rank-one direction is an
SO(3)×SO(4) rotation of the standard matrix with top-left entry 1.
At that point the six normal coordinates are precisely the lower
right 2×3 block Y. S=|Y|²+O(|Y|³) in an orthonormal surface chart;
in the unnormalized normal slice the remaining terms are exactly the
three squared minors of Y. Consequently by smooth tubular coordinates
and compactness, the angular integral as M→∞ is
 ∫_(S¹¹) exp(−M S(ω)/8)dω ∼4π³(8π)³ M⁻³.
For Frobenius radius R, M=m R⁴ and the radial volume is R¹¹dR.
On m^(-β₂)≤R≤m^(-β₁) with 0<β₁<β₂<1/4, the resulting integral is
 ∼4π³(8π)³ (β₂−β₁) m⁻³ log m.
The full coefficient, after all logarithmic decades, is therefore
 π³(8π)³=512π⁶; polar coordinates on the compact SU(2) group have
NOT supplied an additional (4π) per angle because they are already
accounted in the rank-one manifold and algebra Lebesgue measure.

Limit justification relative to the true, non-Abelian spin action:
on the middle radius band, first bound |√m X|, |√m c| and the 21V
scaled boosts by K. The uniform O_C(r) relative commutator remainder
and ordinary analytic finite-word estimates above imply o(1) errors
in the exponent there. Actual boost/compact dressing, the original
central high-spin ratio and Haar expansions then give the real finite
Gaussian action with prefactor B_γ^V and the indicated local q weights;
this is on the original integral, not independently chosen matrix
integration. Removing these K cutoffs costs at most C exp(−cK²)
times the leading order using the preceding true simultaneous caps,
fixed-box comparison to selected angle squares and commutator costs,
and its dyadic upper at a reduced positive coefficient. The shifted
Gaussian completion has bounded shifts on bounded √m c. Let K→∞.
For R above or below the middle band, the per-dyadic-shell bound from
the preceding note gives a fraction ≤C[β₁+(1/4−β₂)]+O(1/log m) of
the total scale. The anticommute stratum and R≥fixed both contribute
no log. Send β₁↓0, β₂↑1/4. This proves both the full constant and the
uniform log-scale law, without assuming expansions remain uniform at
the central cone tip or along a generic order-one toron.

After compact tree gauge the 3V+1 surviving physical SU(2) variables
supply c_K^(3V+1) in local center charts. Their central bits classify
exact periodic plaquette fluxes counting 2⁴ flat sign holonomies per
flux; vertex gauge multiplicity was already removed. Odd SU(2) lifted
projective sectors necessarily have a nontrivial central commutator
and are subleading by the earlier anti-sector estimate. The signed
sum on the dominant chart is exactly 16 Z_ex,C(q) in the limit, as
the total central-face parity is even. χ_m(t)→q in absolute value;
its sign never changes this even product. Combining the three colors,
boosts, true central bits and twelve-dimensional winding coefficient
thus initially gives
 16 Z_ex,C(q) B_γ^V c_K^(3V+1) (8π)^(3r₀/2)
       × (det DᵀD)^(-3/2) × 512π⁶.

To simplify the cofactor, the product of nonzero eigenvalues of
periodic d₁* d₁ is (det'Δ_C)^3, by the true three curl directions
at each nonzero k. Projecting the unit edge lattice onto the
complement of its primitive integer kernel gives covolume inverse
to that kernel's covolume (extend a primitive lattice basis to a
unimodular full basis and split orthogonally). Kernel closed integer
one-cochains are integral gradients plus four winding classes. The
squared covolume of gradients is the scalar graph-tree cofactor
(det'Δ_C)/V, by deleting an anchored vertex column. The four unit
integer periods project to constant one-forms with Gram determinant
Π(V/n_i²)=V². Hence kernel covolume²=V det'Δ_C and the squared image
covolume det(DᵀD)=(det'Δ_C)²/V. Substitution yields K_C above;
16·512π⁶·c_K/(8π)^(9/2)=1/sqrt(512π). This explains why the bulk
continuum determinant was −3I₄ rather than −(9/2)I₄ without invoking
a nonlocal measure by hand. Stock b320ae4b checks the six-normal
quartic Hessian and cofactor algebra; the complete finite coefficient
and limiting law are analytic joins, not kernel certificates for all
Haar integral operations.
