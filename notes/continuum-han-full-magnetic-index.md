[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact full finite-regulator negative index on a fixed PHYSICAL unit torus

For the actual all-plus k₁₂=2 magnetic critical point on unit T⁴,
all four periods N even on Han's physical scaling, the Hessian of
−log W has EXACTLY FOUR negative real eigenvalues counting multiplicity
for all sufficiently large m, modulo actual vertex gauges. These four
are the charged physical directions of the earlier construction. There
are no hidden cutoff-scale negative compact modes or noncompact
Lorentz directions. Gauge-flat and neutral toron zero directions are
not counted. No conclusion about the whole path integral follows.

## The 21V boost directions are an honest positive block, uniformly in V

In dressed compact/small boost coordinates at zero boost, every
first derivative of every compressed strand corner in any boost
coordinate vanishes, INDEPENDENT of the compact links. This is the
all-spin γ slope and compact phase derivative of the preceding note.
Consequently the log-weight Hessian between boosts and compact links
is identically zero and between distinct boost SITES identically
zero. At a stationary point the exact change of coordinates gives
Hessian congruence, so the inertia need not be recalculated in a
nonorthogonal basis of raw variables.

At central compact holonomy each physical corner's normalized
fundamental contribution to −log|τ₁| along b_v=εξ is
 (1+γ²)ε² |ξ_(v,b)−ξ_(v,a)|²/4+O(ε³).
On a near-central compact face, cycle the trace to its marked corner:
only the full compact plaquette based there multiplies its second
variation, so the Hessian error is O_γ(θ)(|ξ_a|+|ξ_b|)² even with
large individual link angles on a wrap cut. Thus uniform on smooth
physical backgrounds, θ=O(N⁻²). In the actual occupation quotient
a twice-differentiated higher-spin factor is bounded by C_γ(n+2)²
per strand: the first derivative is zero after dressing, and axial
second compression and compact rotations obey the existing magnetic
moment bound. The same bound holds for mixed directions by real
polarization. The total high-strand Casimir is ≤3d+1 for d=m−N₁;
the bounded exponentially weighted depletion and nonzero quotient
bound their total correction to the log Hessian by O(1) PER site,
not O(m) or O(V). Quadratic residuals involving only the fundamental
power give the leading m. Therefore the block at EACH site divided
by m tends in operator norm, uniformly over all physical sites, to
 (1+γ²)/2 (L_red ⊗ I₃),
where L_red is the pinned eight-slot K_{2,2,2,2} graph. Its 7 eigenvalues
are 6 (three antisymmetric unpinned pairs), 8 (two differences of
pair means), and 4±sqrt(10). The last two come from the partner of
the pinned slot c and the six equal remaining slots y, with map
(c,y)→(6c−6y,2y−c). The strictly positive scaled gap is thus
(1+γ²)(4−sqrt(10))/2, with all eigenvalues tripled by color. This
gap and exact vanishing of the mixed blocks hold even for the
near-minus sheets of the preceding fixed twisted smooth saddles,
where constants may depend on q>0. Positivity in the present
all-plus calculation does not mean the one-plane compact sector is stable.

## No extra short-wavelength compact negative modes

Here are the needed UV bounds; testing four smooth negative templates
alone does NOT prove the full index. Let a=1/N, and vary each link
by left multiplication exp(ε a w_i(x)). Norm is ||w||²_a=a⁴Σ|w|².
Let T_i act on site/left-end link Lie-algebra components by the actual
unitary one-step shift with adjoint parallel transport of the given
background, D_i=(T_i−I)/a, and d_a w with components D_iw_j−D_jw_i.
All components sit at the left vertex in this convention. The exact
infinitesimal gauge image is {D_i f}; its physical orthogonal divergence
is δ_a w=Σ D_i* w_i (irrelevant common sign). Add ||δ_a w||² to the
compact Hessian of −(log W)/m. At a finite critical point the original
Hessian annihilates all pure gauge directions, and the addition
vanishes on their orthogonal complement; hence the number of negative
directions is unchanged. The neutral Cartan block is exactly
nonnegative: it is the ordinary Abelian curl squared with positive
weights L''_{+,m}(θ_p). The Cartan/charged blocks are orthogonal by
invariance under constant Cartan rotations; it remains to test charged
vectors in this gauge-fixed quadratic form H_a.

For clarity expand the EXACT perturbed plaquette as the ordered
product of four exp(ε a X_j) followed by the unperturbed compact
plaquette, where X_j are the four signed parallel-transported link
vectors at its corners. Its first logarithmic tangent has sum ΣX_j;
its second exponential-coordinate tangent is Σ_{s<t}[X_s,X_t].
The discrepancy between ΣX_j and a(d_aw)_ij is O(a²) times the norms
of its local link vectors: the return path differs from the forward
parallel shift only by the unperturbed plaquette of curvature O(a²).
In the group-centered chart w↦exp(w)U_p, the actual radial face
loss /m has Hessian I+O(m⁻¹+a²) and first derivative log U_p times
1+O(m⁻¹+a²), in the metric |Y|²=−tr(Y²)/2. This follows from the
uniform real derivatives of the true all-spin L_+ and BCH at a
small U_p. In particular the second-tangent bracket can lower the
summed form by at most C||w||²_a. By Cauchy this gives uniform
 H_a[w]≥(1/2)||d_aw||²_a+||δ_aw||²_a−C||w||²_a.
Because plaquette angles are O(a²), the four unitary shifts satisfy
||[T_i,T_j*]||≤C a² in operator norm; hence ||[D_i,D_j*]||≤C.
Expanding curl squared plus divergence squared, commuting these
pairs once and using normality of each D_i, gives
 Σ_{ij}||D_i w_j||²_a ≤ ||d_aw||²_a+||δ_aw||²_a+C||w||²_a.
Together these give uniform discrete covariant H¹ control on a
normalized nonpositive subspace. No positive one-step transfer or
infinite-volume gauge spectral gap is used.

Discrete compactness on this PHYSICALLY fixed bundle: multiply by a
fixed finite partition of unity in smooth local gauges. One-step
transport there differs from I by O(a); ordinary lattice differences
are thus bounded in L². Piecewise constant extension and translation
telescoping give an L² translation bound C(|h|+a) on each patch,
so Rellich/Fréchet–Kolmogorov yields strong L² subsequences, agreeing
on overlaps, and weak covariant first derivatives by discrete summation
by parts. For such a subsequence the bounded-gradient, strong-L²
limit has the usual lower form inequality H_cont[w]≤liminf H_a[w_a].
More explicitly: the sum-tangent divided by a weakly tends to the
covariant curl and its difference to d_a is O(a)||w_a||_a. Gradient
squares are lower semicontinuous, as is divergence squared. In the
bracket part nearby transported components differ in L² by O(a)
from those at the same vertex; normalized Σ_{s<t}[X_s,X_t] therefore
converges strongly in L¹ to 2[w_i,w_j]. The coefficient log U_p/a²
is the actual limiting F_ij in the local frame (up to consistent
orientation), and the true radial relative factor tends to 1. This
gives precisely 2∫Σ⟨F_ij,[w_i,w_j]⟩. These steps identify the limiting
form as the gauge-fixed Yang–Mills second variation, without claiming
norm convergence of stiffness matrices on arbitrary UV vectors.

## Count the continuum nonpositive charged directions and return to the finite graph

On the unit torus B=2π, charged strength b=2B=4π. In charged complex
coordinates D_x=∂_x, D_y=∂_y+i b x. Set P=D_x−iD_y; then P*P=
−D_x²−D_y²−b, PP*=P*P+2b. Compact elliptic spectral resolution and
the lowering/raising identities give scalar eigenvalues (2n+1)b,
n≥0, with multiplicity two: Fourier expansion in the periodic y
direction shows the previously explicit two theta packets span ker P
(all coefficients fixed by their residue r mod 2). A positive P*P
eigenvalue drops by 2b under P with nonzero norm, proving no leftover
levels, while P* is inverse up to a scalar on adjacent eigenspaces.
The two free derivative directions give +(2π)²(k₃²+k₄²). The actual
linearized gauge-fixed Yang–Mills operator on the 12 circular vector
polarizations shifts the scalar result by ±2b, and by 0 on 3,4;
this is the −2 ad F_ij spin term, or follows by expanding the above
form. Only n=k₃=k₄=0 in the negative polarization is negative; NONE
is zero (4π<4π²). This is two complex, i.e. FOUR real directions.

If infinitely many large physical regulators had ≥5 charged negative
directions, take five real orthonormal vectors spanning a nonpositive
subspace. The just-proved covariant compactness gives five orthonormal
strong limits, and lower semicontinuity for each linear combination
gives a five-dimensional nonpositive subspace of the continuum charged
form, impossible since its negative index is four and it has no
charged zero mode. Conversely the four explicit smooth charged
Landau link paths already give a negative subspace at every large
cutoff. Neutral and boost blocks have no negative directions. This
proves the claimed exact index on unit physical T⁴. With other
rectangular physical lengths one has the same count times the number
of transverse Fourier momenta strictly below 2B, provided none is
exactly at threshold (and common physical mesh as before). The
marginal resonant case is intentionally not decided by this argument.
Stock 8cd79417 checks the pinned normal eigenvalues and finite count
threshold; the compactness/elliptic and all-variable Hessian bridges
are analytic, not all kernel-certified.
