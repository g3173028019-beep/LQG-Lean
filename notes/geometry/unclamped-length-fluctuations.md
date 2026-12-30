[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Fluctuations in the unregulated Bianchi length (four arbitrary spins)

Under the nondegenerate closed coherent scaling in generic-four-spin-volume.md,
write k for the spin scaling and suppress face indices. Put F_i=J_i/k,
q=f_i·(f_j×f_l)≠0, v_i=f_i, and define the smooth positive length symbol
 l_ij(f)=sqrt(3κ) |f_i×f_j| /sqrt(|q|).
Nonzero q implies every pair used in a nondegenerate tetrahedron is nonparallel.
The actual unregulated length satisfies
 sqrt(k) [L_ij/sqrt(k)−l_ij] ⇒ N(0,C(grad l_ij,grad l_ij)),
with the same ordered Gauss-projected C as in coherent-shape-central-limit.md.
The units here matter: L_ij−sqrt(k) l_ij itself has finite, not vanishing,
absolute noise. This strengthens convergence of the normalized length in
mean square. Ordered leading joint moments with the noncommuting length,
area-dot and oriented volume observables follow the same Wick rule, not a
joint classical measurement assertion.

Why the delta method applies to a noncommuting inverse sandwich:
X_k=Q/k³ and Z_k=R_k W_k R_k have polynomial operator norm, not uniform in
k; R_k is the Moore–Penrose inverse of normalized Bianchi volume with its
zero eigenspace mapped to zero, ||R_k||=O(k). On *every* bounded-degree
invariant-polynomial perturbation B(F)ψ_k, (X_k−q)^r costs O(k^(−r/2)).
Taylor-localize each R near q to accuracy O(k^(−M)) as in the preceding
note, choosing polynomial degree and tail moment separately for the requested
M. In any finite product of R,W and F-polynomials, replace the R's one at
a time starting from the right: the factors on the right are then exact
bounded-degree polynomials, and multiplying by the original remaining
factors on the left costs only a fixed power of k. This gives arbitrarily
accurate ordered polynomial approximation on the prepared state, including
on B(F)ψ_k. In particular ||(Z_k−z)^h B(F)ψ_k||=O(k^(−h/2)), z=r(q)^2 w>0:
the replacement polynomial has symbol z exactly, and all its nonconstant
terms have at least one centered insertion. The same local-Taylor estimate,
now for sqrt(Z) near z and a global O(k) bound, extends the approximation
to each outer square root, with ||Z||=O(k²). Replacements across multiple
types are justified by working from the right, first replacing a right
outer root by its polynomial in Z, expanding those inner Zs completely
to polynomials in F, then moving to the next root. Thus any fixed product
of centered rescaled lengths differs, in its physical ordered expectation,
from the corresponding bounded-degree centered invariant polynomials by o(1).
At the level of the first derivative, the W and two R factors give
d(r²w)=r²dw+2rr' w dq; after the square root this is exactly d l.
The established coherent polynomial CLT finishes. Tightness and moment
uniqueness give the one-observable distributional statement.

## Regular tetrahedron, j_i=k/2

For dimensionless f_i=n_i/2 the common L=|f|²=1/4, D=f_i·f_j=−1/12,
w_0=|f_i×f_j|²=L²−D²=1/18 and |q|=1/(6sqrt(3)).
Thus l²=sqrt(3)κ in this Bianchi convention. On the reduced fixed-area
shape plane d q=0 at regularity: q²=L³+2xyz−L(x²+y²+z²) for
x=D01,y=D02,z=D12, and closure gives x+y+z=−L, so dq² is proportional
to dx+dy+dz=0. The same first-order relation holds under the projected
CLT despite quantum finite-area shifts: each J_i²/k² equals L+O(1/k)
EXACTLY, and the infinitesimal shape closure directions are projected out.
Hence d l_ij=(3/2)l dD_ij. From the actual checked pair covariance:
 Var(L_ij−sqrt(k)l) → sqrt(3)κ/8,
 SymCov(adjacent lengths) → −sqrt(3)κ/16,
 ImCov(adjacent, chosen order and positive orientation) → 3κ/16.
Opposite edges have identical leading fluctuations, not six independent
Gaussian noises. The sum over the three independent edge classes has
zero leading noise, and the ordered adjacent pair saturates the leading
Schrödinger–Robertson bound. No extrapolation to a generic kinematic
state, finite-spin saturation, or a claim about a gravitational clock.

Source cross-check: four-valent volume gaps were already proved in
[Brunnemann–Rideout (2007)](https://arxiv.org/abs/0706.0469). The present
value of the gap argument for this project is a reproducible sufficient
bound feeding the previously unresolved Moore–Penrose length tail, not
a first-ever proof of a four-valent volume gap.
