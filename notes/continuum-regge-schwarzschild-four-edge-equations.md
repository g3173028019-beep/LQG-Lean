[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The full independent four-dimensional Regge vacuum Euler test on Schwarzschild

The last Lorentzian prism construction gave actual 4D curvature, but
matching smooth tensors does not necessarily imply small normalized
Euler forces for independent Regge edges (the charged 3D body example
already demonstrated the logical distinction). On the nonflat vacuum
Schwarzschild exterior the new 4D test passes **edge type by edge
type**: all seven time-slanted vacuum Euler rows vanish exactly at
each mesh, all seven horizontal rows tend strongly to zero at O(h),
and the single vertical row does so as well. There are 15 independent
squared-length orientations per interior hypercell, not only ten
continuum metric tests. This is an honest consistency result on
specific curved data, not an existence theorem for a nearby solution
making all 15 finite 4D equations exactly zero.

Use the original simultaneously solved neutral constraint, lapse and
body variables on a compact positive-lapse static exterior, with its
real 4-simplex mesh at τ=λh. Write S₄ for the Lorentzian Regge action
(half scalar convention). Compactly supported *individual edge*
variations do not affect boundary terms; Lorentzian Schläfli gives
δS₄=Σ_timelike ε δA−Σ_spacelike θ δA, where ε is the rotation around
a timelike hinge and θ the measured boost around a horizontal
spacelike hinge, with the signed convention of the prism note. This
is the unrestricted variation in each independent squared edge;
the variation is not constrained to preserve the prism ansatz.
At the point at which we evaluate the equations all other hinges are
flat, so only these two families contribute. All estimates below are
for stars wholly inside the spacetime domain.

## Slant: an exact cancellation, not just zero momentum of the continuum

For a given spatial e=(i,j), put s=l_e², n=N_i, m=N_j. Its time
worldsheet is a flat timelike trapezoid comprising two genuine
triangular 4D hinges with the SAME spatial rotation ε_e(g_tilde).
Their shared slant squared length is w=s−τ²nm. The lower triangle
uses squared edges u=s, v=−τ²m², w; the upper uses the same u,w
and v=−τ²n². Reverse ordering merely exchanges endpoint labels.
The two true areas are A_m=τ m l_tilde/2, A_n=τ n l_tilde/2,
l_tilde²=s+τ²(m−n)²/4. Direct Lorentz Gram differentiation gives
 16 A²=(u+v−w)²−4uv,
 16A (A_u,A_v,A_w)=(u−v−w,v−u−w,w−u−v).
Their two slant derivatives are +τ(m−n)/(8 l_tilde) and its negative,
so the slant Euler force is exactly zero, including nonconstant lapse
and nonzero curvature. No horizontal hinge contains this slant and
no other nonflat timelike sheet has the same two projected endpoints.
This accounts for every one of the seven slant orientations (axes,
face diagonals, body diagonal). It is a real Regge variation holding
the other lengths fixed; it would not follow just by varying a
shift set equal to zero in advance.

## Horizontal and vertical exact formulas

An interior horizontal edge belongs to its sheet on each adjacent
time slab. In each, one of the two timelike triangles contains it;
each contributes ∂_u A=τ(n+m)/(8 l_tilde). It also belongs to its
original spatial triangles F in the common spatial slice. Thus
 (1/τ)∂_(s_e horizontal) S₄
  = Nbar_e ε_e(g_tilde)/(2 l_tilde_e)
      − Σ_(F⊃e) (θ_F/τ) ∂_(s_e) area_g(F).
The area derivative is evaluated with the other spatial squared edges
on F fixed. The exact 3D formula from the independent-edges note has
the same expression with ε_e(g)/l_e and j_F instead. For τ=λh we
already proved ||ε_e(g_tilde)−ε_e(g)||_(local cell L²)=O(h³),
l_tilde/l=1+O(h²), and θ_F/τ=j_F[1+O(h²)] with ||j_F||₂=O(h).
Intrinsic ∂_(s_e)area is bounded on all these spatial shapes.
After normalizing by 2h²/(h³τ), each 4D horizontal Euler row therefore
equals its corresponding normalized 3D row plus O(h) in cell L².
For vacuum Schwarzschild all seven of the latter tend O(h) to zero.
This also identifies, rather than hiding, the horizontal part of the
limiting nonzero curvature force on nonstatic vacuum initial data.

For the single time edge at i let v_i=−τ²n². For each incident
spatial e exactly one of its timelike triangles contains that time
edge, and no horizontal triangles do. The same independent area
derivative now gives exactly
 −2τ n ∂_(v_i) S₄
    = Σ_(e=(i,j)) ε_e(g_tilde)
        [l_tilde_e/2 − τ²(m²−n²)/(8 l_tilde_e)].
The leading term replaces the true original conformal constraint
K_i=Σ_(e∋i) ε_e(g) l_e/2. Replacing ε and l costs O(h⁴) in cell
L² before dividing by h³. The second term does as well:
|m−n|=O(h), l_tilde comparable to h, and ||ε||₂=O(h²).
The original independent lapse equation gave exactly K_i=0 at the
vacuum coupled solution, including its actual solved body shapes;
multiplicative conformal coordinates still generate the same K_i.
Consequently this normalized time edge force divided by h³ is O(h).
At fixed τ/h and n bounded away from zero this is equivalent up to
a bounded invertible factor to normalizing a dimensionless squared
time-edge variation by the physical four-cell volume, like the
spatial and slant rows.

On bounded spacetime interiors the row estimates hold also with
four-volume-weighted cell L² norm, by time translation. The action,
the real nonzero tidal curvature and the seven exactly vanishing
slant rows all belong to one and the same Lorentzian simplicial
spacetime. The charged fixed-flux action has additional independent
matter variations; the vacuum slant statement must not be relabeled
an Einstein–Maxwell all-row theorem. Stock a1b6d043 verifies the
actual timelike Gram determinant, three independent area derivatives,
and slant/horizontal/vertical combinations. Schläfli geometry and
analytic row convergence remain distinguished from the core proof.
