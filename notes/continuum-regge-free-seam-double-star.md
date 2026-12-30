[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine free interior seam: curved nonlinear metric vacuum and eight local interior apexes

CP16 continuum #336. Scope: original Lorentzian Regge geometry, the metric stationary phase of the original EPRL amplitude. This is a constructive genuine refinement with a new free interior length and no inserted internal metric/area fixing. It does not establish absolute convergence of the new bare independent-spin sum, complex EPRL saddle dominance or a fixed-G continuum.

## Native geometry and precise source

Let A=(0,0,0,-1), B=(0,0,0,1); the four rim vertices V1,...,V4 are the ordered unit square on the xy axes at t=z=0. Set
\[
 C_+=(1/1024,1/7,1/5,1/11),\qquad C_-=\mathrm{diag}(-1,1,1,1)C_+ .
\]
The eight oriented coarse four-simplices are ABC_+V_iV_{i+1} and ABC_-V_iV_{i+1}, indices taken cyclically. Each side is triangulated from its actual shared spacelike three-ball AB*C4. The four common tetrahedra now lie in the bulk. The physical edge AB really is internal: no exterior tetrahedron contains it. The genuine outer source is the squared length AV1, originally 2, perturbed to 2+s. Keep every other exterior edge squared length fixed. Keep AB's squared length x free, initially 4.

All parent tetrahedra are strictly spacelike by Sylvester's criterion and each parent four-simplex has nonzero Lorentzian Gram determinant. These conditions are open. At s=0 the two sides embed as a flat triangulated Lorentzian four-polytope with exactly the same induced shared lengths and coherent oriented boost gluing. There are eight coarse cells, 16 exterior tetrahedra, one true free inner metric edge and six interior triangular hinges: ABVi (four newly internal interface hinges), ABC_+ and ABC_-. Both relative signs of an oriented common action convention are irrelevant to stationarity, provided they are used consistently at every cell.

## Actual unconstrained equation and strict nonzero curvature

Let F_t=(u+v+w)^2-2(u²+v²+w²), where u,v,w are its squared physical side lengths, and A_t=sqrt(F_t)/4. The fixed-boundary Regge action is the original signed boost-deficit action with its exterior boundary term. By the Lorentzian simplex Schläfli identity the only interior equation is
\[
 E(x,s)=\sum_{t\supset AB} \partial_x A_t(x,s)\epsilon_t(x,s)=0 .
\]
The complete interior geometry is not defined by independent spin derivatives. Geometric derivatives in the admissible real branch are analytic, with zero deficits at flatness.

Here is an independently reproducible exact rational Hessian calculation. For one cell write T for the edge-row matrix with first vertex the origin, g=diag(-1,1,1,1), G=TgT^t, N=[-1,-1,-1,-1; I_4], nu=NG^{-1}, M=nu N^t. For actual global edge squared-length differentiation, dG_{ij}=(du_{0i}+du_{0j}-du_{ij})/2, D=nu dG nu^t. If a,b are vertices opposite triangle t, differentiation of the signed normal boost, with the same orientation convention in every incident cell, gives
\[
 \sqrt{F_t}\,d\epsilon_{t}= \sum_{\sigma\supset t}2|\det T_\sigma|
 \left[D_{ab}-\frac{M_{ab}}2
 \left(\frac{D_{aa}}{M_{aa}}+\frac{D_{bb}}{M_{bb}}\right)\right].
\]
This is the oriented rapidity derivative: it follows by differentiating normalized timelike normal inner products, using the two-by-two normal Gram determinant to eliminate the normalization factor. Every relevant tetra Gram determinant is positive, so the denominator is nonzero and no null normal is used. Combining with dA_t gives the raw Hessian contribution
\[
 \frac{|\det T_\sigma|}{4}\frac{2(u+v+w)-4u}{F_t}
 \left[D_{ab}-\frac{M_{ab}}2
 \left(\frac{D_{aa}}{M_{aa}}+\frac{D_{bb}}{M_{bb}}\right)\right],
\]
for the row with u=AB. At flatness no (d²A)epsilon term survives. The script evaluates the exact rational derivatives over every native cell and all six interior hinges. It finds
\[
 E_x(4,0)=-144751870721/607129600,\quad
 E_s(4,0)=144751870721/1214259200 .
\]
Consequently ordinary real analytic implicit function theorem produces one locally unique x(s) with E=0, x(0)=4 and x'(0)=1/2. This is genuine nonlinear stationary metric variation: there is no free-edge external source and no postselected solution imposed by hand. The exact differentiated signed deficits after solving this equation, weighted by sqrt(F_t), in the seam order are
[
 (16384/7, 36864/77, 16384/7, 36864/77).
]
The two extra hinges ABC_+ and ABC_- have zero first derivative on this particular source. Hence for all sufficiently small nonzero s all four new interface deficits are nonzero, while the native vacuum equation holds exactly. At flatness the ABVi hinges have ∂_x A=0, so it is unsurprising that nonzero individual hinge derivatives can coexist with the metric stationarity equation; nonlinear stationarity is guaranteed by the IFT, not by setting those area derivatives to zero at finite s.

## Genuine many-apex nonlinear refinement of the solution

Stellar subdivide each of the eight actual coarse four-simplices separately at its affine barycenter, hence at eight distinct true interior vertices. Each parent can be realized in its own Lorentzian tangent model, continuously from the explicit flat parent, because its signed Gram matrix remains nondegenerate with Lorentzian signature. Face metrics agree, and the barycentric new lengths are computed from this same parent simplex, not from independent exterior shape guesses.

The script checks exact rational strict spacelikeness of every new tetrahedron and nonzero Lorentzian volume of each of the 40 new four-simplices at the common flat reference. These persist for sufficiently small s. Positive barycentric weights give a genuine subtriangulation of each oriented parent. All original boundary tetrahedra are preserved exactly. Each old triangle remains a triangle with the original length and area. Its signed normal-plane boosts from the subcells of a given parent add to precisely the old parent's boost. Indeed in the two-dimensional Lorentzian normal plane a face normal is oriented by the same continuous parent branch; rapidities between successive normals add, including orientation reversal where necessary. Each new triangle lies in a single flat parent and the closed signed normal-plane chain telescopes to zero deficit. Therefore the original coarse deficits on all six old hinges remain unchanged, and **all 80 new interior triangle deficits are exactly zero**. No approximation is made in this statement.

There are 41 true interior edges: AB and five spokes per new apex. For every spoke, every incident interior triangle is a new zero-deficit triangle. The exact stationary Regge equation follows immediately. For AB, the old six interior triangles give exactly E(x(s),s)=0 with the same area derivatives, and every extra term is zero. Thus the eight-cell vacuum has an explicit forty-cell genuinely locally refined vacuum with **all 41 original fine interior equations solved**, four nonzero old curvature hinges, and strictly nonzero simplex volumes. The new local point coordinates can be varied within the admissible interior of each parent while staying nondegenerate; this is a genuine family with local flat-placement zero directions, not a claimed nondegenerate Hessian.

This is a stronger local refinement interface than merely adjoining balls along a single outer tetrahedron: the seam has become a dynamical physical metric edge, and its new internal curvature is nonzero. The exact classical equations, including all new free edge directions, are those obtained by varying the fine action, not just a pullback variation. The solution itself is constructively inherited from the coarse branch. This does not prove that every fine stationary geometry is a stellar refinement, nor does it prove arbitrary repeatedly refined shape regularity.

## Independent 24-cell double star and comparison of genuine linear response

The finer earlier twelve-cell cone geometry can also be used on both sides. Choose W=(0,1/10,-1/13,1/9), O_+=(C_++2W)/3 and reflect it for O_-. The common AB*C4 interface becomes internal, giving 24 simplices, 15 independent real interior edges and 42 interior triangle hinges. Every original tetra is strictly spacelike and each simplex is nondegenerate.

The exact 15-by-15 flat metric Hessian is symmetric. The eight columns obtained by independently moving the two interior apex coordinates lie exactly in its kernel. Fixing the four spokes to A,B,V1,V2 on each side for the linear gauge yields an invertible 7-by-7 physical block. Its rational matrix is checked directly; modulo 1000003, the block determinant is 106479, with block-diagonal entries (981757, K0, K0), det K0=915967. Every rational denominator used in the residue has an inverse mod the stated modulus. The real exact seam entry is approximately -749.420248446978, distinct from the coarse Hessian. Hence there are no additional flat linear null modes. Solving all 15 equations at first order for the same true exterior AV1 source yields x'(0)=1/2 and the same four signed seam curvature derivatives above. Other inner triangle first derivatives vanish for this source. This is a true linearized statement on this fixed 24-cell complex; it is not an IFT claim in the eight zero directions. The actual nonlinear result is the separate constructive forty-cell stellar refinement just given.

The absolute-complete independent-spin EPRL sum on the forty-cell complex is **not** yet proved; in particular the internal apex links include local vertex graphs that are not covered by the earlier one-boundary-tetra K4 estimates. The existence of the real curved metric saddle is not the existence of a nondegenerate real independent-spin EPRL saddle at fixed gamma. Any actual complex stationary-lift argument has to retain the free flat-placement directions and the complete unmeasured spin/tetrahedron sums. The result does not claim proper-time propagation, a fixed-Planck noncollapsed limiting measure or a theorem of global continuum dominion.
