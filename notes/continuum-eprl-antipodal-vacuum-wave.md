[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Both polarizations of an exact vacuum spacetime force a full refined complex EPRL saddle

The full critical point of the antipodal sixteen-cell star need not be driven by an arbitrary edge deformation. Take geodesic samples of a true smooth Ricci-flat symmetric plane wave with either polarization (or any nonzero linear combination). For every small enough *finite* cell scale h these are antipodally symmetric physical Dirichlet data; hence the unmodified 888-variable semiclassical EPRL action has the full complex saddle on its ordinary oriented lift. Its on-shell real action loss is h⁴ times a strictly positive definite quadratic form in the two wave polarizations at leading order, rather than only a normal-bundle estimate. This is an amplitude-exponent statement about a critical germ, not an assertion of a nonzero coefficient in the full real state sum.

## Rank two over all 12 symmetric exterior squared-length directions

Near the regular cross-polytope in the preceding note there are twelve independent antipodally symmetric edge data l_{ij}^{++}=l_{ij}^{--}, l_{ij}^{+-}=l_{ij}^{-+}, 1≤i<j≤4. The same even implicit-function theorem supplies the full analytic critical section on this 12-parameter neighborhood. Set q_{ij}=(l_{ij}^{++}+l_{ij}^{+-})/2, and define the stresses
 σ₁=q₁₂+q₃₄−q₁₃−q₂₄,   σ₂=q₁₂+q₃₄−q₁₄−q₂₃.
The ordinary nearby flat boundary metrics are *exactly* the codimension-two affine subspace σ=0. Necessity follows from the paired midpoint argument. Conversely solve q_{ij}=r_i+r_j under these two identities; for example r₁=(q₁₂+q₁₃−q₂₃)/2 and r_j=q₁j−r₁. A symmetric four-by-four Gram matrix with these diagonal values and off-diagonal (l_{ij}^{+-}−l_{ij}^{++})/4 realizes the data. Its Lorentz signature is unchanged locally; an analytic real frame factorization near the given invertible basis follows by the submersion V↦V^T η V, or its local matrix square root relative to the original Gram. The ordinary flat EPRL section at O=0 for paired ±v_i is then real for all ten such metric directions. Fixed exterior spins/coherent normals are the physical boundary: no extrinsic phase packet inconsistent with these varying data is being imposed.

The second derivative of the real action loss at the flat point is positive semidefinite by the joint Hessian argument of the preceding note. It vanishes on all tangent vectors to the flat ten-plane, and positivity then kills all bilinear cross terms against that plane. Every vector with σ′≠0 cannot have a first-order real full critical development by the stress identity; the strict argument there gives a positive quadratic cost for each such vector. Therefore the rank is precisely two and the induced form Q_E on this two-dimensional physical stress space is positive definite. Its eigenvalues are not assumed equal. One modulus alone measures Q_E, not the relative signs of both polarizations.

## Sample genuine geodesic distances, not a Regge length ansatz

In the usual Brinkmann coordinates take
   ds²=−2 du dv+dX²+dY²+[a(X²−Y²)+2b XY]du².
The transverse profile matrix H=[[a,b],[b,−a]] is constant and trace-free; R_{u i u j}=−H_{ij} and Ric=0. Conversion of the flat tangent coordinates at the origin is u=(t−z)/sqrt(2), v=(t+z)/sqrt(2). The spacetime map (u,v,X,Y)↦(−u,−v,−X,−Y) is an exact isometry and has derivative −I at the origin; this does not depend on an approximate symmetrization of the data. Shoot geodesics to exp₀(±h v_i) with the four *actual rational launch rods* of the sixteen-cell certificate. For sufficiently small h all points and connecting geodesics stay in a common convex normal neighborhood, and their normalized boundary metrics remain physical. The squared geodesic lengths divided by h² obey precisely the antipodal symmetry at every h.

The Riemann-normal metric expansion integrated on the straight unperturbed endpoint chord gives
 l_{ij}^{sr}=Q(sv_i−r v_j)−(h²/3)R(v_i,v_j,v_i,v_j)+O(h⁴).
The correction is independent of s,r since both signs enter twice. Straight-chord first variation vanishes at zero curvature with fixed endpoints, and antisymmetry removes the moving chord coordinate in R(w,v_i+τw,w,v_i+τw). The analytic exact central isometry makes normalized lengths even in h, hence the stated fourth-order remainder. With w_i=v_i^t−v_i^z and p=w_i v_j^x−w_j v_i^x, r=w_i v_j^y−w_j v_i^y, the first correction is [a(p²−r²)+2bpr]/6. Substituting the four actual rods gives
  (σ₁,σ₂)^T = h² M(a,b)^T+O(h⁴),
  M=[[-51967/393216,1/96],[45823/393216,1/96]],
  det M=−48895/18874368 ≠0.
Thus no nonzero vacuum polarization is blind to the full saddle on this actual ball. If I(h)=−Re S_*(h), with the flat base action normalized as before, then
   I(h)=h⁴ Q_E(M(a,b))+O(h⁶),  Q_E(M(a,b))>0 for (a,b)≠(0,0).
This also follows by factoring the loss through the transverse stresses to second order; along the flat locus the real first derivative vanishes. A joint scaling λh⁴→L>0 gives a finite nontrivial exponential at this genuine full critical point. No global intersection number, absence of competing saddles, quantum recovery of Einstein dynamics, or complete continuum spin-foam amplitude follows from this finite-geometry bridge.

Lean EPRLAntipodalVacuumWave kernel-checks both Riemann stress rows from the physical launch rods, their determinant and spectral injectivity, and the flat Gram inversion identities. The script independently rebuilds the rank-two mapping. Vacuum equations, geodesic expansion and the original action's saddle analysis are analytic.
