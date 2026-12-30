[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True separated-boundary Hamilton–Jacobi response preserved under exact rim subdivision, with the original local EPRL phase

CP16 continuum #348. Strengthen the actual metric refinement interface #345 from equality of all interior equations to equality of the **whole signed Regge principal action including the true exterior boundary term**, hence of the actual pulled boundary covector and mixed nonlinear response. On the original coupled three-arm D*C6 geometry, compute a nonzero on-shell mixed boundary response between two separated genuine exterior lengths with no original four-simplex containing both. Thus this physical mixed Dirichlet-to-Neumann reading is mediated by the genuine interior length equations, not a direct local boundary term. It is exactly preserved under arbitrarily many compatible genuine affine rim subdivisions; the original complete EPRL amplitudes exist on all those finite complexes, and the true local complex saddle's critical-phase mixed response has this nonzero leading metric term. This is a stationary boundary-response/progagator interface, not a Lorentzian proper-time evolution or global saddle-dominance theorem.

## Full signed boundary action, not only interior equations

Take the genuine regular original D*C_m metric chart and affine boundary rim-edge split of #345, with compatible exterior injection y'=L y (a linear map in squared lengths, including old exterior coordinates and the new \((1-t)a+t b-t(1-t)c\) cross-length relation). The old free inner squared lengths x are the entire true set of independent native interior metric variables on both sides. At every admissible nearby x and compatible exterior y the old local parent metrics subdivide exactly, and the old genuine interior hinges keep their area and signed deficit. Every new actual inner hinge d*U lies in an old matched spacelike internal tetrahedron and has signed deficit identically zero, as proved in #345. Thus the entire bulk Regge action is unchanged.

Check also every true exterior boundary triangle. The boundary of the actual join is ∂D*C_m, so its triangles are of exactly two types: a true boundary base edge e joined to one rim vertex, or a true base boundary vertex a joined to one rim edge. At an old triangle of the first type, the relevant boundary tetrahedral hyperplanes are unchanged by the genuine edge split (a sub-tetra of an old spacelike boundary tetra has exactly the parent's hyperplane). The old oriented exterior normal-plane boost is therefore unchanged, and the area remains unchanged. The second type with old rim edge VW is divided into the two actual triangles a*VU and a*UW. Each has exactly the two old oriented boundary hyperplanes, so its true signed boundary boost equals the old one, with the same geometric orientation and branch. Their areas are t and 1−t times the old triangle area because the inserted point is affine on its actual spacelike triangular edge. Hence the sum of their area times signed boundary boost equals the old contribution. New exterior triangles e*U of the first type lie inside one old boundary tetrahedron e*VW; the two induced adjacent exterior tetrahedra share its same actual oriented hyperplane and have zero exterior boost. This statement uses the signed Lorentzian exterior boost convention with vanishing angle on a smoothly continued single plane, not an unsigned Euclidean exterior angle. Every other actual exterior hinge is unchanged. Thus the complete true bulk-plus-exterior Regge action obeys
\[
 S_{\rm ref}(x,Ly)=S_{\rm old}(x,y)
\]
on the genuine compatible metric chart. A fixed overall action sign convention is the same as in the actual signed normal derivative replay; a convention-dependent common boundary phase is fixed consistently. The new exterior lengths are actual independently variable source coordinates of the refined native metric chart in general; the equality only uses the stated specific compatible injection. No true interior metric variable is externally fixed or dropped.

At a regular nondegenerate original vacuum x_*(y) with interior Hessian K invertible, the actual refined metric implicit solution agrees at compatible y': x'_* (Ly)=x_*(y), by the exact all-x equation equality and local uniqueness from #345. Define the actual signed on-shell principal actions
\[
 W(y)=S_{\rm old}(x_*(y),y),\qquad
 W'(y')=S_{\rm ref}(x'_*(y'),y').
\]
The full nonlinear equality is \(W'(Ly)=W(y)\). In particular the true conjugate boundary covector (derivative in physical exterior squared-length coordinates) pulls back exactly:
\[
 L^t\nabla W'(Ly)=\nabla W(y),\qquad
 L^t D^2 W'(Ly)L=D^2 W(y).
\]
There is no extra derivative of the exterior injection in the second identity because the injection is the exact linear affine-square-length relation. This is the actual Dirichlet-to-Neumann action response, not merely the bulk Hessian or a guessed fixed boundary phase. In the ordinary first-derivative formula the inner x variation vanishes on the truly stationary metric branch, so its covector has precisely the original physical exterior normal/area response. The equality applies to the whole real analytic branch and every compatible genuine exterior variation.

## Exact physically nonlocal mixed boundary response on the real coupled branching vacuum

Use the genuine 24-cell D*C6 geometry and its exact 3-by-3 interior length Hessian K from #339. All three physical free inner diagonals are actual independent lengths. Choose exterior squared-edge coordinates y1 for source (0,1) in the first actual leaf and y2 for (4,5) in the third actual leaf. Both are true exterior edges. **No original four-simplex contains both of them** (native incidence kernel checked). Since the colorless true scalar Regge action is a sum of local per-simplex wedge terms and local hinge area terms, and a native hinge could not contain both these disjoint edges, the direct fixed-inner mixed derivative \(S_{y_1y_2}\) is identically zero. This includes the possible d²A times nonzero signed exterior-angle terms: no single exterior hinge area involves these two edges. We do not incorrectly discard boundary-angle terms at a flat interior.

By exact differentiation of the full true inner metric stationary equations, \(x_{*,y_1}=-K^{-1}r_1\), with \(r_a=S_{x y_a}\). The actual on-shell cross response is therefore
\[
 W_{y_1y_2}
 =S_{y_1y_2}-r_2^tK^{-1}r_1
 =r_2^t x_{*,y_1}.
\]
Here r1 contributes directly only to the first genuine inner diagonal, and r2 only to the second genuine inner diagonal, by actual incidence; the other two row terms are exactly zero in each case. The independently saved exact rational SymPy replay extends #339's complete original raw Hessian calculation (leaving its previous file byte-exact). For the flat embedded reference the modular residues at modulus 1000003 are
\[
 r_1=(114485,0,0)^t,\qquad r_2=(0,968439,0)^t,\qquad
 x_{*,y_1}=(587586,1086,611654)^t.
\]
All denominators are checked invertible in the exact modular replay, and hence
\[
 W_{y_1y_2}\equiv721601\pmod{1000003}\ne0,
 \quad \text{real value from the exact rational}\ \approx0.173936207337657 .
\]
Since K is genuinely invertible, this is a strict physical response between two native separated exterior squared-edge perturbations. It is transmitted by the interior metric equations alone, not by a single simplex coupling both sources, not by an imposed internal length variation and not by a boundary local artifact. The real analytic IFT vacuum of #339 persists in a neighborhood; the boundary mixed response remains nonzero at sufficiently small actual nonflat source parameter by continuity. In addition, all 22 original interior hinge deficits on the chosen nonzero source branch differ from zero there as previously shown. Thus it is a genuine mixed response of the curved vacuum, not limited to a formal exactly flat Hessian.

Now apply the exact compatible rim subdivisions of #345. These two exterior sources are base-boundary edges (0,1) and (4,5), not rim or base-to-rim cross edges. Every new exterior affine length formula depends only on old cross edges and the old split rim edge, so varying either source while all other old exterior lengths are fixed leaves all new physical exterior lengths fixed. The old sources themselves remain the same actual exterior edges in each refined native geometry. Consequently the pullback principal-response identity is directly an equality of the same two mixed source entries on the refined geometry (not a nontrivial change of coordinates for these sources). At each finite number of genuine affine subdivisions the complete nonlinear W_{y1y2} is exactly preserved at compatible data, with the same nonzero value in this curved branch. This is a controlled actual boundary response across a family with increasing original physical simplex count, not simply equality of classical areas/volumes. It does not give a uniform small-edge estimate for arbitrary refinements or a fixed proper-time generator.

## Original full local EPRL complex stationary phase and its separated source response

Every one of these original D*C_m complexes has the true complete unmeasured pointwise amplitude convergence of #338, including all independent inner spins and actual normalized tensor sums. The refined chart has extra original independent spin and shape variables, and its actual small fixed gamma complex stationary point is constructed separately by the earlier genuine local frame/ray and normal Schur inversion and complete metric IFT. The equality of W alone does not identify the full original quantum amplitude or the refined critical phase at finite gamma.

To obtain a correctly defined local physical boundary-source response in the original complex phase, choose one sufficiently small fixed nonzero curved source reference, its actual geometric boundary normal family, the ordinary positive-width Gaussian in physical exterior spin labels with the true area centers, and its matching actual exterior phase tags. Keep those **phase tags fixed** when varying y1,y2 near the reference, while updating the exterior peak areas and physical exterior geometric unit normals to the actual varied outer metric. No new inner data is marked. This choice matters: differentiating independently adjusted matching phases can add derivatives of their boundary Legendre term. With the fixed tags described here, on the real geometric stratum the leading i gamma phase is the signed original true Regge action minus the fixed exterior phase paired with the actual exterior triangle areas (in the standard common area-spin normalization). The exterior Gaussian real loss vanishes on this stratum, and the normalized state defines the usual leading exponent; separate Hilbert normalization factors are not identified with this stationary phase.

On the fixed finite regular geometry the full complex normal implicit equation has analytic stationary shift O(gamma), uniformly with the fixed finite local derivatives in y1,y2; the true metric equation then follows by the invertible actual K. Therefore the complete original stationary exponent of this local branch, after all native independent inner spin/shape/frame/ray and the Gaussian-exterior variable extrema, has the controlled leading expansion
\[
 F_\gamma^{crit}(y)
 =i\gamma\left[W(y)-\sum_{f\ {\rm exterior}}
                  \theta_f^{\,0}a_f(y)\right]+O(\gamma^2)
\]
with the same local C² derivative bound (a_f the ordinary signed geometric area coordinate in the chosen normalization and theta^0 the fixed actual boundary tag). The constant Poisson/lift convention is held on its one analytic branch as throughout the prior original chart. The real part of its leading normal correction is precisely the previously derived curvature loss. The fixed-tag subtraction has **zero mixed y1,y2 derivative**, because no single actual boundary triangle contains both of the separated base edges. Thus
\[
 \partial_{y_1}\partial_{y_2}F_\gamma^{crit}(y)
       = i\gamma\,W_{y_1y_2}(y)+O(\gamma^2).
\]
For each such genuine fixed regular complex and sufficiently small fixed positive gamma this is a nonzero mixed response of the **actual complete local original EPRL stationary phase**. In the affine refined family the tag term chosen from the original compatible boundary reference respects the same area split and constant exterior angle (new coplanar triangles tag zero), while the leading metric mixed term is exactly the same preserved response. The \(O(\gamma^2)\) quantum transverse Hessian correction need not coincide, since the true original independent spin variables have changed. Constants and the allowable fixed gamma may depend on the finite refined complex, so no limit holding gamma fixed uniformly over arbitrarily many subdivisions is asserted. Neither does the existence of the local complex phase prove its dominance in the full unmeasured boundary amplitude or identify its derivative with the derivative of that full amplitude.

This is a genuine coupled dynamical boundary principal-action reading, with a verified separated nonlocal source term and exact compatible metric subdivision law, embedded in native original spin amplitudes whose complete independent-label sums exist. It complements the fixed-G positive zero-exterior spatial cut statistics (a different physical boundary coefficient). It is not a proper-time transition kernel, a full continuum graviton propagator, or a proof that the complete original quantum amplitude is invariant under subdivision.

Lean EPRLRefinedBoundaryPrincipalResponse certifies native exterior-source separation, actual mixed Schur-response modular nonzero value and retained base-edge sources in the refined incidence. The exact rational calculation is saved in the new boundary-response script, reusing the previous byte-exact vacuum script; the signed boundary boost and complex phase arguments are the explicit analytic proof.
