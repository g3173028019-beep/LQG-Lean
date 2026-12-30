[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Explicit original finite-lattice vector anomaly for a pure material relabeling of comoving FLRW, and its real finite-time size

The previously proved finite spatial-regulator covariance is a continuum statement, not exact symmetry at each cubic mesh. Here the actual original signed clovers give an explicit physical-sized finite-regulator residual even on an exact continuum FLRW solution with ZERO material current: spatially relabel the longitudinal coordinate smoothly but nonlinearly, directly sample exact Gauss and exact total volume on the resulting regular material grid. The true original local vector density then has a calculable order-μ² artifact, and the two positive root energy functionals have an order-μ⁴ contrast on this same geometry, persisting at a fixed real positive time after the genuine original Gaussian evolution. This identifies a concrete discretization error rather than a shift of the continuum physics or an alleged paper contradiction.

## Exact sampled geometry with zero continuum momentum and unchanged physical mass/volume

At unit initial physical flat FLRW metric and isotropic proper expansion H>0 (Λ=0 for concreteness), choose a real analytic orientation-preserving torus map x=f(ξ), y,z unchanged, f(ξ+1)=f(ξ)+1, F(ξ)=f'(ξ)>0 nonconstant, e.g. F=1+a cos(2πξ) with fixed 0<a<1. The original continuum metric in these material coordinates is diag(F²,1,1), Θ=H I and current J=0 identically. Its oriented co-triad (F dξ,dy,dz) is spatially closed so the compatible Γ=0 in the indicated internal frame. The actual AB connection is βH times this coframe. We sample the REAL holonomy along each original ξ,y,z coordinate link: write length `ell_r=f((r+1)μ)−f(rμ)` and b=βH μ; then the direction x link at row r has angle a_r=βH ell_r, while y,z links have angle b independent of row. All link axes align to their named internal axes.

For x faces the actual physical area vectors are μ² e_x; for y and z faces take their exact continuum transverse integrals over the centered dual surface, with normalized scalar (L_r=[f(rμ+μ/2)−f(rμ−μ/2)]/μ) in each. Thus physical source areas are μ²L_r e_y, μ²L_r e_z. These fluxes commute with their own link holonomies and the two transverse labels are homogeneous; incoming opposed faces cancel exactly including any row variation. The true Gauss constraint is identically zero. The actual centered triad matrix X_r=diag(1,L_r,L_r) in normalized source units gives the true normalized local AL volume L_r, so the physical sum equals μ³ Σ_v L_r=1 by telescoping periodic f. The physical initial volume is exactly that of the unrelabeled graph, not a trapezoidal approximation. The canonical midpoint logs and Darboux momenta of these axial links coincide with the same physical axial components (deexp acts trivially on the commuting axial flux); their smooth tested samples admit an even expansion because each length/area average is centered. The continuum ordinary dust density weight is proportional to F and strictly positive; the actual total Gaussian energy converges to the same physical FLRW mass. If exact finite-graph total energy matching to a chosen M is desired, adjust H at order μ² by its nonzero homogeneous derivative (with the full relabeled smooth consistency), preserving exact initial volume and Gauss and not altering any leading vector artifact below.

## Actual signed four-clover identity with unequal adjacent x-link angles

Use the quaternion convention and the exact four signed clover words previously verified in canonical-dust-brown-quaternion-stencil.md. For a plaquette involving x,y at row r let the positive/negative x link have quaternion rotation A_s=(cos(a_s/2),s sin(a_s/2)e_x), s=±1, where a_+=a_r, a_−=a_(r−1). The y directed link is B_t=(cos(b/2),t sin(b/2)e_y), t=±1. Both independent shifts are genuine actual links. Since x-link values are independent of y and y-link values independent of x, the exact plaquette word is A_s B_t A_s^-1 B_t^-1. Conjugation by A_s rotates e_y into cos(a_s)e_y+s sin(a_s)e_z (fix this orientation throughout). Thus its imaginary quaternion vector equals

    cos(b/2)sin(b/2) t[(cos a_s−1)e_y+s sin a_s e_z]
                   +s sin²(b/2) sin a_s e_x.

The last term cancels on summing the two t signs with the signed st weight. Let (mathcal B_z=(1/4)sum_{s,t} st,mathrm{Im}(A_s B_t A_s^{-1} B_t^{-1})) denote the actual signed quarter-sum clover in the quaternion imaginary convention (conversion to the original trace convention is a fixed common factor). Its exact off-axis y component is therefore

    mathcal B_z^y = (sin b/4)(cos a_r − cos a_(r−1)),

and its usual z component is (sin b/4)(sin a_r+sin a_(r−1)). The xz clovers give the opposite sign corresponding to reversing the ordered spatial pair to obtain (mathcal B_y); hence (mathcal B_y^z=−mathcal B_z^y), while the yz clover is purely x. No unequal cosine may be replaced by its average before computing the real vector.

The actual normalized coframe from the original local volume derivative is Z=√det(X) X^-T in the established dimensionless vector convention, hence Z_y=e_y and Z_z=e_z for X=diag(1,L_r,L_r). In the actual vector sum (mathcal D=sum_i mathcal B_i×Z_i), the two off-axis cross products ADD along x, rather than cancel. All other vector components disappear. Thus the exact reduced original vector residual in this quaternion/coframe convention is

    mathcal D_x = (sin b/2)(cos a_r−cos a_(r−1)).               (1)

This explicitly uses the genuine original vector clover, not a finite-difference of a continuum momentum divergence artificially inserted into the graph. For homogeneous unrelabeled material grid F=1, adjacent a's equal and (1) vanishes identically. At a vertex r of the relabeled grid the true forward and previous lengths satisfy

    a_r = βH[μF+μ²F'/2+O(μ³)],
    a_(r−1) = βH[μF−μ²F'/2+O(μ³)].

The centered cosine difference is odd in μ with leading −(βH)² μ³ F F'; multiplying by sin b yields the exact even leading artifact

    mathcal D_x = −(βH)³ μ⁴ F F'/2 + O(μ⁶).

The true vector-density normalization divides this dimensionless curvature clover residual by μ² and multiplies by the fixed nonzero coefficient converting its trace/coframe convention to the physical unhalved C_a,v/μ³. The coordinate vector additionally uses the actual regular co-triad. Thus the normalized original local physical vector density has a strictly nonzero order-μ² term wherever F'≠0, despite the EXACT continuum current zero and exact lattice Gauss. Its magnitude coefficient is proportional to the actual (H³F F'), with the physical trace/calibration factor fixed uniformly in μ. This is a straightforward finite regulator correction in genuinely relabeled material geometry, not a continuum matter perturbation or an indication that the independently established continuum spatial covariance fails.

## True finite physical time: artifact persists in diagnostic clock contrast

The actual initial graph is within the general analytic regular homogeneous-relabeling tube. Its true signed and positive Gaussian full unfiltered evolution converges over a fixed positive interval to the genuine relabeled comoving FLRW solution, where the continuum vector density remains zero for all these times. The already proved even midpoint expansion is applicable to this initial centered analytic sampling with all actual Gauss and matched physical calibration. Therefore on the ACTUAL original Gaussian free history, the unhalved vector physical density has expansion

    C_a,v(t)/μ³ = μ² D_2,a(t,x_v)+O(μ⁴),

with smooth coefficient depending on the genuine full order-μ² dynamical correction. At t=0 its nonzero D_2 is precisely determined by (1). Its squared-norm spatial integral is positive there and remains bounded positively away from zero on a sufficiently small FIXED nonzero interval by continuity of the corrector. Thus this regulator artifact occurs after actual free physical evolution, not just a line comparing two initial signed equations.

On this real Gaussian-evolved geometry use the two ORIGINAL positive local clock functionals as diagnostic terminal values. The actual signed scalar density satisfies c(t,x)=−lim C_v(t)/μ³>0 strictly. Then the Brown radicand (C_v²−sum_a C_a,v²/4) is strictly timelike at sufficiently fine mesh, because vector/scalar ratio is O(μ²). For the same actual graph point the local true positive clock energy difference admits the EXACT identity

    h_G−h_B = (Σ_a C_a,v²/4)/(h_G+h_B) ≥0.

Summing the ordinary per-cell expansions and periodic quadrature gives for the actual finite-time history

    H_G−H_B = μ⁴ ∫ |D_2(t,x)|²/[8 c(t,x)] d³x + O(μ⁶).

All coefficients are the original physical normalizations. The leading coefficient is strictly positive on that selected real interval, whereas the homogeneous unrelabeled original solution has vector zero and identical clock functionals exactly. The discrepancy tends to zero at the stated higher order, so it coexists with the rigorously proved spatial-covariant continuum limit. This is a concrete actual regulator effect even when physical material current is exactly zero and not a different continuum reference stress prescription. It diagnoses how exact covariance fails at finite μ without attributing the failure to a nonexistent real matter current. The computed H_B value here is a **terminal diagnostic on the same true Gaussian trajectory**. It is not the Hamiltonian of a freely Brown-propagated graph on those data, and the coefficient persistence cannot substitute for a proof of unfiltered nonlinear Brown stability.

## Physical quantum readout

At every finite mesh and observation time in the selected interval, the true regular original Gaussian unitary evolves the exact-Gauss launch with its calibrated physical positive energy. Its local signed vector words and the actual Brown diagnostic root on the same strictly timelike evolved geometry are regular microlocally. The actual packet comparison and bounded calibrated spectral measurements of original signed vector magnitude and both positive total-root operators resolve the nonzero order-μ², respectively order-μ⁴, diagnostics by sufficiently small diagonal action (or the already proved conservative sufficient regular quantum hierarchy enlarged for these powers). Separate identically evolved positive Gaussian histories may supply the two energy detector distributions; no assumption of shared exact joint energy eigenstates or of commuting these two original clocks is made. This is a bona fide physical finite-time regulator residual test with controlled disappearance in the continuum, not a claim of a detected order-one deviation in Einstein gravity, a fixed-Planck graph continuum, or a correction of external literature.

**Proof scope:** stock Lean checks the exact signed quaternion component sum, centered derivative coefficient, transverse cross-addition and positive-root contrast algebra. Exact material FLRW relabeling, full true clover interpretation, nonlinear actual graph propagation/corrector continuity, root spectral and measured quantum comparison are analytic proofs above.
