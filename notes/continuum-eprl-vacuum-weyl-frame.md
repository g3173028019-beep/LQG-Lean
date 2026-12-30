[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Nineteen ordinary spin-foam boundary preparations resolve the ten local vacuum Weyl components up to one sign

The vacuum plane-wave response is not confined to Petrov type N or to two helicities. Fix an orthonormal frame at an event of **any smooth four-dimensional Ricci-flat spacetime**. Rotate the same seven-point boundary template relative to that frame, place the physical vertices by the exponential map at scale h, and make the corresponding Regge/coherent boundary state from its nineteen real geodesic chords. Nineteen explicitly specified orientations, with the calibrated uncut four-cell EPRL modulus at each, distinguish the entire algebraic Weyl tensor at the event up to C→−C. This is a family of boundary preparations, not single-shot data, a finite-h exact tomography, or spin-foam evolution of the input spacetime.

## The measurement map is a known tensor, not a free detector

For normalized squared chord lengths the normal-coordinate expansion is s_ij=s^0_ij−h²C(P_i,P_j,P_i,P_j)/3+O(h³). It follows by evaluating the quadratic normal-metric correction on the zeroth-order straight geodesic; its first path variation with fixed endpoints vanishes. This holds for a smooth vacuum metric without local symmetry. Higher curvature jets first enter the remainder and disappear in the limit λh⁴→L>0. For the genuine uncut coarse amplitude and the physical refined centroid observable this gives, respectively with their *previously certified* D,
    lim |Z_R/Z_flat|=exp[−DL <T_R,C>²/2].
Here <T_R,C>=−Σ_ij ell_ij C(RP_i,RP_j,RP_i,RP_j)/(3 ell.v_r); only the spatial frame is rotated, not the theory or spacetime. Thus the limiting datum −2 log(modulus)/(DL) is the square of a real linear functional of the unscaled, possibly strong Weyl tensor at this one event. The small parameter is h, not the strength of the ambient solution.

For a pair of flat coordinates P_i=(t_i,x_i), P_j=(t_j,x_j), let U=t_i x_j−t_j x_i, V=x_i×x_j. Adopt the magnetic sign convention C_0a,bc=ε_bcd M_ad and E_ab=C_0a0b. Then
    C(P_i,P_j,P_i,P_j)=U^T E U−V^T E V+2U^T M V .
E,M are independent real symmetric tracefree 3×3 tensors. This block expression has the Weyl pair/exchange symmetry, Ricci zero, and the algebraic Bianchi relation (tr M=0); the two five-component STF blocks give the ten-dimensional real algebraic Weyl space. The reference detector has STF matrices F,G obtained from the actual shape by taking (16/945) times the STF parts of Σ ell(UU^T−VV^T) and Σ ell(UV^T+VU^T). Therefore
    <T_R,C>=tr(R F R^T E)+tr(R G R^T M).
Inserting the two Brinkmann plane-wave tensors returns precisely both independent rational coefficients of packet 234. Computing only the electric part, or reading a single abstract directional sectional curvature, would not give this full frame.

## An exact full-spark family

Use the 19 integer quaternions below, meaning the usual proper spatial rotation of q/|q|, in the exact order
    (1,0,0,0), (6,-3,9,8), (7,-2,-4,5), (5,-3,8,-6), (2,1,8,5),
    (3,-1,1,4), (6,0,5,4), (3,2,-3,-9), (1,-6,2,4), (3,3,-6,7),
    (3,-6,2,-7), (5,-3,-8,-7), (2,5,-3,6), (5,-1,-9,-5), (2,3,9,-4),
    (6,4,0,5), (6,-5,-4,-7), (4,-9,0,-9), (6,1,4,6).
Their 3×3 rotations have rational entries, since the quaternion squared norm divides the bilinear numerator. The ten coordinates are the two copies of (11,22,12,13,23), eliminating 33 by tracefreeness. Direct exact computation proves **every ten of these true detector rows span the ten-dimensional dual**. Modulo 1,000,000,007 the first ten have determinant 286151015. Right-multiply all rows by that invertible ten-row block inverse; the first ten become I. Every ten-row minor then reduces, up to sign and the same invertible factor, to a square minor of the remaining 9×10 block. The replay expands these by exact cofactors. All 92,378 possibilities including the empty minor are nonzero; the product of nonempty residues is 934844527 modulo the same prime. Hence not one rational minor vanishes. There is no assumption that generic orientations suffice.

If two Weyl tensors C,C' have all the same limiting moduli, each of the nineteen real rows annihilates C−C' or C+C'. At least ten annihilate the same one. By the rank certificate this gives C'=C or C'=−C. In particular the nineteen unit contrasts identify zero Weyl uniquely; any nonzero local vacuum Weyl tensor changes at least ten of the nineteen limiting moduli (a nonzero vector lies in at most nine row kernels). Magnitude-only measurements cannot distinguish the common sign; the plane-wave reference protocol of packet 234 is not silently applied to an arbitrary nonlinear vacuum spacetime. For an unrestricted ten-dimensional real vector, nineteen is minimal among scalar squared-linear measurements: at most eighteen rows split into two groups of at most nine, each with a nonzero null vector x or y; x+y and x−y give the same magnitudes but need not differ only by sign. This lower bound is stated for the algebraic signal class and measurement model, not as a universal physical measurement bound.

EPRLVacuumWeylFrame.lean checks the sign-partition argument (with the finite separating-frame hypothesis), its counting and the STF-to-plane-wave consistency arithmetic. The independent, replayable rational/modular script supplies its actual 92,378-minor rank certificate and all detector matrices. Geodesic and spin-foam limits are analytic. This is a **local curvature readout** from the standard finite spin foam in a joint classical/shrinking-cell limit, not a proof that the unconditioned amplitude on an increasing triangulation selects vacuum Einstein solutions or propagates their ten components.
