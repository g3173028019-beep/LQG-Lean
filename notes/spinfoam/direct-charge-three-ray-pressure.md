[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Dense finite-J radial shells: exact direct-colour fusion and the three-ray triangle-defect gain

This is a result on the **original finite-spin** Lorentzian EPRL amplitude, including unpinned source colours and all source shapes with ordinary dimensions \(\le K\le cJ\). All fourteen extreme **and** middle radial dimensions may range independently in \([cR,CR]\) simultaneously, with no condition on the 24 outgoing ordinary colours. All three large sides of the ordinary trivalent channels need not satisfy strict triangle inequalities: nearly saturated and small outgoing spins are included. At each of the 24 flags root at the actual matched tetrahedron C and integrate the original other four normals within hyperbolic distance \(T\) of C. This is a specified region of the true integral, not a whole-norm or restored-normal-tail estimate. For the matched output dimensions \(d_{b_e}\), use dyadic windows with representative \(B_e\); all desired windows may be included subject to the aggregate condition below. Then
\[
 \|Z_J\Phi^{[cR,CR]^{14},\,T,\,\{B_e\}}_J P_{J,K}\|
 \le C(1+K)^{C_1}e^{C_2T}\,R^{-2}
       \prod_{e=1}^{12}\max(1,J/B_e)^{3/2}.             \tag{1}
\]
The finite labels and all signed intertwiners inside these restrictions are actually summed. Constants are independent of \(J,R,T\) for \(T\ge1\), at fixed equatorial ratios and fixed finite real \(\gamma\). The volume growth in (1) is not claimed sharp. For a prescribed union of windows multiply the right side using its worst allowed product by \(O((1+\log(2+J+R))^{12})\).

In particular, at \(R\ge J^\lambda\) for any fixed \(\lambda>0\), with \(T=\tau\log R\) for sufficiently small fixed \(\tau>0\) and a tight source, the actual joint shell is negligible on the pressure scale whenever \(\prod_e\max(1,J/B_e)\le R^{4/3-\epsilon}\). For submacroscopic \(R\ll J\), the true C polygons put **every** allowed matched output at \(B_e\asymp J\), so no charge selection is needed. At \(R\asymp J\), even one arbitrarily small matched output is allowed if the other eleven stay comparable to \(J\). This controls the *dense* intermediate/macroscopic region, not only the supports admitted by the previous discrete cut. It makes no extrapolation from a low-spin geodesic operator. It does not control the omitted noncompact normals or all possible multiple near-cancellations of matched output colour.

## 1. Open the true direct BC carrier before taking tag or charge norms

In one actual flag use A (input), B (output), C (matched side/root), D,E (ordinary sides). Denote \(h=AB,\ u=AC,\ b=BC\), dimensions \(d_h,d_u\asymp J\), and \(BD=d,\ CD=x,\ BE=e,\ CE=z,\ DE=y\), using spin letters and \(d_j=2j+1\) for their dimensions. The two incoming ordinary wedges \(AD,AE\) are small. Temporarily fix the normalized input A tag and ordinary D,E tags. At fixed normals with C the identity, open the **direct matched edge** \(BC\), not a high-pair limit. Its actual matrix is \(T_b(o,B)\). With consistent dualities a B-tag and C-tag are normalized multiplicity embeddings \(I^B_{b,\beta}:V_b\to V_h\otimes V_d\otimes V_e,\ I^C_{b,s}:V_b\to V_u\otimes V_x\otimes V_z\), each divided by \(\sqrt{d_b}\). Different actual \((b,\beta)\) at B have orthogonal irrep/multiplicity ranges; likewise \((b,s)\) at C. Hence all the matrices
\[
 I^B_{b,\beta} T_b(o,B) (I^C_{b,s})^\dagger
\]
are Hilbert--Schmidt orthogonal as \((b,\beta,s)\) varies, with individual norm \(\|T_b(o,B)\|_{HS}\). They pair against the **same** open tensor \(\mathcal K(B)\) from the other nine wedges, independent of \(b,\beta,s\). Fixed cup orientations may transpose both complete carrier spaces or attach fixed unitaries, which does not affect orthogonality. If \(T_b=0\) omit its zero rows. Bessel gives simultaneous squared coefficient control without counting either \(b\) or the C tag. Each flag carries \((d_u d_b)^{1/4}\), the fourth root so that its paired flag restores precisely the true matched half-faces. On a single \(B_e\)-shell the prefactor after the two normalized tag embeddings is at most \(C J^{1/4} B_e^{-3/4}\sup_b\|T_b(o,B)\|_{HS}\). The established minimal-carrier bound gives \(\sup_b\|T_b(o,B)\|_{HS}\le C\phi(r)(1+1/r)\), \(r=d(C,B)>0\); the square of the apparent \(1/r\) is locally integrable in three hyperbolic dimensions.

To pass between adjacent flags, \(\|\sum_s V_1(b,\beta_1,s)V_2(b,\beta_2,s)\|_{\ell^2(b,\beta_1,\beta_2)}
 \le \|V_1\|_{\ell^2(b,\beta_1,s)}\|V_2\|_{\ell^2(b,\beta_2,s)}\)
by ordinary Hilbert--Schmidt sewing followed by Cauchy, valid for all signs/unitary duals. This is the step that avoids the old *separate* square roots of matched-colour count and shared tag rank. No target B shape has been fixed.

## 2. The high A path supplies the remaining high power after opening b

Factor the two physical small wedges \(AD,AE\) through their genuine CP1 resolutions, integrating over their two unit rays and summing their magnetic endpoints. On a C-root ball of radius \(T\), all their endpoint amplitudes are bounded by \(C\sqrt K e^{CT}\); the total number of small magnetic indices is polynomial in \(K\). At fixed rays/indices the open tensor factors, up to a fixed rearrangement, as \(K_A(B)\otimes K_{DE}(B)\), independent of the direct charge \(b\). All integrations here are over the original four balls. Fubini at finite \(T,j\) and the triangle inequality for the finite output Hilbert space justify this use of the open tensor before restoring the allowed normal integrals.

At A its resulting rectangular high-pair insertion \(S_A:V_u\to V_h\) has \(\|S_A\|\le C/\sqrt J\) by the true one-leg marginal of the normalized four-valent invariant, also for fixed normalized superpositions. For an otherwise arbitrary complex bounded low weight \(f_A(v)\) from the two small rays define
\[
 M_A=\int f_A(v) E_v^h S_A (E_v^u)^\dagger\,dv,\qquad
 K_A(B)=(E_B^h)^\dagger M_A E_o^u .
\]
The true one-carrier projector inequality \(\|\int_{\mathrm{ball}(T)} P_v^j\,dv\|\le Ce^{CT}/d_j\) follows from the existing \(\int \phi P\) bound or the unit-cell covering. Frame Cauchy thus gives \(\|M_A\|\le C(1+K)^{C_1}e^{CT}J^{-3/2}\). Another use of the projector inequality at the *integrated* exterior normal B gives
\[
 \int \|K_A(B)\|_{HS}^2\,dB
 \le Ce^{CT}J^{-1}\|M_A E_o^u\|_{HS}^2
 \le C(1+K)^{C_1}e^{C'T}J^{-3}.
\]
The multiplication by \(d_u\asymp J\) in the last Hilbert--Schmidt bound is included. Integrating the direct-charge Bessel prefactor against this norm via Cauchy, including the integrable square \(\phi(r)^2(1+1/r)^2\) on the ball, yields \(C K^{C_1}e^{CT}J^{-2}\max(1,J/B_e)^{3/4}\) per flag. This is not available by using a pointwise operator bound and counting all charges and ranks afterwards.

## 3. The real D/E radial carrier gains a fourth root of its triangle defect

Write \(D=d_d,\ X=d_x,\ Y=d_y,\ E=d_e,\ Z=d_z\); here \(X,Y,Z\asymp R\), while \(D,E\le C(R+K)\) by the true side polygons. If \(K>cR\) keep the same bounds at a larger polynomial cost in \(1+K\); exponents in \(R\) below use \(X,Y,Z\asymp R\), not a lower bound on \(D,E\).

For D let
\[
 \delta_D=\big(\min_{\epsilon_i=\pm1}|\epsilon_1 j_d+\epsilon_2 j_x+\epsilon_3 j_y|-j_{m_D}\big)_+
\]
and define \(\delta_E\) likewise on \(e,z,y\). The normalized tensor at D, for a fixed magnetic component \(\mu\) of its small \(m_D\) leg, can be written as a column submap \(C_{D,\mu}:V_y\to V_d\otimes V_x\) of op norm at most one, divided by \(\sqrt Y\). Let
\[
 G_D=\int f_D(v) (E_v^d\otimes E_v^x) C_{D,\mu}(E_v^y)^\dagger dv.
\]
Frame Cauchy, projecting at least the \(x\) leg of the output tensor product and the \(y\) input, yields \(\|G_D\|\le C(1+K)^{C_1}e^{CT}/\sqrt{YX}\). It holds without a large \(d\) dimension. For the normalized Hilbert--Schmidt bound, square \(G_D/\sqrt Y\). At two normals the overlap of the actual three carrier legs is evaluated on two normalized magnetic slices of the four-valent invariant. Rotate into the common KAK Cartan axis; on the small sector this only makes linear combinations of its magnetic components, of coefficient norm at most one at each end. The three magnetic weights obey \(|m_d+m_x+m_y|\le j_{m_D}\). Choosing signs toward their extremal magnetic endpoints shows that the sum of the three deficits \(j_i-|m_i|\) is at least \(\delta_D\). This is valid also on resonance walls.

The actual Cartan coefficient polar envelope is \(|t_{j,m}(s)|\le C\exp[-c(j-|m|)\min(s^2,1)]\) (the same uniform minimal-transfer bound used in whole-theta-shape-gram-floor.md), with \(s=d(v,w)\). Reserve half its exponent on the full magnetic triple. In the remaining factors single out the \(x\) leg. Its one-leg marginal on each rotated small-sector slice is bounded by \(I/X\), since the sum over all normalized small-leg components has exactly that marginal. Cauchy on the other two magnetic indices bounds the absolute remaining sum by \(X^{-1}\sum_{m_x}|t_{j_x,m_x}(s)|^{1/2}\le C/[X\min(s^2,1)]\). Thus the absolute overlap is at most
\[
 C X^{-1}[\min(s^2,1)]^{-1}
     \exp[-c'\delta_D\min(s^2,1)] .
\]
In the relative H3 integral the local density \(O(s^2ds)\) gives \(C(1+\delta_D)^{-1/2}\). For \(1\le s\le2T\) the ball volume costs \(e^{C T}\), while \(\exp(-c'\delta_D)\le C(1+\delta_D)^{-1/2}\). Integrate also the first point on its ball, keeping the low scalar envelopes. This proves the genuine
\[
 \|G_D/\sqrt Y\|_{HS}\le C(1+K)^{C_1}e^{CT}\,
                       X^{-1/2}(1+\delta_D)^{-1/4},
\]
and similarly for E. The projected six-leg tensor from the actual D,E pair is \(G_D U_y G_E^{\mathsf T}/Y\) with the four endpoint projections \(E_B^\dagger,E_o^\dagger\) of norm one and a fixed endpoint rearrangement; its **Hilbert--Schmidt**, not reshaped operator, norm is bounded using the previous op/HS estimates. Interchange D and E to use the stronger of the two defects. Uniformly in \(B\),
\[
 \|K_{DE}(B)\|_{HS}
 \le C K^{C_1}e^{CT} R^{-2}
 (1+\delta_D)^{-1/8}(1+\delta_E)^{-1/8}.
\]
This calculation uses the genuine common Cartan total-weight selection in the two-normal overlap before taking absolute values. It does not multiply incompatible radial-wing and fixed-tag bounds.

## 4. Restore the true ordinary colours, radial tuple and source space

Every actual ordinary edge is incident to two flags with the **same** \(j_x,j_y,j_d,j_{m_D}\) on their common side. After both local factors, its amplitude has \((1+\delta_D)^{-1/4}\). For fixed radial labels and input the number of possible \(j_d\) with \(\delta_D\le t\) is \(O(1+K+t)\), because the signed distance is to the two ordinary triangle endpoints \(|j_x-j_y|\) and \(j_x+j_y\) (their reflected negatives only change the constant). Even when \(X\simeq Y\), the nearly cancelled small target does not spoil the bound. The squared sum of \((1+\delta_D)^{-1/4}\) over its full admissible interval is therefore \(O(K+\sqrt R)\), by summing the \(O(K)\) central window and the inverse-square-root tails; the range endpoint is \(O(R+K)\). Orthogonality of the **complete** ordinary outgoing colour sector gives a cost \(\lesssim (1+K)^{1/2}R^{1/4}\) per actual ordinary edge, **not** the former unweighted \(R^{1/2}\). Each actual ordinary outgoing half-face costs at most \(C(1+K)^{1/2}R^{1/2}\). The 24 original normalized local contributions give high powers \(J^{-48}\) and radial powers \(R^{-48}\). The 24 ordinary faces and their improved colour counts cost only \(R^{12+6}\); the 14 independent dyadic radial dimensions including **their weights and their numbers of spin labels** cost \(R^{28}\). Hence \(R^{-48+12+6+28}=R^{-2}\). All ordinary source/side tag and low-ray costs are fixed powers of \(1+K\). True matched tags/colours have already been fused and the remaining mixed contraction obeys the earlier paired Hilbert--Schmidt inequality; there is no extra multiplicity after the sewing. Norm triangle over the genuine signed radial coefficients and source Hilbert Cauchy with its known \(K^{30}\) cost now give (1).

For every actual \(b_e\) window two flags occur: the cost for a depressed matched dimension is exactly \(\max(1,J/B_e)^{3/2}\) in this estimate. If the product bound above holds with margin \(\epsilon\), (1) has remaining \(R^{-3\epsilon/2}\) before the normal-ball factor. Choose \(\tau\) to preserve strict decay. The compact normal radius may thus grow with \(R\); no assertion is made about large Lorentz boosts omitted at that radius. In particular this is not an unconditional whole-operator pressure constant.

**Verification scope:** Lean checks weighted finite Bessel on orthogonal blocks, the true small fourth-leg magnetic deficit inequality, two-flag label incidence and all power arithmetic. The representation embeddings, Gram estimates, hyperbolic integrations and shell-norm assembly are analytic.
