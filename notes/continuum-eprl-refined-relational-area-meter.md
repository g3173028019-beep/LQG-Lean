[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Measuring the four refined placement modes with true internal face spins

The four flat modes of the twelve-cell ball need not be fixed by assigning arbitrary coordinates to O. There is a **globally injective relational readout on the ordinary flat developed sector**, built from thirteen of the nineteen true interior triangle areas alone. It recovers four signed squared-distance differences to specified boundary anchors. Consequently the single-placement normal contrast of packet 228 can be extracted in the regular geometric contribution with a positive mesoscopic measurement, while continuing to sum all internal spins at their ordinary quantum width.

## Four exact affine identities in thirteen genuine area squares

Use the fixed d=1/4 external boundary, A as origin, and the four anchors P=B,C,V1,V2. For each measured boundary edge e=P_j−P_i let the corresponding internal face be (O,i,j). Its actual area obeys
    4 A_(Oij)² = (O−P_i)^T [s_e η − (η e)(η e)^T] (O−P_i),  s_e=e^Tη e .
Off the regular sector the expression is the signed squared area polynomial; for the actual data all 19 faces are spacelike. These are quadratics in the four coordinates of O. Expansion into the ten symmetric quadratic monomials and the four linear monomials, plus the known constant, gives a rational row for every edge. The auxiliary 14×14 matrix on edges
    AB, AC, AV1, AV2, AV3, AV4, BC, BV1, BV2, BV3, BV4, CV1, CV2, V1V2
has exact determinant −1263183670999469803/43184039202454168749679312896000. Inverting it for the four *desired affine functions* gives last-column coefficient identically zero in every case. Therefore only the first **thirteen** area squares are needed in the actual meters. No minimality assertion is made. Explicit rational weights and constants are in the Lean source. That source checks all sixty coefficients of the four fifteen-term polynomial identities against the actual coordinates, not merely the outputs at one sample. For each anchor P the result is
    D_P = (O−P)² − (O−A)² = d_P + sum_f w_Pf (4 A_f²).
The linear matrix taking O to these four invariants has determinant 1/32. Thus no second placement, not even an affine mirror on a different side of the original ABC, gives the same four readings on a fixed flat boundary development. Common Poincaré transforms of the development leave both sides invariant. At the true centroid the readings in the indicated anchor order are
    (1/3, 1/48, 524279/589824, 13020959/14745600).
These are differences, not guesses for four independently fixed Regge rods.

## A positive spin meter that does not kill the ordinary normal fluctuations

On the actual spin sum replace each normalized A_f² by j_f(j_f+1)/λ² in the same units as h_f=j_f/λ. The measured face Casimirs are commuting diagonal labels in this finite foam. The four resulting real linear combinations are gauge-invariant spin-foam readouts, not asserted to be continuum Dirac observables. The Casimir shift relative to h_f² is O(λ^-1) in the regular band. Insert the positive Gaussian effect
    exp[−sum_P (D_P(j)−D_P(centroid))²/(2 σ_λ²)],   σ_λ=λ^(-1/4).
The square root can instead be used for the amplitude-level measurement operation, with the corresponding factor of two in its width; neither changes the limiting contrast. This retains many spin labels per bin and uses no SL2 frames or unphysical internal position variables.

In the clean stationary integral of packet 227 the map O->D is affine of rank four. Its width localizes O to the centroid at scale λ^-1/4. On the narrower genuine normal fluctuation scale λ^-1/2, changes in the meter's argument are o(σ_λ); the Casimir shift and k=κ/sqrt(λ) shifts of the true geometric face areas are smaller still. Recenter O at the centroid divided by σ_λ, and normal coordinates at λ^-1/2. The limiting four-dimensional real readout Gaussian separates from the actual 663-dimensional transverse Gaussian. Its volume factor is a common positive constant times σ_λ⁴ and cancels between marked and unmarked runs. This gives the **measured** regular branch ratio exp[−D_12 κ²/2] in modulus rather than an unknown average over placement-dependent C(O). For κ=15 it is in [0.74756,0.74757]. In these statements the underlying interior spins are still summed, not replaced by fixed geometric assignments.

The clean expansion with the increasingly localized weight can be justified with a fixed regular tube, Gaussian normal tail estimates first on the normal scale, and the rescaling above on the tangent directions. On the tube's complement in a compact part of the same developed flat branch the affine readout is separated from the centroid except in the corresponding shrinking O neighborhood. For nonstationary integrations each derivative of the meter at fixed compact variables costs at most C_M σ_λ^(-M); this is slower than λ^(M/2) and does not defeat integration by parts. These identities by themselves do not exclude other orientation sectors or noncompact limits of the *entire* measured twelve-cell amplitude; one must explicitly control those contributions before dropping the regular-geometry test. The result gives a three-dimensional-geometric meaning to the four clean modes and a physically specified alternative to hand-pinning O.

**Verification.** EPRLRefinedRelationalAreaMeter.lean kernel-checks each polynomial coefficient and the four centroid readings with integer/rational arithmetic. The companion exact script constructs the weights from scratch and independently checks the lifted moment matrix and anchor determinant. No external data or full build is needed.
