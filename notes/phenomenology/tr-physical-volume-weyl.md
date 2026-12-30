[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# How many original small-volume states survive the actual gravitational projection?

Take the APS/TR positive semilattice of [1906.05315v1](https://arxiv.org/abs/1906.05315), in the alternative regularization used throughout this lane; fix γ>0 and any of the separated extensions β. Normalize the original volume by its quantum so that N has the simple values n=1,2,… (V=4α₀N). With P the *actual* positive spectral projector of the densitized gravitational operator, the physical POVM for N≤M is the effect PE_MP on ran P, E_M=1_{N≤M}. For every 0<t<1 the number of its mutually orthogonal eigenpreparations with capture probability >t satisfies
```
    #{capture eigenvalues > t} = fγ M + O_(γ,β,t)(M^(5/6)),
    fγ = 1 − (2/π)arctan γ = (2/π)arctan(1/γ).
```
Only O_(γ,β,ε)(M^(2/3)) eigenvalues lie between ε and 1−ε, 0<ε<1/2. Thus the high-volume *fraction* of nearly completely retained preparations determines γ, independently of β; at γ=1 it is one half, not the probability 3/4 for the individual first positive-postselected site. No assertion that a compactly supported exact positive state exists. The stronger statement below is a Weyl law for the actual **inverse-volume effect** P N^(−a) P, for every a>0. Neither an assignment of physical states to bare volume labels nor an assertion about loop quantum gravity outside the selected model is needed.

## A finite-window argument with the genuine normalized projector

On the unweighted normalized cosine-angle space I=(π/2,π), augment by the orthogonal constant as usual, with P+R+P₀=1. Write L=1_O(b) for multiplication by the indicator of O=(b*,π), b*=π/2+arctan γ. Its relative angular length is fγ. The proofs for [both forbidden weights](tr-density-negative-spectrum.md) give bona fide Hilbert–Schmidt operators sqrt(d₋)P and sqrt(d₊)(1−P), with d=sin²(2b)−γ²(1−cos(2b))². These use the original normalized angular and radial eigenfunctions. The following does **not** substitute an angular indicator for P as an operator identity.

Remove angular intervals of width δ near b* and π; let B be their union. On O outside B, d₊≥cγ δ² (the wall is a simple zero, π a quadratic zero); on its complement outside B, d₋≥cγ δ². The two HS adjoints therefore imply ‖(P−L)1_(I∖B)‖²_HS=O_(γ,β)(δ⁻²). On B the cosine kernel diagonal has bound C M over the first M original states. Hence ‖1_B E_M‖²_HS≤C Mδ. As P−L is bounded, choosing δ=M⁻¹ᐟ³ gives
```
                    ‖(P−L)E_M‖²_HS=O(M^(2/3)).
```
In the normalized cosine basis, L_nm is the sum of the difference and sum Fourier coefficients, uniformly O(1/(1+|n−m|)+1/(1+n+m)); the diagonal equals fγ+O(1/n). Thus Tr(E_M L E_M)=fγ M+O(log(2M)). The original-window leakage is ‖(1−E_M)L E_M‖²_HS=O(log(2M)): for upward frequency difference r there are exactly min(r,M) crossing pairs, and the sum-frequency term is bounded by the same estimate. The extra constant row costs only O(1). Combining with the true-P estimate gives
```
 Tr C_M=fγ M+O(M^(5/6)),
 Tr(C_M−C_M²)=‖(1−E_M)P E_M‖²_HS=O(M^(2/3)),  C_M=E_M P E_M.
```
The trace discrepancy used Cauchy–Schwarz in dimension M. Nonzero eigenvalues of C_M and PE_MP agree including multiplicity: they are squared singular values of P E_M. For an eigenvalue x∈[0,1], min(t,1−t)|1_{x>t}−x|≤x(1−x); on [ε,1−ε] this variance is at least ε². Summing proves both gate estimates and shows the normalized M-point spectrum tends weakly to (1−fγ)δ₀+fγ δ₁. For labels in any fixed [cR,dR] with 0≤c<d<∞ the same calculation gives trace fγ(d−c)R+o(R) and variance o(R). For the indicator L alone the interval leakage is O(log(2R)), bounded by the leakage at its two endpoint cutoffs.

## Inverse-volume eigenvalue law, incidence versus true effects

Let λ₁≥λ₂≥… be the eigenvalues on ran P of the positive compact effect J* N^(−a) J, where J is the positive spectral isometry. There is no kernel since N^(−a) is strictly positive as a form on nonzero vectors. For every a>0,
```
        # {j: λ_j > y} ∼ fγ y^(−1/a)    (y↓0),
        λ_j ∼ (fγ/j)^a.
```
Thus the true inverse-volume operator in volume units is obtained by the factor (4α₀)^(−a); it is trace class exactly for a>1, and for a=1 its harmonic partial trace is fγ log J+o(log J) in N units.

Here is an explicit proof without presupposing a pseudodifferential projector across the degenerating wall. Scale the test operator to P(R/N)^aP at fixed threshold t>0. Remove n<ηR (rank ≤ηR) and n>LR (operator norm ≤L^(−a)), with 0<η<L and R→∞. For the finite middle, w(n/R)=(n/R)^(−a)1_{[η,L]}(n/R). Its nonzero eigenvalues are those of w^(1/2)P w^(1/2). This differs from w^(1/2)L_angular w^(1/2) by an HS operator of squared norm O_(η,L,a)(R^(2/3)). Consequently for a fixed tolerance s>0 all but o(R) eigenvalues shift by at most s: discard the singular subspace above s and use rank interlacing and norm bounds. This statement means counting inequalities at thresholds t±s, not a uniform bound on any *individual* ordered shift.

Partition [η,L] into finitely many intervals, replace w by nonnegative piecewise constants and use uniform continuity of its square root on the middle for an arbitrarily small operator norm error. The matrix of the resulting angular multiplication has off-diagonal frequency blocks of total squared HS norm O_partition(log(2R)): each cross-block norm is bounded by the single-interval angular leakage proved above. In each remaining diagonal block the nonzero test is a constant times E_block L_angular E_block. Its empirical law is the two-point mixture with weights fγ and 1−fγ already obtained for any such block. Taking finer meshes squeezes the middle counting density at t between fγ times the lengths where x^(−a)>t±s (and vanishing boundary mesh errors), because this strictly decreasing continuous weight has no positive-threshold level set of nonzero length. Let s↓0. Finally the finite low block costs at most η in count/R, and the high tail at most L^(−a) on the threshold. Sending η↓0 and L→∞ yields fγ t^(−1/a). Monotonicity in y and adjacent integer R give the displayed spectral and partial-trace laws.

**Boundary of the claim.** This is the inverse *POVM moment*, not the inverse of the positive first-moment form operator. Operators from compressing unbounded positive powers N^a have different domains, and P E_M P is an effect, not itself a projection. All one-clock spectra are invariant under scalar-clock unitary conjugation, not joint projective measurements at several times. The original spectral/HS identification and limiting arguments are analytic. Stock Lean 4.37.1 separately checks the finite arbitrarily long threshold and transition bounds and the exact folded frequency crossing count: ThiemannPhysicalVolumeWeyl 25257aab9d0d. No Mathlib replay or sharpness of the finite-M error exponents is claimed.
