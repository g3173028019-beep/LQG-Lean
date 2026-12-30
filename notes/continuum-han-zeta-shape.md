[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The true UV-first finite shape has a computable continuum-torus determinant

This is an ITERATED limit with the order displayed. For each even
microscopic rectangular lattice C_L let m→∞ FIRST and extract the
exact K_C coefficient from continuum-han-fixed-shape-coefficient.md.
Then let n_i/L→l_i>0, L→∞, holding the continuum aspect ℓ fixed.
It is not the physical Han diagonal whose four n_i grow exponentially
in m. Denote the earlier extensive finite bulk counterterm by
 C_bulk=log D_loc+P(q)−3I₄. The finite part of the finite-lattice
constant itself now converges:

 lim_L K_(C_L) exp(−V C_bulk)
     = B(ℓ) = (512π)^(-1/2) vol(T_ℓ)^(3/2) / (det'_ζ Δ_(T_ℓ))³,
 lim_L lim_m m^(45/2)(log m)^15 R_(C_L)(2C_L) = B(ℓ)^(-15).

Here the physical-torus volume in this REFERENCE determinant is
Πl_i and the Laplacian has eigenvalues 4π²Σ(k_i/l_i)². A common
rescaling of the l_i cancels, but aspect ratio need not. In particular
this renormalized reference double shape is independent of γ and q.
Do not confuse a nonzero renormalized reference coefficient with a
lower bound on the unrenormalized fixed-physical-box double ratio.

The center gas contributes NO order-one torus constant in the exact
flux convention used here. To see that, first allow all closed torus
2-cochains (the corresponding compatible positive polymer gas).
The project center cluster expansion converges with activity slack
at the specified q<1/50000. Rooted clusters of diameter below, say,
min_i n_i/4 lift uniquely to the infinite lattice up to the choice
of root. Their contributions at each site equal those to the bulk
pressure; the total omitted log pieces cost O(V exp(−c min n_i)), by
the slack/exponentially weighted connected cluster bound. A non-exact
closed total flux on the torus has at least one connected sheet that
does not lift to a contractible cube: if every connected sheet is
supported in such a cube, its compactly supported 2-cocycle is
exact there (extend by zero, H²_c(R⁴,Z₂)=0). Thus at least one
polymer has size ≥c min n_i. In the POSITIVE gas the probability
of a prescribed polymer is ≤its activity (delete it to inject into
all compatible configurations), and the connected-animal count and
activity slack make the total ≤V exp(−c' min n_i). Hence
 log Z_ex,C(q)=V P(q)+o(1), not merely an unknown surface correction.
Period signs/gauge multiplicities have already been counted in K_C.

For the actual periodic graph determinant apply the primary theorem
of [Chinta–Jorgenson–Karlsson, arXiv:0806.2014, Theorem 5.8](https://arxiv.org/abs/0806.2014):
 log det'Δ_C=V I₄ +2 log L + log det'_ζ Δ_(T_ℓ)+o(1).
The term 2log L is NOT extensive noise: 3 copies cancel precisely
(3/2)log V in K_C, leaving (3/2)log vol(T_ℓ). This also proves the
double-shape identity since B(2ℓ)=B(ℓ), and all extensive terms
cancel in K_(2C)/K_C^16 at fixed lattice before the second limit.
By basic diagonal selection there are sequences of sufficiently
large cutoffs m_L on which normalized finite-lattice shape approaches
this same number jointly; this is not a specified physical rate.

For the unit cubic T⁴ one can evaluate the primary determinant without
numerically multiplying tiny cutoff eigenvalues. Jacobi's four-square
identity r₄(n)=8Σ_{d|n,4∤d}d gives the exact spectral zeta
 ζ_Δ(s)=(4π²)^(-s) 8(1−4^{1−s}) ζ(s)ζ(s−1).
Its analytic continuation has ζ_Δ(0)=−1 and
 log det'_ζ Δ=−log(2π)−12ζ'(−1)−(4/3)log 4
             =−1.70121582349712182477… .
Thus det'_ζ Δ=0.18246154810078763429…,
 B(1,1,1,1)=4.1046489231586834330…,
 B(1,1,1,1)^(-15)=6.3220764362449851226… ×10⁻¹⁰.
The closed-form expression is the claim; decimal values merely evaluate
it. The imported discrete-to-continuous determinant theorem and center
cluster assembly are analytic inputs, NOT newly Lean-verified. The
underlying true finite-lattice shape has core b320ae4b and 34460c30.
