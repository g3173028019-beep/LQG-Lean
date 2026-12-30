[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Unrestricted polynomial upper, including large hierarchies and any local triangle degeneration
The one-small-edge routing does not require the five remaining spins comparable or any triangle margin bounded below, once one keeps the finite margin in the physical packet bound. Uniformly for all original labels with at least one doubled spin ≤L,
```
Σ_{max n≤K, min n≤L} |A(n)| ≤ C_{ε,b} (1+L)^6 (1+K)^(2/3+ε).
```
Taking L=K gives unrestricted Oε(K^(20/3+ε)), improving previous all-label O(K⁸), without establishing sharpness. Also take min with separate strict-comparable O(√K) estimate where applicable. Small fixed exterior b affects constants only. Covers multiple nested hierarchies.

Choose a minimum edge n34=s, write S≈1+s on a dyadic range, a=n13,a′=n23, b=n14,b′=n24, c=n12. The actual Gauss tests force |a−a′|,|b−b′|≤s+C_b and s≤all other labels, so d_a,d_a′ within fixed factor denoted A, likewise B; put C=d_c, D=max(A,B,C), X=min(A,B,C). At both large triple sites the two largest entries comparable. M_i=1+max(0,min(a+b−c,a+c−b,b+c−a)−C_b) at first site, analogously second.

Uniform physical triple-window bound: for normalized projected components with one fixed exterior leg, common-boost overlap at R at most
```
C_b D^−1 φ(R)^3 [1+1_{R≤1}/R²] exp[−c M_i min(R²,1)].
```
Choose the largest of three magnetic legs for outside index k. Conditional sums of absolute products of two invariant amplitudes each k ≤C_b/D by Schur single-leg partial trace and Cauchy–Schwarz, also different fixed exterior states rotating under Cartan frames. Physical bounded total magnetic weight implies sum of three offsets from respective nearest extremes ≥cM_i−O_b(1) (otherwise reversing nearest poles approximates signed sum within margin). Each magnetic coefficient is bounded by Cφ(R) q^(max(0,offset−2)), q=(2cosh(R/2)−1)^−1, by true polar and op bounds, peeling q²≤Cφ. Reserve half total offset exponent for margin decay, rest for k-sum. Geometric series costs O(1+1_{R≤1}/R²). For bounded margins use unweighted op/nuclear estimate. In each unit cell two-variable integral yields packet norm ≤C_b m_i D^−1/2 M_i^−1/4, since radial volume near zero cancels R⁻² leaving one-dimensional Gaussian scale. Controls exactly degenerate local triangles.

Repeat one-small-spin-tube.md retaining path dimensions. All-local vertex cell bound C S A^−3/2 B^−3/2 D^−1 (M_1 M_2)^−1/4 times same scalar weights. Alternative preserving 5 active φ's C S A^−1/2 B^−1/2 C^−1 times weights, from direct-leg Schur and paired HS bounds. Small edge brings only S via true CP¹ resolution; site weights include Poisson kernels, ω integral restores φ₃₄. Interpolate α<2/3, do both Lorentz integrals with weighted-cut criterion, reinsert actual face factor S A²B² C:
```
|A(n)| ≤ Cα S³ A^(1−2α) B^(1−2α) C^(−1+2α) D^(−2α) (M_1M_2)^(−α/2).
```

Count dyadic hierarchy. O(S) choices s, O_b(S²) differences a′−a,b′−b. Given these, a,b,c have scales two large D and smallest X. Fix X label and one large label; last large label in O(X) interval by triangle inequalities at first site. For either triple ∑ M_i^(−α)=O(X^{1−α}) uniformly (three ±1 slopes, including at cusp/inadmissibility margin). Cauchy–Schwarz gives mixed sum O(X^{1−α}) with fixed second-triple shifts. Three-label weighted count O(D X^{2−α}). α near 2/3 absorbs differences in D^ε. If C≈D and A or B=X, full dyadic cell ≤Cε S⁶D^(−1/3+ε)X. If C smaller X, ≤Cε S⁶D^(−1+ε)X^(5/3). Sum geometrically X≤D gives Oε(S⁶D^(2/3+ε)). Finite assignments and comparability cost constants or harmless D^ε. Sum S≤1+L, D≤C_b(1+K) dyadically, assign unique minimum edge or overcount by six. Gives displayed true all-label upper. Analytic argument, not full Lean.
