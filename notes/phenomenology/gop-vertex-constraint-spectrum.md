[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual Dirac vertex spectra in the original GOP spherical quantum constraint

Source: Gambini–Olmedo–Pullin, *Quantum black holes in Loop Quantum Gravity*, [arXiv:1310.5996](https://arxiv.org/html/1310.5996), Class. Quantum Grav. 31 (2014) 095009, prescription B, Eqs.58–60,67–76, App.C Eqs.102–119. Analyze the true transverse-triad difference constraint, not its Wheeler–DeWitt differential approximation or the later effective metric. We establish the interior continuum band, actual negative bound-state structure, finite upper exceptions, and exterior compact resolvent with an offset-uniform positive gap. The physical interior continuum matches the original metric admissibility cutoff.

## 1. Exact operators and physical constraint

Fix positive k_j, predecessor k_(j−1), D=k_j−k_(j−1) integer, polymer step ρ>0, positive transverse lattice μ_n=ε+4ρ n with ε∈(0,4ρ]. Put b(μ)=(√|μ+ρ|−√|μ−ρ|)/ρ and ω_ext=1−2GM/(ℓ_Pl√k_j). Use the source's exact sign ordering s_±=sgn μ+sgn(μ±2ρ); the left coupling below ε vanishes. The kinetic Ω² in Eqs.52,58–59 is positive on finite sequences, being the genuine symmetric sign-ordered Ω squared. In the source's dimensionless normalization the two actual constraints are
    C_out=b^-1(Ω²+ω_ext μ)b^-1−D² I,
    C_in=L_in+ω_ext I,
    L_in=μ^-1/2 Ω² μ^-1/2−D² b²/μ.
These are exactly Eqs.103–104 and 111–112, including their true small-volume ordering. Interior physical energy E=−ω_ext=2GM/(ℓ_Pl√k_j)−1>0 must occur in L_in's actual spectral decomposition. L_in's explicit coefficients are independent of M.

## 2. True interior Jacobi spectrum

At each fixed original ε>0, L_in is bounded self-adjoint on the full ℓ²(N), since its actual finite first-site coefficients and all bounded tail coefficients are specified. It is irreducible. For large μ all tail sign factors equal two, and the exact positive off-diagonal and diagonal coefficients are
    a(μ)=1/(4ρ²) μ^-1/4 (μ+2ρ)^(1/2) (μ+4ρ)^-1/4,
    B(μ)=1/(4ρ²)[√(1+2ρ/μ)+√(1−2ρ/μ)]−D² b(μ)²/μ.
Writing a∞=1/(4ρ²), the actual Taylor expansions are
    a(μ)=a∞[1+ρ²/μ²+O(μ^-3)],
    a(μ−4ρ)=a∞[1+ρ²/μ²+O(μ^-3)],
    B(μ)=2a∞−a∞ρ²/μ²−D²/μ²+O(μ^-4),
because b²/μ=μ^-2+O(μ^-4). The coefficient deviations from the free half-line Jacobi with off-diagonal −a∞, diagonal 2a∞ are ℓ¹, hence compact and trace class.

The actual essential spectrum is exactly [0,4a∞]=[0,1/ρ²] by Weyl's theorem and the elementary sine transform for the free operator. Kato–Rosenblum gives the corresponding ac component. On its open band E=2a∞(1−cosθ), θ∈(0,π), all genuine homogeneous solutions satisfy ψ_n=A e^(inθ)+B e^(−inθ)+o(1), with coefficients not both zero for a nonzero solution: diagonalize the distinct-unit-circle-eigenvalue free transfer, conjugate the actual summable defect by bounded free powers, and take the invertible summable product. Their truncated squared norms grow linearly with n with strictly positive coefficient; geometric cancellation bounds the oscillatory cross terms. Consequently no solution is subordinate at any open-band energy, and the half-line subordinacy theorem excludes singular spectral support there. The first site is cyclic by irreducibility; ac spectrum is simple. This is actual discrete dispersion, not the source's long-wave Bessel wave number θ≈2ρ√E. We make no endpoint resonance claim.

## 3. Infinite negative spectrum for any nonzero radial jump

The actual quadratic form is Σ a_n |ψ_(n+1)−ψ_n|²+Σ V_n|ψ_n|², where a_-1=0 and V_n=B_n−a_n−a_(n−1). The expansions above give
    V_n=−(D²+3/4)/μ_n²+O(μ_n^-3),
    V_n/a∞=−g/n²+O(n^-3), g=(D²+3/4)/4.
For any nonzero integer D, g≥7/16>1/4, hence a supercritical inverse-square tail.

For a rigorous discrete proof choose smooth real compact bump f in (0,L) with ∫|f'|²<(g−1/4)∫|f|², possible by sufficiently large L. For large R take finitely supported ψ_n=√n f(log(n/R)). On its support write ψ_n=√R h(n/R), h(x)=√x f(log x), x in [1,e^L]. Ordinary finite-difference Riemann sums give Σ|ψ_(n+1)−ψ_n|²→∫|h'|². The derivative h'(x)=x^-1/2(f'(log x)+f(log x)/2), so ∫|h'|²=∫(|f'|²+|f|²/4), with the cross term zero by compact support. The leading potential sum gives −g∫|h(x)|²/x² dx=−g∫|f|². Corrections in a_n are uniformly O(R^-2), and the O(n^-3) potential error sums to O(R^-1). The actual form/a∞ thus tends to strictly negative ∫[|f'|²+(1/4−g)|f|²]. Select arbitrarily many such trial vectors on separated intervals, at least one vacant site between them so the true nearest-neighbor form is a direct sum. Minmax yields infinitely many negative eigenvalues. Since the operator is bounded and its essential spectrum starts at zero, these can only accumulate at 0. These are actual auxiliary transverse-triad bound states, not physical positive interior scattering modes.

## 4. Finite upper exceptions and zero-jump lower exceptions

Conjugate by parity (-1)^n and take 4a∞ minus the resulting operator, so negative eigenvalues correspond to the original upper out-of-band spectrum. Its exact row defect is
    V_upper=4a∞−B(μ)−a(μ)−a(μ−4ρ)
           =(D²−1/4)/μ²+O(μ^-3).
For integer D≠0 this is strictly positive on a far tail. That tail form is nonnegative; cutting finitely many rows gives at most finitely many negative eigenvalues of this transformed operator by finite-rank bracketing. Hence only finitely many original above-band states, for each fixed ε,ρ,D.

For D=0 the lower attractive Hardy coefficient is 3/16<1/4 and the upper transformed attractive coefficient is 1/16<1/4. For sequences supported at large n, the exact discrete Hardy ground-state identity with w_n=√n gives Σ|ψ_(n+1)−ψ_n|²≥Σ[2−√(1+1/n)−√(1−1/n)]|ψ_n|². This follows by expanding the nonnegative sum Σ w_n w_(n+1)|ψ_(n+1)/w_(n+1)−ψ_n/w_n|², with zero extension below the cut. The right side is Σ[1/(4n²)+O(n^-4)]|ψ_n|². Since a_n/a∞→1 and each strict attraction coefficient is subcritical, both true transformed far-tail forms are nonnegative. Finite-rank bracketing again proves finiteness of the lower and upper exterior-to-band states. Thus all integer D have only finitely many upper exceptions; for D=0 the lower exceptions are also finite. Their exact number/location is not claimed.

## 5. True spectral-to-geometric physical cutoff

Actual positive interior continuum requires exactly
    0<2GM/(ℓ_Pl√k_j)−1<1/ρ²,
equivalently 2GM/(1+1/ρ²)<ℓ_Pl√k_j<2GM.
The lower radius threshold is the most-favorable self-adjoint metric bound in the source Sec.IV.1.3 Eq.49, now independently recovered from the actual difference spectrum. At E>1/ρ² the physical condition can only match finitely many isolated eigenvalues of L_in for fixed ε,ρ,D, not a continuum scattering wave. Since L_in is independent of M, each such match is an isolated exceptional ADM mass shell for that particular transverse sector and k label. No assertion is made about its group-averaged spectral weight, or about its physical geometric admissibility; this needs a distinct check. The two band endpoints likewise require separate threshold analysis.

## 6. Genuine exterior compact resolvent and uniform low gap

For ω_ext>0 the original operator A_out before subtracting D² has positive quadratic form <b^-1φ,Ω² b^-1φ>+ω_ext Σ μ |φ|²/b(μ)². Its multiplication term tends to +∞ quadratically in μ. Its Friedrichs form domain embeds compactly in ℓ²: bounded form norm controls tail probability uniformly, and the remaining finite set is compact. The true minimal Jacobi is limit point at infinity: its actual tail positive off-diagonal and diagonal satisfy a_out∼a∞ μ², B_out∼(2a∞+ω_ext)μ². At zero energy the recurrence ratio tends to B_out/a_out>2 with a_prev/a_out→1. Starting two adjacent sufficiently late positive formal entries with ratio at least one gives each subsequent ratio uniformly greater than 1+δ, δ>0, because r_next=B_out/a_out−(a_prev/a_out)/r_prev. This produces a non-square-summable formal tail solution. Weyl's alternative excludes limit circle (which would require all solutions square-summable at each real energy), so the original finite-core closure with its fixed left boundary is precisely the Friedrichs realization, compact resolvent. All exterior eigenvalues are discrete and simple by first-site cyclicity, as anticipated in the source.

A uniform low positive gap partially resolves its explicitly open exterior offset coverage issue. For every μ>0, direct rationalization gives
    μ/b(μ)²=μ(μ+√(μ²−ρ²))/2≥ρ²/2, for μ≥ρ;
    μ/b(μ)²=ρ²(ρ+√(ρ²−μ²))/(2μ)≥ρ²/2, for 0<μ≤ρ.
Therefore every actual eigenvalue of A_out is ≥ω_extρ²/2 independently of ε∈(0,4ρ]. Their union across offsets excludes [0,ω_extρ²/2). In particular D=0 cannot obey the true exterior constraint, and if D² is below the gap no adjustment of ε helps. This does not settle coverage of all integer squares above this bound.

## Status

Finite Lean companion GOPVertexConstraintSpectrum checks exact row-defect and Hardy-threshold algebra. Infinite true Jacobi spectral limits, lower bound states, finite upper exceptions and exterior compactness/gap are analytical proofs. No claim of full physical group-averaging completion, arbitrary mass-shell admissibility or full Lean kernel verification. The actual original quantum constraint, not its later effective metric, is the object.
