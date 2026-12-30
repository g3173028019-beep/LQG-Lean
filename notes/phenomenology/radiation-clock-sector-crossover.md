[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact radiation-clock low-momentum reflection phase and universal superselection crossover of the actual LQC Jacobi operator

Extend radiation-lqc-flux-spectrum.md and radiation-lqc-weyl-density.md for the original Pawłowski–Pierini–Wilson-Ewing [arXiv:1404.4036](https://arxiv.org/html/1404.4036) radiation-dominated LQC quantum difference operator. Those notes proved the true operator is limit point, pure ac and gave the actual local spectral density and distinct thresholds on its positive semilattices. Here we derive the actual low-momentum reflection phase relative to the WDW radial coordinate and a uniform crossover formula as the boundary-factor change at ε=2 is approached jointly with zero clock momentum. This confirms a genuine nonuniform threshold dependence in the specified local quantum observable/scattering sector, rather than an arbitrary continuum self-adjoint extension or a numerical extrapolation. No general high-momentum cosmic-recall derivative bound is claimed.

## 1. Mesh defect controls the exact first Jost correction

Recall ν_n=ε+4n, w_n=ν_n^-2/3, r_n=(ν_n+2)^-2/3, S_n=Σ_(j<n)w_j, c_b=(max(ε−2,0))^(2/3). The true eigenvalue is E=ζ²=ω²/κ₀; the source's WDW radial phase uses k=(3/4)ζ. In the exact scaled flux variables Y=(u,p/ζ) the transfer is
    T_n=[[1−ζ² r_n w_n, ζ r_n], [−ζ w_n,1]].
Relative to exp(ζ w_n A), A=[[0,1],[-1,0]], its first-order defect at every fixed n is
    (T_n−exp(ζ w_n A))/ζ → (r_n−w_n) B,
    B=[[0,1],[0,0]].
The summable estimate
    ||T_n−exp(ζ w_n A)|| ≤ C[|ζ||r_n−w_n|+|ζ|² w_n²]
holds uniformly for ζ near zero and for ε in any compact subset of (0,4], in particular across ε=2. Use the actual outgoing Volterra construction from radiation-lqc-weyl-density.md: diagonalize A by the fixed basis v_+=(1,i),v_-=(1,−i) and factor out e^(iζ S_n); the diagonal-relative outgoing variable is written Z_n as in that note, tending to e1=(1,0). Its exact upper-half-plane backward kernels have modulus at most one and its perturbation matrices G_n have total norm O(|ζ|). For all sufficiently small ζ one therefore has Z_n=e1+O(|ζ|) uniformly in n and in the compact ε range. Divide the n=0 Volterra equations by ζ after subtracting e1. At every fixed j the kernels tend to one, and G_j/ζ tends to the corresponding constant-basis image of (r_j−w_j)B; the termwise limit is justified by the uniform summable majorant |r_j−w_j|+Cw_j² and the uniform bound on Z. Transforming back at S₀=0 gives the exact first correction
    (u₀^+,p_-1^+/ζ)
       = v_+ − ζ Σ_(j≥0)(r_j−w_j) B v_+ + o(|ζ|)
       = (1+iζ D_ε, i)+o(|ζ|),
    D_ε=Σ_(j≥0)(w_j−r_j)>0.
Here B v_+=(i,0). In particular
    u₀^+=1+iζ D_ε+o(|ζ|), p_-1^+=iζ+o(|ζ|²).
This is a precise first-order improvement of the previous O-estimates and follows from the true half-line transfer, not from a formal reflection at a chosen volume cutoff. The simpler uniform bounds u₀^+=1+O(|ζ|), p_-1^+=iζ+O(|ζ|²) remain valid jointly as ε→2.

The finite mesh sum D_ε has the useful exact convergent expression
    D_ε=4^(-2/3)[ζ_H(2/3,ε/4)−ζ_H(2/3,(ε+2)/4)],
where ζ_H denotes the Hurwitz function and the formula is justified by the convergent difference of its shifted defining sums, continued to s=2/3 (no separately divergent sums have been subtracted without regularization). Equivalently D_ε is the directly convergent sum above, which suffices for all statements below.

## 2. Reflection amplitude from the actual first-site condition

For real ζ>0, the two true unit phase Jost waves in the S_n coordinate are u^+ and u^−=overline(u^+), with exact nonzero flux W=2iζ. Define the original left boundary residual B_ε(ζ)=c_b u₀^+−p_-1^+ (here B_ε is distinct from the constant matrix B in §1). The unique physical regular solution satisfying p_-1=c_b u₀ is a nonzero combination A u^-+D u^+, for which A overline(B_ε)+D B_ε=0. Therefore its exact reflected/incident coefficient is
    ℛ_ε(ζ)=D/A=−overline(B_ε)/B_ε, |ℛ_ε|=1.
The boundary residual cannot vanish on the real positive spectrum due to conserved flux, so the formula has no excluded positive wave number. It is the actual clock-scattering coefficient relative to the normalized discrete optical coordinate S_n.

For 0<ε≤2 the true left penalty c_b is zero and the sharper first-order Jost correction gives B_ε=−iζ+o(ζ²), hence
    ℛ_ε(ζ)=1+o(ζ)
in the S_n coordinate. For 2<ε≤4, c_b>0 and
    B_ε=c_b+iζ(c_b D_ε−1)+o(ζ),
    ℛ_ε(ζ)=−exp[−2iζ(D_ε−1/c_b)+o(ζ)].
Thus the positive semilattices have genuine Neumann-like vs positive-penalty low-frequency reflection limits +1 and −1 respectively, even though all their infinite endpoint self-adjoint extensions are uniquely determined by the original difference operator.

## 3. Actual WDW radial coordinate phase (finite lattice endpoint shift included)

The ordinary WDW radial coordinate in the source is ν^(1/3). Exact asymptotics of the genuine increment sum give
    S_n=(3/4)ν_n^(1/3)+s_ε+O(ν_n^-2/3),
    s_ε=4^(-2/3) ζ_H(2/3,ε/4).
The finite constant follows by the Euler-summation identity for the partial Hurwitz sum, using ζ_H(2/3,N)∼−3N^(1/3)+(1/2)N^-2/3. It can also simply be defined by the convergent limit of S_n−(3/4)ν_n^(1/3), avoiding any analytic continuation convention. The radiation clock normalization is ζ=4k/3, so u^±∼e^(±ikν^(1/3))e^(±iζ s_ε). Consequently the reflection coefficient relative to the actual WDW radial plane waves is ℛ_WDW=ℛ_ε exp(2iζ s_ε), and
    for ε≤2:
        ℛ_WDW=exp(2iζ s_ε+o(ζ));
    for ε>2:
        ℛ_WDW=−exp(2iζ[s_ε−D_ε+1/c_b]+o(ζ)).
Since D_ε=s_ε−s_(ε+2), where s_(ε+2) is the same mathematical increment constant with that initial argument, the latter phase length is s_(ε+2)+1/c_b. This is a finite physical low-frequency phase relation of the actual discrete quantum radiation clock, not a choice of a WDW extension parameter. It also identifies the diverging low-frequency length as ε approaches 2 from above. The apparent phase discontinuity at exactly zero and ε=2 cannot be interpreted as a discontinuity of physical finite-frequency evolution; the joint crossover must be resolved, as follows.

## 4. Uniform genuine sector/clock threshold crossover

Let ε approach 2 from above while real ζ→0 at *any relative rate*, so c_b=(ε−2)^(2/3)→0. From the uniform small-ζ Volterra estimates, 
    B_ε(ζ)=c_b−iζ+O(c_b ζ+ζ²).
Since |c_b−iζ|=√(c_b²+ζ²), the relative error is uniformly O(ζ), irrespective of c_b/ζ. Thus the exact incident/reflected ratio satisfies
    ℛ_ε(ζ)=−(c_b+iζ)/(c_b−iζ)+O(ζ),
uniformly in this joint regime. The harmless WDW coordinate phase factor exp(2iζs_ε) tends uniformly to one since s_ε is continuous near ε=2. This interpolation is genuine: for ζ/c_b→0 it gives −1; for ζ/c_b→∞ it gives +1; for any finite positive ratio it gives a definite intermediate phase. It is not an imposed Robin boundary in the continuum; it follows from the original positive-semiaxis Jacobi penalty and exact Jost expansion.

Moreover the exact local physical site spectral density from the previous radiation-LQC note is
    dμ/dE = w₀ ζ/(π|B_ε(ζ)|²) .
The same uniform residual estimate proves the complete threshold crossover kernel
    dμ/dE = [w₀ ζ/(π(c_b²+ζ²))][1+O(ζ)],
    dμ/dk = [ (32/9)w₀ k ζ/(π(c_b²+ζ²)) ][1+O(ζ)],
where E=ζ²=16k²/9 and w₀=ε^-2/3. The relevant clock frequency scale is therefore ζ∼c_b∼(ε−2)^(2/3), or E∼(ε−2)^(4/3). Well below that scale the normalized minimum-site spectral density in k is quadratically suppressed; well above it (still small k) it approaches the nonzero ε≤2 threshold. This exactly explains the noncommuting sector and zero-momentum limits in the prior site result while preserving ordinary continuity at every positive clock frequency.

These are low-momentum properties of a specific localized minimum-volume observable for the actual radiation-clock quantum ordering. They do not imply failure of semiclassical sector equivalence at large volume/momentum, nor any new arbitrary self-adjoint extension (the actual evolution was already proved essentially self-adjoint). Nor do the o(ζ) phase expansions by themselves prove uniform derivatives of the phase at all k or the complete cosmic-recall estimates. Finite Lean RadiationClockSectorCrossover checks field-generic first-order residual arithmetic and exact clock/spectral scale identities; the uniform transfer and reflection/spectral limits are analytical.
