[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True radiation-LQC high-frequency scattering action and its effective bounce time-intercept

Use exactly the original quantum difference Hamiltonian of Pawłowski–Pierini–Wilson-Ewing, arXiv:1404.4036, Phys.Rev.D90.123538 ([source](https://arxiv.org/html/1404.4036)), Eqs.36,41–42,111. The preceding radiation-lqc-flux-spectrum.md established the true uncut operator's self-adjointness, absolute continuity and fixed-energy asymptotics by its flux transfer. This note proves a high-energy theorem independent of low-offset analysis, including a quantitative comparison with the *published effective Hamiltonian* Eqs.69–71. The phase in Eq.111 has a precise high-frequency integrated asymptotic. We do not differentiate a mere asymptotic as if its remainder were differentiable or small after differentiation.

## 1. Precisely normalized recurrence and phase lift

Recall ν_n=ε+4n>0, d_n=ν_n^(1/3), w_n=d_n^-2, c_n=(ν_n+2)^(2/3), r_n=c_n^-1, c_b=(max(ε−2,0))^(2/3), fixed 0<ε≤4. The true weighted variables u=dψ obey at energy H=Θ/κ₀=ζ²
    p_n=p_(n−1)−ζ² w_n u_n, u_(n+1)=u_n+r_n p_n,
    u₀=1, p_-1=c_b.
The source's Eqs.36,42 give ζ²=(16/9)k² exactly, so ζ=4k/3. Let Y_n=(u_n,p_(n−1)/ζ) for ζ>0. Define its real argument Θ_n by continuously following two actual shears in every step: (u,v)→(u,v−ζ w_n u) and then (u,v')→(u+ζ r_n v',v'). Interpolate each shear parameter linearly from zero. Its argument is monotonically nonincreasing along both operations because the oriented cross products with their tangent vectors are respectively −ζw_n u² and −ζr_n(v')², with denominator |Y|²>0. The initial angle is atan(c_b/ζ) in [0,π/2). No projective phase wraps are hidden. In particular the lift works through the entire forbidden region, including alternating signs and the turning point; we do not make a WKB approximation in that region.

The free transfer at fixed ζ has phase ζS_n, S_n=Σ_(j<n)w_j, with S_n=(3/4)ν_n^(1/3)+s_ε+o(1). Because the fixed-energy conjugated transfer has summable error, as previously proved, the nonzero regular solution is a standing wave u_n=C cos(ζS_n+δ)+o(1), p_(n−1)/ζ=−C sin(ζS_n+δ)+o(1), C>0. The lifted argument limit is thus −Θ_n−ζ S_n→δ for the corresponding branch; the angular increment estimate below gives a direct convergent definition as well. The source fixes real e_k with positive first entry in Sec.III.1.3, so its auxiliary standing-wave phase Eq.111 can be chosen continuously, and equals
    φ(k)=lim_(n→∞)(−Θ_n−k ν_n^(1/3))=δ+ζ s_ε,
up to one constant multiple of 2π (or π if ignoring the standing wave amplitude sign). Any such constant is irrelevant below. Their improved auxiliary functions Eq.112 have the same asymptotic phase at each fixed k, since all extra powers decay as ν→∞.

## 2. Tail estimate uniform at high frequency

The exact transfer on Y is M_n=[[1−ζ²r_nw_n,ζr_n],[-ζw_n,1]]. Compare with rotation by angle −ζ w_n. Uniformly for n≥N_L(ζ)=floor(L ζ^(3/2)/4) with any sufficiently large fixed L and ζ sufficiently large, ζw_n and ζr_n are less than (say) 1/10, and
    ||M_n−Rot(−ζw_n)|| ≤ C(ζ|r_n−w_n|+ζ²w_n²).
This follows by expanding sine and cosine only to first order with uniform bounded second derivatives; both shears have small angles in this region, so there is no ambiguity in their angular lift. The discrepancy in the two lifted angular outputs relative to any nonzero input Y is bounded by a universal constant times this matrix norm, since the rotated vector has the same length and the exact matrix is uniformly close to it. Thus
    |Σ_(n≥N_L)[(−Θ_(n+1)+Θ_n)−ζw_n]|
       ≤ C sum_(n≥N_L)(ζ|r_n−w_n|+ζ²w_n²)
       ≤ C(ζ N_L^(-2/3)+ζ² N_L^(-1/3)).
Here |r_n−w_n|≤C n^-5/3, w_n²≤C n^-4/3 in the actual tail. The bound is O(L^-2/3)+O(ζ^(3/2)L^-1/3). Consequently
    limsup_(ζ→∞) ζ^-3/2 |φ(3ζ/4)−[−Θ_(N_L)−(3ζ/4)ν_(N_L)^(1/3)]|
       ≤ C L^-1/3.
To account for replacing the tail S phase by the WDW coordinate at the finite endpoint, note that S_N−(3/4)ν_N^(1/3)−s_ε=O(N^-2/3) by sum-integral comparison; multiplying by ζ adds O(L^-2/3), harmless. This is the required uniform control for two different infinite limits, not an exchange based on fixed-k convergence alone.

## 3. Actual finite Sturm count and local density of states

Let H_N be the true first N-site compression in the weighted space, with u_N=0. Its positive form is c_b|u₀|²+Σ_(n=0)^(N−1)c_n|u_(n+1)−u_n|² with u_N=0, and Hilbert norm Σ_(n<N) w_n|u_n|². By the discrete Sturm oscillation theorem for irreducible Jacobi matrices with negative off-diagonals, the number K_N(ζ) of eigenvalues strictly below ζ² equals the number of sign changes in the normalized regular solution u₀,...,u_N (using one-sided interpretation at a zero). For clarity this follows from the leading principal minor recurrence for H_N−ζ²: the signs of its sequence of determinants coincide with u₀,...,u_N because all recurrence multipliers giving the determinants from u_n are positive. Sylvester's pivot inertia via adjacent determinants proves the count for nonzero minors; continuity and simple eigenvalues bound the endpoint difference by one at any exceptional energy. Equivalently, the continuous shear angle counts these sign changes: u is constant during the mass shear, and crosses zero at most once during the spring shear, with each such crossing being one clockwise passage through a vertical axis. At adjacent exact zeros use the same one-sided limit. Therefore |−Θ_N−π K_N(ζ)|≤2π uniformly in N,ζ. This connects the actual oscillatory phase to the true spectral count without invoking a semiclassical ansatz in a classically forbidden region.

For each fixed L>0 set N=N_L(ζ). We claim
    ζ^-3/2 K_N(ζ) → (1/(4π))∫₀^L θ(s) ds,
    θ(s)=2 arcsin(min(1, 1/(2s^(2/3)))).
Proof by finite-block minmax bracketing: first discard the initial s<δ portion where s=ν/ζ^(3/2). The first δ ζ^(3/2)/4+O(1) sites can contribute at most that many to the normalized error; deleting their connecting bond is rank one, and the fixed first-site penalty stays irrelevant. Partition [δ,L] into finitely many subintervals. Remove the joining springs and the final Dirichlet diagonal term. Each removed spring changes the original self-adjoint finite matrix by rank one in the weighted Euclidean representation, so the removed terms change K_N by at most the number of cuts; division by ζ^(3/2) makes this vanish at any fixed partition. Each free block has constant comparison form: uniformly for its s interval [a,b]⊂[δ,L], the true c_n/ζ lie between a^(2/3)+o(1) and b^(2/3)+o(1), and ζ w_n between b^(-2/3)+o(1) and a^(-2/3)+o(1) as ζ→∞. By generalized Rayleigh quotient minmax, the actual block H/ζ² spectrum is bracketed by a^(4/3)+o(1) and b^(4/3)+o(1) times the ordinary free path Laplacian. The latter on m consecutive sites with only internal nearest-neighbor bonds has eigenvalues 2−2cos(π j/m), j=0,...,m−1, obtained by the usual reflected half-cell cosine modes. Thus its normalized number ≤1 after multiplication by s^(4/3) tends to θ(s)/π. Each block contains (b−a)ζ^(3/2)/4+O(1) sites. Refining the fixed partition between the lower and upper count sums and then taking δ→0 proves the formula; θ has the continuous saturated value π for 0<s≤2^-3/2. Endpoint equality in the spectral count does not change the limiting Riemann integral. This is an elementary actual-operator integrated density-of-states theorem and retains the saturated forbidden-region count.

## 4. Exact large-frequency scattering action

At N_L, the finite rotation count and ν_N/ζ^(3/2)→L yield
    lim_(ζ→∞) ζ^-3/2 [−Θ_(N_L)−(3ζ/4)ν_(N_L)^(1/3)]
      = (1/4)∫₀^L [θ(s)−s^-2/3] ds.
The integrand is integrable at zero, and at infinity it is O(s^-2), by the small-argument arcsine remainder. The uniform tail estimate in section 2 now allows L→∞. Thus, for every fixed original positive offset,
    lim_(k→∞) φ(k)/k^(3/2) = C_φ
    C_φ=(4/3)^(3/2)/4 I,
    I=∫₀∞[θ(s)−s^-2/3] ds.
No differentiation under an uncontrolled limit was used. Evaluate I by integration by parts, since the product of the bracket with s vanishes at both endpoints. At s_t=2^-3/2 the derivative on the upper side has an integrable square-root singularity. Substitution z=1/(2s^(2/3)) gives
    I=2^-1/2 lim_(a↓0)[∫_a^1 z^-3/2 /√(1−z²) dz−2a^-1/2].
Use the exact derivative d[√(1−z²)/√z]/dz=−(z^-3/2+z^1/2)/(2√(1−z²)) to evaluate the finite part by a convergent beta integral:
    I=−2^-3/2 B(3/4,1/2).
Therefore
    C_φ=−(2/3)^(3/2) B(3/4,1/2)/4 ≈ −0.326092468394.
In particular every fixed interval 0<a<b has an exact coarse-grained phase slope,
    lim_(K→∞)[φ(bK)−φ(aK)]/K^(3/2)=C_φ(b^(3/2)−a^(3/2)).
Equivalently the distributional rescaled derivative with respect to the rescaled positive frequency converges to (3/2)C_φ √s: local uniform convergence of φ(Ks)/K^(3/2) on positive compact bands follows directly from the asymptotic. This is a rigorous averaged scattering-delay result. It alone does not provide a pointwise derivative, derivative remainder or a cosmic-recall second-derivative bound.

The source App.B.4 Eq.123 reports a numerical phase derivative asymptotic φ'(k)=A√k+o(1) with A=−0.789±0.005. At exactly its k normalization Eqs.42,94, if that stated derivative asymptotic is true in any continuous phase branch, integration from a fixed k to K necessarily gives φ(K)/K^(3/2)→2A/3. Our rigorous integrated result therefore requires A=(3/2)C_φ≈−0.489138702591, irrespective of WDW extension phase (bounded by choice of fixed extension). The two coefficients cannot both describe the same unwrapped phase normalized as the original Eq.111. This is a specific potential numerical-calibration discrepancy, not a claimed refutation of their quantum bounce or every triangle inequality. We have not independently audited author code, and no pointwise differentiated asymptotic is claimed here. The absolute-value signs or statistical implementation of their other bounds are not the subject of this note. An independent short exact-recurrence floating replay accompanies the proof only as a sanity check, not as its basis.

## 5. Nontrivial agreement with the published effective bounce clock

For a true direct quantum/effective comparison, use source Eqs.17,69–71,42 in Planck units G=ħ=c=1, retaining the dimensionless volume label ν and the wave label k of Eq.94 so no dimensional conventions mix. Put x=ν^(1/3), Π_γ=ω(k)/3>0. The effective constraint gives sin²b=x_b^4/x^4 with x_b^4=α^(2/3)Π_γ²/π. Substituting the source ω²=2(2πγ√Δ)^(1/3)k²/(γ√Δ) and α=2πγ√Δ then yields x_b²=2k/3, the exact same turning scale as the actual Jacobi dispersion threshold. Dividing the effective x equation by dA_γ/dη=Π_γ gives
    (dx/dA_γ)²=v²(1−(x_b/x)^4), v=2√π/α^(1/3)=ω'(k).
The expanding and contracting branches of the true effective bounce therefore satisfy
    v |A_γ−A_B|=∫_(x_b)^x [1−(x_b/q)^4]^-1/2 dq.
The large-x integral has a finite signed intercept D:
    D=lim_(R→∞)[∫_(x_b)^R (1−(x_b/q)^4)^-1/2 dq−R]
      =−x_b B(3/4,1/2)/4.
For instance substitute t=(x_b/q)^4 and evaluate the same finite part beta integral as in section 4. Consequently x=v|A_γ−A_B|−D+o(1) in both distant branches; the reflected outgoing-minus-incoming asymptotic auxiliary position intercept, using the original signed incoming/outgoing extension convention, has magnitude −2D. But
    D/√k=−√(2/3) B(3/4,1/2)/4=(3/2)C_φ.
The high-frequency quantum coarse-grained scattering phase derivative thus agrees exactly with the effective bounce intercept, including its nontrivial beta-function coefficient. No assertion is made that the detailed full wave packet is reproduced by effective trajectories; the physical observable checked here is the asymptotic phase/action and its frequency-averaged scattering shift. This is an actual quantum/effective crosscheck of the original published Hamiltonian, and it suggests a direct physical calibration of the numerical phase issue above.

## Status

Accompanying Lean verifies exact finite flux/trace, angle-orientation and normalization algebra. The actual Sturm count asymptotics, integral evaluation, and effective–quantum limit are analytical proofs. A small floating-point replay of the original recurrence is provided only for calibration. No GPU or full project build; no modification of earlier source evidence.
