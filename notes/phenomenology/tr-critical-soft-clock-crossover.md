[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The previously undecided γ=1 physical preparation and its crossover

Use the actual original center/outer Schur system of tr-open-soft-line-and-ordinary-density.md with the same fixed nonresonant limit remote boundary (e.g. separated integer Bessel u=−1 in each arm). Keep the parameter in the narrow physical scaling γ²=g=1+2λa, λ fixed, a=ε/4→0. At λ=0 this is **exactly γ=1**. Previous fixed-γ statements for γ≠1 cannot simply be extrapolated to this line.

The distribution of X=H/a² in the raw normalized smallest original volume e has the following **probability limit**. Put d=λ−2. On x>0 the continuous mass is
       (2/π)√x / [(x−d)²+4x] dx .
If d<0 there is additional negative mass 1−1/√(1−d) at x=−(√(1−d)−1)²; if d≥0 there is no negative mass. There is no zero atom even at d=0. The negative mass is a gravitational level excluded by the massless physical clock. For the critical γ=1 the positive preparation succeeds with probability →1/√3, not zero and not one. Its dimensionless scalar frequency √H is genuinely of order a, not √a. Under the normalized successful preparation the frequency distribution is obtained by restricting the displayed law to x>0, dividing by the positive mass, and taking √x. This law and its time-Fourier transform do not assert an exact finite-a exponential decay or absence of every unseen eigenstate on an unrelated wall.

## 1. A second original sign-changing row fixes the critical shift

Write R_a(0) for the finite-port threshold Green matrix of the outer tape K_a with its bounded-slow condition and chosen valid nonresonant far wall. It is a matrix limit on finitely many rows, not a bounded inverse on all ℓ²; its analyticity in s=√(−z) and a for fixed g was proved in the open-line note. Uniformly for real g in a small compact neighborhood of 1, the nonresonance and estimates persist: the finite transfer factors, determinants and their indicial divisors depend continuously on g; |z₀(g)|=1 on this real compact, so tail estimates are uniform and convergent finite products remain continuous. No holomorphic extension across complex g of a large-n oscillatory symbol is needed.

Take the outer function f with h_n=−1 on all noncentral sites, ψ_n=−1/√|n|. It has constant slow trace, no log and no simple carrier, hence satisfies the continued zero-frequency constraints for every nonresonant wall. An exact multiplication of the original finite band, keeping the actual real central magnitudes, gives
    K_a f=v_a+L e_−,     L=(1+g)a√(1−a)/2,
where v_a=QH e/√a and e_− is the outer n=−1+a site. Indeed before cutting, the full constant h sum is zero on every outer row except n=−1+a where it is −(1+g)a/2 for +1; deleting e supplies the v_a term for h=−1. Direct summation on the four inner links gives <v_a,f>=−(g−1)/2=−C exactly. Since R_a(0) is Hermitian on the finite ports by its negative-energy limit, R_a(0)v_a=f−L R_a(0)e_− there. Put r_−−=<e_−,R_a(0)e_−>. This yields the exact static identity
    m_a(0)=−C+(1+g)a/2+L² r_−− .
Here r_−−=O(1) throughout this nonresonant neighborhood. Thus the real center denominator at zero is
    c₀ a²−a m_a(0)= aC−2g a²+O(a³),
not the bare c₀a² or just the offcritical aC. The moving parameter C=λa makes these two computed orders equally important. The derivative of m_a(−s²) with respect to s at zero tends to −2 uniformly as g→1, a→0 (same two integer arms as in the open-line note). The higher s derivatives are uniformly bounded by the locally analytic matching system.

## 2. Exact limiting transform, residue and physical density outcomes

For fixed ζ in the upper half-plane choose σ=√(−ζ) with positive real part. The preceding expansion and exact scalar Schur identity give Stieltjes-transform convergence
    a² <e,(H−a²ζ)⁻¹ e> → 1/[d−ζ+2√(−ζ)].
The RHS is Herglotz with −iy times its value at iy tending to one as y→∞; hence the spectral probability measures converge weakly to the probability measure it determines (Stieltjes inversion, no mass lost at infinity). Its boundary value √(−x−i0)=−i√x gives the positive density above. A negative pole occurs iff σ²+2σ+d=0 has a positive σ, i.e. d<0; its spectral mass is σ/(1+σ). At d=0 the singularity is only O(|ζ|^(−1/2)), not a zero eigenvalue of the limiting measure. At d<0 the simple negative root also continues to an actual simple finite-a eigenvalue near a² times that x, for this wall: apply the real sign change and uniform first derivative to the analytic rescaled denominator on a small disk below zero, with K_a having no pole there. This is a statement about mass and that local level, not completeness of the deep negative gravitational spectrum.

Let p_+=1 when d≥0 and p_+=1/√(1−d) otherwise. The original input has positive success →p_+ and its normalized projection is spectrally concentrated at E→0. As before, ||P_a w||→b>0 but the normalized soft positive preparation becomes orthogonal to that exterior-energy port, using the limiting zero-mass property of w. Strong-resolvent convergence with slowly varying real g→1 follows by the same finite-port/tail compactness argument at E=i, whose estimates are uniform near 1. For the actual physical signed density,
    (4√a/ρ_c)ρ_± → ±√p_+ b,
each selected P-preparation (smallest site or outer normalized w) again giving both signs equally. In particular at γ=1 for the u=−1 wall b=1/8 by the explicit integer-ladder calibration, and ρ_±/ρ_c∼±3^(−1/4)/(32√a). Other density spectrum remains uniformly bounded. These conclusions concern the measurable continuum soft preparation in a specified family of genuine self-adjoint sectors, not all walls or an exact quantum-bounce cap.
