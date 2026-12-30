[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact maximal graph and the physical zero-energy Weyl map on the future scalar half-line

This result treats the actual negative-exponential densitized LQC constraint with its full countable volume lattice, not finite-volume cutoffs or a separated scalar channel. A finite lower matching clock is retained. The boundary coordinates of this section include both that cut and the future endpoint. They are **not** fluxes of two arbitrary rough states at scalar infinity.

## The inhomogeneous graph, with no source regularity in volume

Use the [complete weak zero-energy trace](lqc-complete-weak-right-volume-trace.md) and its [uniform observability](lqc-weak-right-observability-and-spectral-variation.md). Fix T>0 and Φ=(log T)/a, let H=L²((Φ,∞),dφ;K) be the original auxiliary space, and put K=ℓ²(n⁻¹), n≥1. The trace space is Z=K⊕K with its positive number norm. With τ=exp(aφ), Ψ=τ⁻¹ᐟ²u, D=dN and B=Θ/a²+1/4, the actual operator satisfies

    CΨ=−a² τ^{3/2}(u''+(D²+τ⁻² B)u).

For F∈H the forcing g(τ)=−F((log τ)/a)/(a²τ^{3/2}) therefore satisfies ∫τ²∥g∥²dτ=a⁻³∥F∥². In particular ∫_t^∞∥g∥dτ≤a⁻³ᐟ² t⁻¹ᐟ²∥F∥. In the true zero-energy Cauchy propagator U from the linked notes, form the backward integral

    Y(t)=−∫_t^∞ U(t,s)(0,g(s)) ds.

This is a strict-energy pair in X₁=K₁⊕K with norm at most C_T a⁻³ᐟ²t⁻¹ᐟ²∥F∥. Its corresponding original Ψ defines a bounded operator V:H→H; C*V=I and its scattering trace is zero. All identities are first tested on finite volume and smooth φ, then extended using the bound. Let P:Z→H be the two-sign Poisson solution at true energy zero. Its range is closed, because the finite clock observation bound already gives G=P*P≥c_T I; also aT G→I in norm as T→∞. Both P and V are built from solutions of the original coupled infinite system.

Take the minimum symmetric operator Cmin to be the closure on smooth compact clock/finite volume tests strictly inside this half-line. The adjoint is the distributional maximal operator with L² right hand side: this follows from the definition using those same tests. For Ψ∈Dom C*, put F=C*Ψ. Then Ψ−VF is a locally auxiliary-square-integrable homogeneous solution. By complete weak regularity and scattering it is Ph for a unique h∈Z, not merely for selected finite-energy data. Conversely all pairs (h,F) give maximal graph elements. Thus

    Dom C* = {Ph+VF: h∈Z,F∈H},          C*(Ph+VF)=F.

This is a boundedly invertible parametrization for graph norm: ∥Ph∥≥√c_T∥h∥, so the converse estimate follows by subtracting VF. In particular h is defined for every inhomogeneous maximal solution, without multiplying an arbitrary rough wave by a scalar cutoff.

## Regularized Green identity, arbitrary self-adjoint realizations

For a compact core η one has VCη=η: both have the same forcing and zero right trace. Testing shows C*V*=I as well. Consequently D₀=V*−V is bounded skew-adjoint and takes values in ker C*=ran P. Being skew-adjoint it vanishes on (ran P)⊥. Writing Π=P G⁻¹P* for the orthogonal projection gives

    D₀=P S P*,        S=G⁻¹ P*D₀P G⁻¹,        S*=−S.

With k=S/2 define Γ₁(Ph+VF)=P*F, Γ₀(Ph+VF)=h−kP*F. For v=Ph+VF,w=Pg+VQ put p=P*F, q=P*Q. Directly, with conjugate first argument,

    <C*v,w>−<v,C*w>
        =<p,g>−<h,q>+<S p,q>
        =<Γ₁v,Γ₀w>−<Γ₀v,Γ₁w>.

The two maps together are onto Z⊕Z: for Γ₀=r, Γ₁=p take F=PG⁻¹p and h=r+kp. The adjoint identity and surjectivity now give, exactly,

    Dom Cmin=ker Γ₀ ∩ ker Γ₁ = {VF:F∈ker P*}.

Indeed the annihilator of the maximal graph Green form is the minimal graph, since Cmin is closed, and the canonical boundary pairing on Z⊕Z is nondegenerate. This is an ordinary (onto) boundary triple. The restrictions specified by (Γ₀,Γ₁) in any closed self-adjoint linear relation on Z are self-adjoint, and exhaust them: their adjoints correspond to the boundary relation's symplectic orthogonal. Relations permit unbounded or multivalued parameters and impose no diagonal-channel assumption.

For the reference extension A₀:Γ₀=0, 0 lies in the resolvent set and

    W=A₀⁻¹=V+P kP*=(V+V*)/2.

Surjectivity follows by constructing W F, injectivity by Γ₀Ph=h. For any bounded self-adjoint parameter J with Γ₀=JΓ₁, the exact inverse is W+PJP*. In contrast Γ₁=0 has exactly PZ as zero eigenspace. This is a statement about the **right half-line**, not the spectrum of a full-line self-adjoint LQC constraint. Moreover, for J=I versus J=0 the difference of the zero-resolvent quadratic forms is ∥P*F∥². Any desired p=P*F can be probed by forcing restricted to an arbitrarily short nonempty bounded scalar interval I inside the tail: P_I=1_I P is bounded below there by the previous observation theorem, hence F=P_I(P_I*P_I)⁻¹p has support in I and P*F=p. Finite volume/smooth compact φ sources can approximate F by density. This probes a boundary coordinate, not the causal future trace prepared by an experiment with zero past data.

## Actual Weyl map about zero

For z in the resolvent of A₀ let γ(z)=(I−zW)⁻¹P. The identity γ=P+zWγ gives C*γ=zγ and Γ₀γ=I, hence the Weyl function is

    M(z)=Γ₁γ(z)=z P*(I−zW)⁻¹ P,
    M(z)−M(w)*=(z−conj(w))γ(w)*γ(z),
    M(0)=0,             M'(0)=G,              ∥aT M'(0)−I∥=O(1/T).

In particular the derivative is strictly positive and boundedly invertible in the full number trace norm. The last rate has the same a,d,b constants as the auxiliary mass bound, not a per-volume nonuniform assertion. This is a real original-constraint resolvent formula on a scalar half-line. It does not determine the left-end Weyl measure, the whole-line zero-energy rigging, or how a separately fixed full-line self-adjoint extension compares with another at the common physical threshold.

Targeted Lean 4.37.1: `LQCExponentialRightMaximalBoundaryPair.lean` checks arbitrary trace-space surjectivity, common kernel, signs of the Green coordinates, Robin chart, and exact pointwise spectral algebra for the Weyl identity and derivative. Infinite-dimensional graph bounds, maximal weak regularity, range factorization and spectral functional calculus are analytic.
