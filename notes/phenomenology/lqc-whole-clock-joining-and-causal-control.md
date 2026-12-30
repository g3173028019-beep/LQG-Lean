[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Gluing the actual maximal constraint across a finite clock and optimal preparation by a compact-clock source

Use the original coupled operator C, scalar clock change τ=exp(aφ), H_τ and Hilbert scale from the [full right graph](lqc-right-halfline-complete-boundary-pair.md). All statements below retain every positive physical oriented volume n. Write Z_s=K_s⊕K_s for the two signs of a future scattering trace; X_s=K_s⊕K_{s−1} is its Cauchy counterpart. In particular right weak inhomogeneous traces live in Z₀, not generally in Z₁.

## No extra matching degree of freedom on the whole scalar line

For a finite cut φ=Φ, local maximal solutions on either side have limiting jets (Ψ,∂φΨ)(Φ) in X₀ even for an arbitrary spatially weak graph element. Indeed forcing in a compact collar gives a strict X₁ Duhamel correction with continuous traces. Subtract it and use the homogeneous X₀ regularity and reversible propagator. The local jet is bounded in the collar graph norm: subtract the particular solution starting from zero at an interior collar clock; the homogeneous finite-window position observability estimate controls its jet by the L² position on a smaller collar interval. Smooth positive scalar prefactors in changing (Ψ,∂φΨ) to (u,u') are invertible at Φ. Testing finite volume componentwise, joining a left/right pair of graph functions gives a whole-line graph exactly when both jets agree: in −∂φ² the singular part is −[Ψ']δ_Φ−[Ψ]δ'_Φ. A smooth finite-volume test can prescribe its value and first derivative separately, so neither distribution can hide in an L² source. The other original terms differentiate only in volume, not across Φ.

On the right write Ψ=Ph+V F_R and C*Ψ=F_R. At Φ the jet is M h+K F_R, with M:Z₀→X₀ a bounded isomorphism (true complete two-sided wave map to finite Cauchy data) and K:H_R→X₁ bounded (the strict zero-right-trace forced solution). Therefore for **every** left maximal graph function Ψ_L and **every** F_R in the right auxiliary space, there is exactly one global maximal graph solution continuing these data:

    h=M⁻¹[jet(Ψ_L)−K F_R],   Ψ_R=Ph+VF_R,
    C*Ψ=(C_L*Ψ_L,F_R).

Conversely every global maximal graph arises this way. This is a bounded graph-norm isomorphism Dom C* ≃ Dom C_L* ⊕ H_R. Restriction is bounded in one direction; the local collar estimate, bounded M⁻¹ and the full right graph estimates give the inverse. It joins the two *actual* scalar domains rather than changing boundary conditions at a finite clock. It says nothing about the arbitrary left maximal jet being onto X₀. More generally at any spectral z the homogeneous weak right wave solution extending any given finite jet still belongs to H_R, by the bounded Volterra construction at fixed z. Thus the allowable whole-line defect function at z is determined exactly by the square-integrable left solution, with unique ordinary finite-clock matching. In particular one must not infer a global zero eigenvector from the infinite right endpoint's zero solutions.

## Exactly which physical late traces can a finite-duration source prepare?

Fix any nonempty bounded scalar interval I; let C*v_F=F, where F∈L²(I;K), with v_F identically zero before I. Initial-value Duhamel gives a unique v_F at all finite clocks, strict in X₁ through I; after I it is a true homogeneous solution with some r=(r₊,r₋)∈Z₁ and auxiliary-square-integrable in the entire future. Hence v_F is in the actual whole-line maximal graph with ∥v_F∥+∥C*v_F∥≤C_I∥F∥. It is the **unique** whole auxiliary preimage of F under C*: by the [zero point spectrum theorem](lqc-negative-exponential-no-zero-point-spectrum.md), the difference of any other such preimage is zero already on the past. This uniqueness does not put v_F in every self-adjoint extension's domain.

Let P_I be the full homogeneous zero-wave map restricted to I, so p=P_I*F is a pair in Z₀. An exact mixed Green identity gives the signed dual control law

    p₊=−2ia D r₊,                     p₋=+2ia D r₋,                   (1)

with D=dN and conjugation in the first argument. For smooth test trace g, integrate <C*v_F,Pg>−<v_F,C*Pg>. The past term vanishes, and the future Wronskian is 2ia(<D r₊,g₊>−<D r₋,g₋>). For fixed strict r each pairing is continuous for all weak g∈Z₀, including infinite first-moment states; equality extends by density. Thus (1) does not try to pair two arbitrary weak traces. It uses the true interacting P_I on the observation window, not a pure free oscillator approximation.

The bound below in the [clock-observation note](lqc-weak-right-observability-and-spectral-variation.md) gives G_I=P_I*P_I≥c_I I, even though I may be arbitrarily short. For any target r∈Z₁, take p as in (1). Then the actual source of smallest L² clock norm attaining r, and its exact cost, are

    F_min=P_I G_I⁻¹p,                 min∥F∥²=<p,G_I⁻¹p>.

All other sources differ by an element of ker P_I*, orthogonal to F_min. This shows the *exact* causal control range is Z₁: it is one full volume degree stricter than the space of all normalizable future traces. Selecting a normalizable tail as a boundary condition and creating it using a finite-energy scalar-window source on zero past data are different operations. For real target r₋=conj(r₊) the source can be real, since the original evolution, trace conjugation and Gram inverse preserve this reality. A general L² minimizing source need not have finite volume support; those of finite volume and smooth clock support are dense approximants in the stated norm.

An explicit late-clock preparation cost follows without diagonalizing the genuine finite-clock interacting evolution. For fixed R>1 choose I corresponding to τ∈[T,RT]. The positive auxiliary Gram on I is the difference of the two tail Grams, with uniform estimate

    G_I=(1−1/R)/(aT) [I+O_R(T⁻¹)]      in operator norm.

This follows by applying the previous total tail Gram estimate at T and RT. Inverting in operator norm proves, uniformly over every strict target, with the zero target understood separately,

    min∥F∥²={4a³T/(1−1/R)}(∥D r₊∥²+∥D r₋∥²)[1+O_R(T⁻¹)].

The exact phase-dependent subleading corrections remain in G_I; this is not an assertion of separate free volume dynamics. In the original clock such intervals have fixed length (log R)/a. A unit target in a single high-volume number channel thus costs order n² in squared source norm, and the cost also grows linearly in exp(aφ_start) at fixed clock interval length.

The targeted Lean 4.37.1 leaf `LQCExponentialClockJoiningAndControl.lean` checks uniqueness of the actual affine gluing chart, independent distribution jets, conjugate-first Wronskian/source signs, complex preparation norm, tail subtraction and the orthogonal minimum algebra. Hilbert-space trace regularity, strong propagators, density and controllability are analytic.
