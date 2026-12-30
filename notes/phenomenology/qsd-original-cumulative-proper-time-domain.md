[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# An exact domain criterion for the original unconfined elapsed proper-time observable

Use precisely the positive self-adjoint instantaneous rate in [the fully unbounded original QSD four-ray scalar experiment](../kinematics/ks-qsd-unconfined-instantaneous-proper-rate-and-terminal-regular-geometry.md). At each finite apparatus and compatible original self-adjoint extension, its positive band Hilbert space is Pℋ, K=sqrt(Θ)|P with 0<k_- I≤K≤k_+ I, C=P V^(-1/2)P (zero on the genuine volume kernel), J=CKC and R=J^(-1). Here C is bounded positive injective, V retains its entire original unbounded spectrum, and R is a genuine positive self-adjoint instantaneous rate, R≥rI for r=g/k_+>0. All these facts were established for the actual original source. The following result constructs its exact integrated spectral interface without assuming a finite first moment or an artificial physical volume clamp.

The integrated form has a normal finite-valued self-adjoint duration on all of Pℋ **if and only if** its genuine first-rate domain is dense. It always defines an extended spectral measurement with a possible +∞ outcome. The prior actual uniform logarithmic moments neither establish density nor exclude the +∞ sector. A simple counterexample below shows that even uniform half-rate moments and initial finite first-rate moment do not settle this domain question from the reciprocal-clock identities alone. This is explicitly not a counterexample to the actual QSD Hamiltonian.

## The exact instantaneous first-rate domain

On the positive band one has the operator-form inequalities

    k_- C² ≤ J ≤ k_+ C².

For any bounded positive injective S on a Hilbert space, the closed extended form of S^(-1) is

    ||S^(-1/2) y||² = sup_x [2 Re⟨y,x⟩ − ⟨x,Sx⟩],

with the right side +∞ outside Ran(S^(1/2)). To verify this identity without assuming the domain, use that if the supremum is finite then scaling x gives |⟨y,x⟩|≤M ||S^(1/2)x||. Since S^(1/2) has dense range, the Riesz representation theorem gives y=S^(1/2)u for a unique u. Substitution and density then turn the supremum into ||u||². The converse and the value are the same completed square.

Applying it with S=J and with C², and using the two operator inequalities, yields the exact extended quadratic inequality

    k_+^(-1)||C^(-1)y||² ≤ ||R^(1/2)y||² ≤ k_-^(-1)||C^(-1)y||².

Either both sides are finite or both are infinite. In particular Dom(R^(1/2))=Ran(C), not simply Ran(C^(1/2)). The latter is dense and was used in the existing **half-rate** estimate; it is not the required first-rate domain. This is a genuine equivalence for the actual C=P V^(-1/2)P, even when P does not commute with V. No false operator-monotonicity of the inverse square is invoked.

Let U_s=exp(-i s K/eta) on this actual selected branch and T>0. The necessary and sufficient finite-first-moment domain of the actual elapsed rate is consequently

    D_T={ψ ∈ Pℋ : U_sψ∈Ran(C) for almost every s∈[0,T],
                     ∫_0^T ||C^(-1)U_sψ||² ds <∞}.

The original elapsed quadratic form on this domain is q_T(ψ)=∫||R^(1/2)U_sψ||² ds. It has lower bound rT||ψ||². This is not a claim that scalar evolution preserves the domain.

## Exact construction by monotone bounded forms, with no retained cutoff

For M≥r let R_M=min(R,M) by the actual spectral calculus and Q_M(T)=∫_0^T U_s^* R_M U_s ds. Each Q_M is bounded self-adjoint and at least rT I; the norm-continuous integral exists since K is bounded. The forms q_M are increasing, and monotone convergence in the true spectral integral at each s followed by monotone convergence in s gives q_T=sup_M q_M as an extended positive form. Its domain is exactly D_T above. It is closed on the closure E_T of D_T: if ψ_n converges in Hilbert norm and is Cauchy in the q_T form norm, then the bounded q_M lower semicontinuity and supremum identity give convergence in the form norm to that limit. Equivalently, the map ψ↦(s↦R^(1/2)U_sψ) into L²([0,T],Pℋ) is a closed linear operator on D_T, by subsequential almost-everywhere limits and closedness of R^(1/2).

For an explicit spectral construction set B_M=(I+Q_M)^(-1). The bounded positive operators B_M decrease in operator order and have a strong limit B≥0. Existence follows from scalar monotonicity and the estimate ||(B_M−B_L)x||²≤||(B_M−B_L)||⟨x,(B_M−B_L)x⟩ for L≥M, with the uniform bound at most one. For an arbitrary x let y_M=B_M x and y=Bx. The resolvent equation gives

    ||y_M||²+q_M(y_M)=Re⟨y_M,x⟩≤||x||².

Since y_M→y strongly, for each fixed cutoff L the bounded form q_L(y_M) converges to q_L(y) and is bounded by ||x||² once M≥L. Thus y∈D_T. For z∈D_T take the exact finite resolvent identity

    ⟨z,x⟩=⟨z,y_M⟩+q_M(z,y_M).

Pass first in the fixed-cutoff part q_L(z,y_M). Its remainder (q_M−q_L)(z,y_M) is bounded in absolute value by sqrt((q_T(z)−q_L(z)) q_M(y_M)) by Cauchy–Schwarz for the actual positive difference form. It tends uniformly to zero as L→∞. The analogous tail with y is also controlled. Hence

    ⟨z,x⟩=⟨z,y⟩+q_T(z,y),   z∈D_T.

This proves ker(B)=E_T^⊥: if x⊥E_T the equation with z=y implies y=0; conversely Bx=0 makes x orthogonal to every z∈D_T. On E_T the bounded positive B is injective with dense range and B≤(1+rT)^(-1)I. Therefore D_fin=B^(-1)−I defines a positive self-adjoint operator there. The preceding variational identity identifies its closed positive form with q_T (the ordinary representation theorem for densely defined closed positive forms on E_T). In particular Dom(D_fin^(1/2)) is exactly D_T and D_fin≥rT I.

No replacement of the unbounded true instantaneous R remains in this definition: on the actual compactified duration interval [rT,+∞], use the genuine spectral resolution of B under the transformation b↦b^(-1)−1, with b=0 interpreted as +∞. This gives a normalized projection-valued measure on all of Pℋ. For every prepared state its probability of a finite elapsed result is exactly ||P_(E_T)ψ||²; +∞ has spectral effect I−P_(E_T). All bounded continuous functions of this compactified observable are strong limits of the corresponding functions of Q_M, since they are continuous functions of (I+Q_M)^(-1). This provides a genuine cutoff-independent *extended* cumulative-duration readout from the actual rate. A normal finite-valued self-adjoint cumulative duration corresponding to these forms exists on all of Pℋ precisely when E_T=Pℋ. Even if a state has finite outcome with probability one, its first moment can still diverge unless it belongs to D_T. Thus D_T density, probability of finite duration, and finite first moment are different assertions.

## The actual normalized time/geometry protocol on the finite sector

If E_T is nonzero, the exact finite-chart joint normalization has an untruncated extension on E_T. Define the true isometry W:E_T→L²([0,T],Pℋ) by

    (Wξ)(s)=R^(1/2) U_s D_fin^(-1/2)ξ.

Indeed D_fin^(-1/2) is bounded on E_T, maps into the form domain D_T, and the form identity gives ||Wξ||²=||ξ||². For any bounded positive actual geometry effect 0≤X≤I and measurable scalar interval I⊂[0,T],

    F_X(I)=W* (1_I⊗X) W.

This is a positive countably additive joint measure, normalized together with X's genuine complementary effect since W*W=I_(E_T). The order of the two positive-rate wings is the same as in the previous proper-duration protocol: equivalently the integral in its form sense is of U_s^* R^(1/2) X R^(1/2) U_s, with both D_fin^(-1/2) normalization wings. It does not interchange geometry and volume-rate operators. The total scalar-bin measure is F_I, and the complementary sector E_T^⊥ is a separate +∞/failure outcome, not an unobserved postselection. This statement does not prove E_T nonzero for the particular unbounded QSD initial packet and does not turn the prior positive scalar-time geometry contrast into a finite elapsed-proper-time one.

## Why the existing logarithmic moments cannot supply the missing domain

The following elementary reciprocal-clock model is **not original QSD**. It is given only to disprove an implication from the instantaneous positive-frequency hypotheses and moment estimates themselves. Work on ℓ²(n≥1), C=diag(1/n), V=C^(-2)=diag(n²), P=I. Let η be the normalized vector with components η_n=c n^(-5/4). Its squared C^(-1/2) norm is a constant times Σ n^(-3/2)<∞; its squared C^(-1) norm is a constant times Σ n^(-1/2)=∞. Thus η∈Ran(C^(1/2)) but η∉Ran(C). Set

    K=I+|η⟩⟨η|,   J=CKC,   R=J^(-1).

The positive compact K band lies in [1,2]. The full rate is positive self-adjoint and satisfies exactly the reciprocal identities above, with a genuine positive volume gap. Let the normalized initial state be e_1, which belongs to Ran(C), so it has finite first-rate moment initially. In scalar units eta=1,

    U_s e_1=e^(-is)e_1+(e^(-2is)−e^(-is))⟨η,e_1⟩η.

For any s not a multiple of 2π the second coefficient is nonzero. The vector cannot lie in Ran(C), since otherwise η, after subtracting the e_1 term, would be in that linear space. In contrast both e_1 and η lie in Ran(C^(1/2)). From J≥C², the inverse-square-root operator inequality (regularize both sides and apply operator monotonicity of inverse square root) gives ||R^(1/4)y||²≤||C^(-1/2)y||² there. The uniform bound on the two coefficients proves a uniform finite half-rate moment for U_s e_1, at all s, which is strictly stronger than every uniform logarithmic moment used in the original construction. Nonetheless its first moment is infinite at almost every s in every nonzero duration interval.

For any ψ, U_sψ=e^(-is)ψ+(e^(-2is)−e^(-is))⟨η,ψ⟩η. If ψ belongs to D_T, choose two times from its full-measure first-rate domain with different e^(-is); subtracting the rescaled vectors in Ran(C) forces ⟨η,ψ⟩=0. Then ψ belongs to Ran(C), and conversely those two conditions suffice. Thus for every T>0

    D_T = Ran(C) ∩ η^⊥,   E_T=η^⊥.

The closure identity follows from density of Ran(C) and subtracting the η component of its approximants by a fixed multiple of e_1, which lies in Ran(C) and has nonzero η overlap. Consequently the exact elapsed projection-valued measure has a nonzero +∞ sector |η⟩⟨η| although the instantaneous rate has the stated uniform half-rate moments on the chosen trajectory. The actual initial e_1 has +∞ probability |⟨η,e_1⟩|²>0. This is not an assertion about the genuine original QSD matrix or its graph-degree selection rules; it demonstrates the exact insufficiency of the available form/moment bridge by itself.

## Concrete missing original-source estimate

The previous true four-ray rate proof controls for each finite-history u the half-order image C^(-1/2)Pu, using the exact V^(1/4) volume wing. A first-rate image would instead require the actual stronger dual bound

    |⟨Pu,x⟩| ≤ M_u ||C x||,   x∈Pℋ.

The identity obtained directly from the original full volume yields |⟨Pu,x⟩|≤||V^(1/2)u|| ||V^(-1/2)x||, but one cannot replace the last norm by ||P V^(-1/2)x||. Their exact difference in squared norm on the band is the nonnegative leakage ||(1−P)V^(-1/2)x||². No control of that leakage relative to ||C x|| has been proved. Even bounding the initial Pu first moment does not by itself propagate the domain, as the counterexample shows. A concrete sufficient original-source estimate would be boundedness of the similarity C^(-1) K C on the whole band with its genuine C range invariant under K: then K C=C L for bounded L, the actual power series of bounded K and L gives U_s C=C exp(-is L/eta), and every vector in the dense range of C belongs to D_T. It is not claimed that the actual unbounded QSD source satisfies this sufficient estimate. It pinpoints a true volume-frequency wing condition distinct from the old finite-grade moment estimates; it cannot be inferred from logarithmic tightness.

The present exact integrated-domain interface and counterexample isolate what must still be proved for a normal finite original elapsed proper time. The earlier resource result for near-bare positive-frequency preparation is independently compatible with this conclusion: neither increasing driver copies nor obtaining a finite instantaneous terminal-rate bin supplies the first-rate domain of an evolving unbounded clock.
