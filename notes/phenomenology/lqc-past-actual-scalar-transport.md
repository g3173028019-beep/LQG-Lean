[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# An actual long-past scalar-clock transfer, distinguished from the change of eigenbasis

Consider the original LQC negative exponential in the [exact instantaneous modes](lqc-exact-original-mode-dynamics.md). This note gives a controlled **two-clock experiment**. At two scalar times φ=−T and φ=−R T with fixed R≥1, the overlap of the instantaneous bases is not the propagation of a state through the scalar equation. At the previously delicate critical slope a=c their limits actually compress outgoing packets to *opposite sides* of the optical interval. Both limits are computed in the original 1/n Hilbert norm.

## Kinematic comparator for the same vector

Let x_T(b)=y_δ(b)/L_δ∈[0,1] and h(b)=log cot(b/4), δ=q exp(−2aT). Uniformly in b,

    |c(L_δ−y_δ(b))−min(aT,h(b))|≤C.

For b≥b*=√δ/c compare the tail optical integral with the massless integral h(b)=∫ᵦ^π [2sin(s/2)]⁻¹ds; the error is bounded by Cδ∫ᵦ^πs^-3 ds≤C. For b≤b* its remaining optical length changes by at most cb*/√δ, and h(b*)=aT+O(1). The norm factors from the rectangle yield w_j(−T)=2aT/π²+O_j(1) for each fixed j. Since cL_δ=aT+O(1), for every fixed R≥1,

    x_T(b)=max(0,1−R(1−x_RT(b)))+O_R(1/T)                       (uniformly).

Expand the same normalized original vector e_j(−T) in the K-orthonormal eigenbasis e_i(−RT). Its raw coefficients are ordinary sine coefficients in the *later basis coordinate* x_RT. Multiplication by √(w_i(−RT)/w_j(−T)) gives the actual overlap. Its limiting matrix is

    K_ij(R)=2√R∫_{1−1/R}¹ sin(iπx) sin(jπ(1−R+Rx)) dx.

In the orthonormal sine transform this represents S_R g(x)=√R g(1−R+Rx) 1_{x>1−1/R}, an isometry. Entrywise convergence of the genuine unitary change-of-basis maps plus isometry of the limiting map gives strong convergence on all fixed ℓ² vectors (weak convergence on a dense set, polarization and norm preservation). The reverse maps do not in general converge strongly to a unitary inverse. For i≠jR, K_ij=2jR^(3/2)(−1)^i sin(πi/R)/[π(i²−j²R²)]; at exact resonance i=jR it is (−1)^(i+j)/√R. For an integer R=m, labels divisible by m carry fraction 1/m of the squared norm, with the indicated index phases. So far *no* scalar dynamics has been applied.

## Solve the true scalar equation in a finite-ratio past window

Use dimensionless σ=−φ/T, z=h(b)/(aT), speed v=c/a. Put χ_T(φ,b)=T^(-1/2)F_T(σ,z). The exact original coupled equation from [the all-volume sine transform](lqc-shallow-actual-optical-energy.md) becomes

    ∂σ² F_T=v²[A_T ∂z²F_T+(1/2)(∂z A_T)∂z F_T],
    A_T=1+[q/(4c²)]exp(−2aTσ)cosh²(aTz),       z≥0, F_T(σ,0)=0.

Choose real or complex smooth F,G compactly supported in (0,1−η) on the z half-line, η>0. In the actual angular/volume Cauchy problem prepare χ_T(−T,b)=T^(-1/2)F(z), ∂φχ_T(−T,b)=−T^(-3/2)G(z), equivalently F_T(1)=F, ∂σF_T(1)=G. These smooth angular data determine genuine rapidly decaying volume amplitudes for each T. For 1≤σ≤R, if v≤1, the entire limiting free wave stays a fixed positive distance inside the receding strong-potential layer z=σ; this holds at the critical slope for *every fixed finite ratio R*. If v>1 require (v−1)(R−1)<η. The limiting field is the actual unperturbed half-line d'Alembert solution, using odd extensions:

    F_free(σ,z)=[F(z−v(σ−1))+F(z+v(σ−1))]/2
              +(1/(2v))∫_{z−v(σ−1)}^{z+v(σ−1)}G(s) ds.

On a slightly enlarged cone still strictly inside |z|<σ this is a controlled strong approximation, not an assumption of zero wall. All derivatives through any fixed order of A_T−1 there are O(T^k exp(−κT)). To justify comparison without boundary-contamination assumptions, smoothly replace A_T by one *outside* that cone and extend evenly in z. The resulting global uniformly hyperbolic comparison equation has speed at most v+O(exp(−κ'T)); finite propagation for data in |z|≤1−η keeps its solution strictly inside the region where coefficients are exactly original. Its odd compact-support solution therefore also solves the full original equation, including the angular endpoints, and finite-scalar-time uniqueness identifies the two. Ordinary fixed-σ-interval Sobolev energy estimates for the difference from the above free field, with residual v²[(A_T−1)F_zz+(∂z A_T)F_z/2], give uniform convergence in every fixed Cauchy Sobolev order (indeed exponentially with a polynomial factor).

To recover the observable on the *original* Hilbert space let d_i(T,σ)=〈e_i(−σT),u_T(−σT)〉_K be the physical instantaneous spectral amplitudes of the evolved field. Then in ℓ² over all i,

    d_i(T,σ) → [2√(2aσ)/π]∫₀¹ F_free(σ,σ(1−x)) sin(iπx) dx.

For each fixed i this follows from the uniform angular clip and the exact modes' K weights. More precisely on the support, z=σ(1−x_{σT})+O(1/T); the function is identically zero beyond the strict causal margin. The absolute derivative |dz/dx_{σT}|=(c L_{σT}/(aT))√A_T stays uniformly bounded there. Hence the sine coefficients of the angular profiles have bounded squared H¹ sum, whereas w_i(−σT)/T≤i/T+C_R from coth u≤1+1/u. Their high-mode squared tails are uniformly small. This proves convergence in the actual auxiliary norm and gives lim ∥u_T(−σT)∥²=(4a/π²)∫₀^σ |F_free(σ,z)|² dz. This is not a flat-angular-norm substitution.

## An explicit critical clock readout

At a=c prepare the directional data G=−F'. Its solution stays outgoing for σ>1 and is F_free(σ,z)=F(z−(σ−1)), supported strictly inside the wall; the reflected negative-z copy never enters the physical half-line. Write g(x)=F(1−x) for its initial whole angular profile. The *true scalar propagation* from age T to R T in this limit acts on the normalized profile as

    P_R g(x)=√R g(Rx) 1_{0<x<1/R}.

The physically propagated profile is squeezed towards x=0; the comparator S_R sends the same initial profile towards x=1. For integer m≥2 the actual amplitudes in resonant modes satisfy d_{m j}(m)=d_j(1)/√m in the limit with **no** extra phase, unlike the static overlap. Summing over j, these modes carry exactly 1/m of the incoming squared norm (or normalized instantaneous spectral probability). For example at twice the scalar age the even labels retain exactly one half; coherent even/odd input components also distinguish the two experiments through the opposite relative phases of the static comparator. The limiting outgoing profile map is isometric on the dense smooth preparations and thus completes to their incoming profile Hilbert space. We do not infer validity of an arbitrary unlocalized Cauchy prescription at finite T merely by taking this completion.

These measurements are for specified Cauchy states of the original constraint, at specified scalar-clock values, not a claim of a preferred global Dirac inner product for arbitrary preparations. Initial data vary with T; the result does not supply a single critical-slope homogeneous solution with the matched/unmatched compact-source group-averaging comparison still missing at a=c. The present target is a controlled finite-ratio **actual wave propagation** with explicit physical spectral readouts.

Lean 4.37.1 leaf `LQCExponentialPastScalarTransport.lean` checks the exact clip nesting, original wave residual, causal margin, critical kinematic versus dynamic angle, nonresonant pairing algebra and finite resonant probability for arbitrary complex sampled amplitudes. Infinite-dimensional strong/operator convergence and hyperbolic estimates are the analytic steps above.
