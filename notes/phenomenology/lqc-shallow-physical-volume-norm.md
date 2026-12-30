[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Returning the shallow clock waves to the actual volume Hilbert norm

In the [true shallow optical equation](lqc-shallow-actual-optical-energy.md), the field u(t,x) is not the original volume wave with an L²(dx) norm. This note supplies the two bridges needed for physical scalar-Cauchy constructions: an exact auxiliary norm with a controlled derivative error, and a differentiated, polynomial-loss estimate. No new choice of model or self-adjoint extension is involved.

## Exact odd-circle Hilbert pairing

Use χ(b)=Σ_{n≥1} f_n sin(nb)/n for 0<b<π and its odd 2π-periodic extension; the original pairing is (f,g)_K=Σ conjugate(f_n)g_n/n. Fourier expansion or the elementary Fejér kernel integral gives

    (f,g)_K=(2π²)^−1 ∬ [(χ(b)−χ(b'))* (ψ(b)−ψ(b'))] /
                                  [4 sin²((b−b')/2)] db db',

with both circle variables integrated over one period. Map the positive semicircle by s=tan(b/2), y=−log s=log sinh(cx), where x=c^−1 log cot(b/4). The Möbius Jacobian converts the circle kernel exactly to ds ds'/(s−s')². Splitting like and opposite sign (odd) quadrants, the transformed kernels are K_−(r)=1/[4 sinh²(r/2)] and K_+(r)=1/[4 cosh²(r/2)]. With U(y)=χ(b(y)), V similarly, there is the exact identity

    (f,g)_K=(4/π²)∫ conjugate(U)V dy
      +(1/π²) ∬ (K_−−K_+)(y−z)
          [U(y)−U(z)]* [V(y)−V(z)] dy dz.                    (1)

Indeed ∫K_+=1, and the same-sign product plus the opposite-sign sum decomposes into the two terms displayed. The positive kernel difference has finite second moment, so the absolute error from the second term is bounded by C||U_y||₂||V_y||₂ by translations and Cauchy–Schwarz. Also dy/dx=c coth(cx), ||U_y||_{dy}≤C||u_x||_{dx}, and u(0)=v(0)=0. The defect between ∫conjugate(u)v dy and c∫conjugate(u)v dx is bounded by C||u_x||₂||v_x||₂ since |u(x)|≤√x||u_x||₂ and ∫x(c coth(cx)−c)dx<∞. In particular

    |(f,g)_K−(4c/π²)∫ conjugate(u)v dx| ≤ C||u_x||₂||v_x||₂.  (2)

This gives a true leading physical normalization for broad shallow-cavity packets, not merely norm equivalence between different auxiliary measures. In particular it also applies to the true scalar derivatives used in Klein–Gordon Wronskians.

## One differentiated true-energy estimate and polynomial conversion

In the notation of the optical-energy note, P=∂t²−A∂x²−A_x∂x/2, D=∂t−v∂x, p=Du, B=A−v², h=√B, w=1/h. On T=−t≥T₀ the exact commutator is

    [P,D]u=(DA+2A v_x)u_xx−2v_t u_tx
          +(A v_xx+A_x v_x/2−v_tt+(D A_x)/2)u_x.              (3)

Its displayed coefficients are all O(T^−1) in absolute size, not merely relative to the growing A. In the region with v=ρ this uses the bounded, exponentially small cancellation in DA and D A_x; where v varies, A is bounded, A_x exponentially small and v derivatives cost 1/T. At the opposite wall v is zero near x=0. The original drift reduction gives

    B u_xx=p_t+v p_x−(A_x/2−v_t−v v_x)u_x−F,
    u_tx=p_x+v_x u_x+v u_xx.                                  (4)

Here A_x/B is bounded, B≥1−ρ²>0, and h,w are as above. The L²(w dx) norm of (3) is consequently ≤(C/T)[E(p)^(1/2)+E(u)^(1/2)+||F||_{L²(w)}]. For example p_t is bounded in L²(w) by E(p) using |v|≤ρ, and dividing (4) by B causes no loss at the wall. At x=0 p satisfies the original Dirichlet condition; at x=∞ the factor dx/db converts v u_x into a smooth odd, endpoint-vanishing coefficient-derivative product in b. Apply the base estimate to u and p together. The same polynomial forward estimate on s≤t≤−T₀ holds for E₁^(1/2)=E(u)^(1/2)+E(p)^(1/2), with source cost ||F||_{L²(w)}+||D F||_{L²(w)} and a possibly larger fixed exponent. In particular data constructed at s→−∞ have an exact strong limit at each finite time if the residual decays faster than the corresponding fixed polynomial.

At any **fixed** finite t, E controls the ordinary angle H_b^1⊕L_b² norm on the odd sector. This follows since w dx, h u_x² dx are uniformly comparable, with t-dependent constants, to db, |χ_b|² db near each endpoint. The added energy E(p) controls p in H_b^1 and p_t in L_b². In angle coordinates p=χ_t−j(t,b)χ_b with smooth j vanishing at both endpoints and j²≤ρ²[4c² sin²(b/2)+q e^(2at)]. The counterpart of (4) in b therefore controls χ_bb in L_b² and χ_t in H_b^1 by E₁ and F. Thus the limit has χ∈H_b² and χ_t∈H_b^1, in particular original finite Cauchy energy (χ∈H_b^(3/2), χ_t∈H_b^(1/2)).

The following polynomial conversion keeps estimates uniform into the scalar past. For smooth odd u, ||u||_{L²(dx)}≤C(1+T)||u_x||_{L²(h dx)}: on x≤ρT+1 use the left Dirichlet value and Cauchy–Schwarz, while on x≥ρT+1 use the right Dirichlet value, h≥c₀ exp[c(x−ρT)], and integrate the resulting decaying squared bound. The identical estimate holds for p. Further, (4) bounds ||u_xx||_{L²(dx)} by C[E₁^(1/2)+||F||_{L²(w)}], since B^−2≤Cw and A_x/B stays bounded. Hence ||u||,||u_t|| in the original physical K norm are bounded by C(1+T)[E₁^(1/2)+||F||_{L²(w)}] using (2), p+v u_x and its x derivative. Arbitrarily rapid polynomial residual decay therefore survives the return from the optical moving coordinates to true volume readouts.

`LQG.Phenomenology.LQCExponentialShallowVolumeReadout` verifies the odd-kernel splitting and the full differentiated-operator commutator/recovery identities. The circle integration, energy estimates and interpolation statements are analytic.
