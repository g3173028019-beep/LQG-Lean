[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact shallow scalar-past dilation modes and a nonzero positive zero-shell response, including the illustrated λ_s=1

For 0<ρ=a/c=λ_s/√6<1 this constructs genuine homogeneous solutions of the **untruncated** flat LQC difference constraint with a canonical negative exponential. It includes the original illustration in [Cailleteau et al.](https://arxiv.org/pdf/0808.0190) for the ordering of [Ashtekar–Singh, (2.45),(4.22)](https://arxiv.org/pdf/1108.0893). Their slow scalar-clock phases are oscillatory in log|φ|. The physically weighted symplectic norm is explicit and nonzero. Two admissible real extension domains then give a vanishing versus strictly positive lower **positive Abel** zero-shell response on the same finite scalar-slab preparations. Neither a unique choice of extension nor convergence of the complete Dirac rigging map is assumed or established.

## 1. Stable exact prelimit equation and co-moving change

Use the [exact optical variable and energy](lqc-shallow-actual-optical-energy.md) and its [differentiated energy and original Hilbert norm](lqc-shallow-physical-volume-norm.md). Set t=φ=−T, y=x−ρT, ν=iμ, σ=√(1−ρ²), and K₀=q/(16c²). The full equation in x≥0 is P u=0, P=∂t²−A∂x²−A_x∂x/2, A=1+[q/(4c²)] exp(−2aT)cosh²(cx). In co-moving coordinates the comparison wall is A_w(y)=1+K₀ e^(2cy). The difference A−A_w and any fixed number of its x and t derivatives is uniformly O(exp(−2aT)) on **all x≥0**: cosh²(cx)−e^(2cx)/4=1/2+e^(−2cx)/4. This does not make the physical domain finite; it gives a uniform coefficient remainder. The far boundary x=0 stays a real Dirichlet boundary of the actual sine circle.

Define the exact wall coordinate

    z=∫_y^∞[A_w(s)−ρ²]^−1/2 ds
      =(cσ)^−1 arsinh[σ e^(−cy)/√K₀],
    γ(z)=1/√(A_w−ρ²)=σ^−1 tanh(cσz).

At y→+∞ angle b→0 and z→0 (Dirichlet); at y→−∞, z=−y/σ+C₀+O(e^(2cy)) with C₀=(cσ)^−1 log(2σ/√K₀). In particular the static wall shift is not arbitrarily set to zero. The full wall spatial operator (A_w−ρ²)∂y²+A_w'∂y/2 equals ∂z². Taking care that ∂t|x=−∂T|y+ρ∂y, the wall equation when acting on U(T,z) is exactly

    U_zz=U_TT+2ρ γ(z) U_Tz.                                    (1)

## 2. Matching to arbitrary order is possible and nonresonant

Put η=atanh ρ, choose any integer j≥1, μ=π j/η and d₀=1. For each finite integer H construct an outer wave

    O_H=F_H(T+x)−F_H(T−x),      F_H(s)=Σ_{h=0}^H d_h s^(ν−h).

Use it only where x≤ρT, so T−x stays a positive fraction of T. It solves the free clock wave exactly and implements the actual boundary value at x=0. Taylor expansion near x=ρT+y has coefficients T^(ν−h)P_h(y), polynomials of degree ≤h. The chosen real μ gives (1+ρ)^ν=(1−ρ)^ν, hence P₀=0. The inner approximation is Σ T^(ν−h)B_h(z), with B₀=0 and the recursion from (1)

    B_h''=(ν−h+2)(ν−h+1)B_{h−2}
             +2ρ(ν−h+1)γ(z)B_{h−1}',       B_h(0)=0,

where negative-index terms vanish. There is one free slope b_h=B_h'(0) per order. These profiles are smooth and odd at z=0 (γ is smooth odd). By induction each is polynomial of degree ≤h at z→∞ up to an exponentially decaying term times a polynomial, with the same property for its fixed derivatives: γ→1/σ exponentially, and double integration of a polynomial plus such an error gives a polynomial plus an exponentially decaying remainder. The two integration constants at infinity are part of that polynomial, not discarded.

Inductively suppose all earlier polynomial expansions match. On re-expressing the inner polynomial in y, its second derivative agrees with that of P_h: the earlier coefficients supply exactly the lower-order RHS of (1), and in the polynomial asymptotic part A_w=1 and z=−y/σ+C₀. The difference at order h is consequently at most affine. Choose b_h to match the slope, since it adds b_h z, whose y slope is −b_h/σ. Next choose d_h to match the constant, since it adds

    d_h [(1+ρ)^(ν−h)−(1−ρ)^(ν−h)].

This is nonzero as a coefficient for every h≥1: the two terms have different magnitudes. It neither changes the slope nor changes earlier levels. This proves compact-overlap matching to every finite order without solving an uncontrolled infinite series. In particular d₁=νσ C₀/ρ: the first correction contains the actual static wall data, while the leading period is fixed by the light-travel time across the expanding cavity.

## 3. Actual homogeneous solution, not a formal series

Join the inner (right) and outer (left) profiles via a smooth cutoff on −2√T≤y≤−√T. On that overlap Taylor remainders of O_H are bounded by C_H T^(-(H+1)/2), since |y/T|≤2/√T and T±ρT are uniformly comparable to T. Matched inner polynomial tails differ there only by polynomials times e^(−c'√T). The same estimates, allowing any fixed finite losses of powers, hold after scalar and spatial differentiation of any fixed order: the profiles on the overlap are polynomials in y, the powers (1±ρ+y/T)^ν are analytic there, and the cutoff derivatives have polynomial bounds. On the outer region A−1 and its spatial derivative are O(exp(−c'√T)). On the inner region 0≤z≤C(1+√T), the uncancelled (1) terms only involve levels H+1,H+2: for instance T^(−H−1)B_{H−1} and T^(−H−1)γ B_H' are O(T^(−H−1)(1+√T)^(H−1)). True-minus-wall perturbations are exponentially small even at the physical endpoint: γ→0 as z→0, so ∂y derivatives of B_h are bounded there and vanish for odd B_h, and A−A_w is uniformly exponentially small with derivatives.

These bounds give, for any prescribed L, upon choosing H sufficiently large,

    ||P u_app||_{L²(w dx)} + ||D(P u_app)||_{L²(w dx)} ≤ C_L T^(−L).

Here w,D are the actual moving energy weights/derivative. On the inner support w dx=dz because v=ρ up to exponentially small relative errors between A and A_w; elsewhere the contributing optical length is O(T), so passing to these norms costs at most a fixed power. At fixed finite T the joined fields are smooth odd angular Dirichlet fields: at b near zero, z is a smooth odd function of b and all B_h are odd; at b near π, x changes sign under reflection and the outer difference is odd.

From s→−∞ start the actual P-homogeneous evolution at the comparison data. The differentiated polynomial propagator bound gives a strong Cauchy limit at each fixed negative t: the difference correction has E₁^(1/2) bounded by C∫_{−∞}^t (|τ|/|t|)^M |τ|^(−L)dτ=O(T^(1−L)) for fixed M and L>M+1. No extrapolation from one encounter with the wall is used. The original volume-norm conversion costs at most one additional power of T; choose H once large enough to make both the original K field and scalar-derivative remainders O(T^−3), for example. At fixed time the limiting Cauchy data have original finite energy as proved in the preceding note. They evolve through all finite scalar times and have square-integrable scalar right tails by [full coupled right scattering](lqc-full-exponential-right-endpoint-scattering.md). One need not claim uniqueness of a solution with the specified leading asymptotics to establish the modes used here.

## 4. True normalization and measurable zero-shell lower bound

For 0≤r=x/T<ρ the leading profile is T^(iμ)P(r), P(r)=(1+r)^(iμ)−(1−r)^(iμ). The scalar derivative at fixed x is T^(iμ−1)[−iμP+rP']. In K the true wave has ||f(t)||²=O(T), ||f'(t)||²=O(1/T). To verify the estimates and limiting current, use the explicit approximants above and (2) of the volume-norm note. On the outer region u_x=O(T^−1), (u_t)_x=O(T^−2). On the inner region the first nonzero term is T^(ν−1)b₁ z; for 0≤z≤C√T its scalar derivative at fixed x is O(T^−1), u_x is O(T^−1), and (u_t)_x is O(T^−1). These and the fields decay exponentially in y>0 at the right endpoint. Across the O(√T) overlap the same bounds follow by matching; consequently its effect on the leading O(1) current vanishes. Errors of the exact wave have the stated polynomial suppression in physical norm. Thus the physical Wronskian of the real and imaginary solutions is

    W(Re f, Im f)
       =(4c/π²) Im ∫_0^ρ conjugate(P)[−iμ P+rP'] dr
       =−(4c/π²) μ ∫_0^ρ |P|² dr/(1−r²)
       =−(8c/π²) μ η ≠0.                                      (2)

Indeed P=2i exp[(iμ/2)log(1−r²)] sin[μ atanh r]. Distinct positive j produce symplectically orthogonal pairs: the leading cross currents are finite sums of exp[i(±μ_j±μ_k)log T] with no constant term, plus o(1), yet are exactly constant by the true equation. Averaging in log T makes their constant zero. Normalize and sign each real pair to W(U_j,V_k)=δ_jk; U–U and V–V pairings vanish. These are genuine generalized zero modes with specified past behavior, not auxiliary-normalizable zero eigenvectors.

Add all ζU_j or all ζV_j to the minimal domain (ζ cuts on the fixed right scalar slab). The boundary Wronskians above, conjugation and matched defect spaces yield two real self-adjoint realizations A_U and A_V exactly as in the [endpoint construction](lqc-full-exponential-right-endpoint-scattering.md). For k=Σ b_j S*(ζV_j) with finite coefficients, on A_V the positive Abel group average is (ε/π)[||Σ b_j ζV_j||²+o(1)]→0. For A_U cut Σ b_j U_j from zero to one on [−2T,−T] in the scalar past, giving F_T in its true domain; the common scalar-slab overlap has magnitude Σ|b_j|² by (2). The actual squared norm and residual are now

    ||F_T||² ≤ C_J T² Σ|b_j|²,      ||A_U F_T||² ≤ C_J T^−2 Σ|b_j|²,

since the scalar derivative squared is O(1/T), not merely bounded. Self-adjoint resolvent duality with T=ε^−1/2 yields

    〈k,(ε/π)(A_U²+ε²)^−1 k〉 ≥ c_J Σ|b_j|² >0                 (3)

for all sufficiently small ε and each nonzero superposition in any fixed finite set J. Interchanging the real quadratures and sources reverses the roles. This establishes the one-sided **strict zero-shell liminf** for the original shallow source, including its λ_s=1 illustrated case; the earlier steep proof alone could not do so. The numerical value of the limiting unmatched density, its existence in an unaveraged normalization, and a complete physical Hilbert space over all boundary data remain open. This is positive construction inside the stated LQC sector, not an objection to the source's effective trajectories.

Finite Lean: `LQG.Phenomenology.LQCExponentialShallowDilationPackets` verifies the inner wall reduction, the nonresonant coefficient/clock shift structure, physical symplectic-current identities and cutoff balance. The matched all-order construction with controlled true residual and its spectral consequence are analytic.
