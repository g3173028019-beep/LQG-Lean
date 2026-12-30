[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# An exact, near-isometric full intertwiner frame on the previously ill-conditioned SUPERCRITICAL Lorentzian foam

Return to the genuine unresolved *unmeasured* h window, not a length-filtered problem. The earlier full opposite-heavy-pole coordinates have exponentially tiny Gauss Gram when h≫sqrt(T), preventing use of their good ordinary magnetic-matrix bounds. A different exact choice of two heavy probes removes that barrier on the ENTIRE invariant space, uniformly across every |h−s|≤ℓ≤h+s. Its conditioning costs an ordinary power h, never exp(h²/T). This permits direct controlled integral/transfer estimates on the original supercritical ordinary problem; it does not yet evaluate the remaining signed opposite-tip group integral.

Let T=2J=n³, s=s_i(n)=O(n), sqrt(T)n^ε≤h≤(1−κ)T (fixed strictly positive ε,κ where nonempty). Write t=h/T. Use the unit heavy coherent directions (t,0,+sqrt(1−t²)), (t,0,−sqrt(1−t²)). For light χ in total magnetic-zero E0 of V_s⊗V_h about z, define
    B_t χ=P_Gauss(|J,u_+>|J,u_-> χ).
Reversal or a common rotation of the chosen probes gives the corresponding dual frame when gluing. Since h≫s and h+s<T here for sufficiently large n, E0 and the full genuine four-valent invariant space both have dimension 2s+1. B_t has exact positive Gram eigenvalues in the light coupled |ℓ,0> basis,
    g_ℓ(t)=(T!)²/[(T−ℓ)!(T+ℓ+1)!] ×(1−t²)^(T−ℓ) A_ℓ(t)^2,
    A_ℓ(t)= 1/(2π) ∫_0^(2π)(1+t cos θ)^ℓ dθ.
No high shape directions have been removed. The polar map U_t=B_t(B_t†B_t)^(-1/2) therefore gives an exact identity U_t U_t† at EACH of the four unmeasured internal tetrahedra.

## Exact tilted Gauss computation, keeping the magnetic-zero coefficient

Choose fundamental spinors z_+=(c,d), z_-=(d,c), c²+d²=1, 2cd=t, c²−d²=sqrt(1−t²). Decomposing the two degree-T symmetric spinors into spin ℓ contracts T−ℓ antisymmetric pairs with [z_+,z_-]. The remaining symmetrized spin-ℓ polynomial is proportional to
    [(c u+d v)(d u+c v)]^ℓ=[uv+(t/2)(u²+v²)]^ℓ.
The needed heavy magnetic zero is the coefficient of u^ℓ v^ℓ, exactly A_ℓ(t) by extracting its central Laurent coefficient. The normalization depends on T and ℓ but NOT on the chosen spinors, hence can be fixed at t=0 with the already known exact extremal Clebsch–Gordan coefficient. Only this heavy ℓ,0 component contributes to the singlet when paired with light ℓ,0, and different ℓ yield orthogonal normalized intertwiners. Squaring and dividing by the usual 2ℓ+1 singlet factor produces the displayed Gram exactly, including the determinant power. For example for two heavy half spins the ℓ=0 Gram is (1−t²)/2 and ℓ=1 Gram is 1/6 as computed by direct two-spin coupling. This is not an ansatz obtained by replacing ℓ by its mean h.

## Uniform large-h cancellation of the entire entropy exponent

Write r=ℓ/T. Factor (1+t)^(2ℓ) from A_ℓ². Stirling with uniform remainder for r≤1−κ/2 gives
    g_ℓ(0)(1+t)^(T+ℓ)(1−t)^(T−ℓ)
      = [1+O_κ(1/T)] exp(−T D(r,t)) /[(T+ℓ+1)sqrt(1−r²)],
    D(r,t)=(1+r)log[(1+r)/(1+t)]+(1−r)log[(1−r)/(1−t)].
All exponentials here involve the *actual* tilted Gauss amplitude. D(t,t)=D_r(t,t)=0, and D_rr=2/(1−r²). Thus T D(r,t)=O_κ(s²/T)=O_κ(1/n) on every allowed light channel, no matter how far above sqrt(T) the genuine face h is. As ℓ t→∞ uniformly, elementary positive Laplace asymptotics at θ=0 give
    A_ℓ(t)/(1+t)^ℓ = sqrt[(1+t)/(2πℓ t)] [1+O_κ(1/(ℓ t))].
For example the exact integrand is [1−(2t/(1+t))sin²(θ/2)]^ℓ, dominated by exp(−cℓt θ²) on the centered period, with quartic error O(1/(ℓt)) after Gaussian rescaling. Combining the two factors yields the operator-norm uniform limit
    sup_(|ℓ−h|≤s) | 2π h² sqrt(1−t²) g_ℓ(t)−1| →0.
For instance its error is O_κ(s²/T+s/h+T/h²+1/T), more than enough in this band. The earlier opposite probes instead have g_ℓ(0) of order T^(−1) times an exponentially small relative entropy factor. Changing their scalar normalization alone, without changing their physical probes, could not yield the present direct polynomial-cost resolution.

Also across the actual crossover h/sqrt(T)→ζ∈(0,∞), h≫s, t→0, one obtains the finite interpolation
    Tg_ℓ(t)→exp(−2ζ²) I_0(ζ²)^2
uniformly in ℓ: the t=0 factorial Gram contributes exp(−ζ²), the determinant contributes another exp(−ζ²), and A tends to the integral of exp(ζ² cos θ). Its large-ζ behavior agrees with 1/(2πζ²), matching the supercritical scalar frame. This does not assume interchange with a supercritical Lorentz group integral.

## Meaning inside the full four-vertex amplitude

Using the exact U_t, an original cell between two entire shared shape spaces is the raw tilted-coherent-heavy, light-magnetic matrix (all ten original compressed SL(2,C) links and both true group fibers) with (B_t†B_t)^(-1/2) on each incident side. Each such positive factor is sqrt(2π)h(1−t²)^(1/4)[I+o(1)] in operator norm at supercritical h. The actual norm conditioning is asymptotically one for ALL 2s+1 channels. This avoids both a lossy coherent-state overcount and any fictitious interior shape projector. Approximating the factors by their scalars controls absolute operator or trace errors relative to corresponding matrix NORMS; it alone does not control relative error in a highly cancelling signed trace. The earlier opposite-tip and ultra-hard exclusions still apply independently. The outstanding shear/roll/boost phases in these new coordinates have not been dropped.

The numerical replay uses a cancellation-free entropy and scaled central-spinor coefficient to verify three light coupling channels at three supercritical scales plus the critical Bessel interpolation. Lean checks the exact spinor polynomial and singlet algebra, while the SU(2) and Laplace estimates are analytic.
