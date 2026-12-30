[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Global uniqueness at a regular asymptotically flat Schwarzschild end, but no uniform bounded-loop recovery of horizon type

The open collar counterexample is exact, not an asymptotic estimate. Does that ambiguity survive supplying the whole end, including its asymptotic boundary conditions? Not as exact nonuniqueness on the class below. It does survive as failure of a uniform operational inverse: even *all* purely spatial Wilson loops of any bounded proper length, placed anywhere on the complete exterior end, may have arbitrarily close readouts while the horizon expansions still differ by a fixed amount.

## Complete marked data determine K on the regular end

Take connected spherical vacuum initial data spanning an areal interval (r_min,∞), s=dr/dρ>0 everywhere, m>0, smooth at every interior radius, u=n_time(r). Assume asymptotically regular falloff r u²→0, s→1 (the usual u=O(1/r) suffices). Compare two data with the same intrinsic spatial metric q and marked oriented symmetry spheres, fixed time convention and γ≠0, and identical normalized Wilson traces for **all** spatial loops. The spacetime masses are identical: m=lim_(r→∞) r(1−s²)/2 by the falloff. Hence the vacuum identity gives u₁²=u₂²=s²−1+2m/r. On any connected component where the smooth u are nonzero their relative sign is fixed. On a contrary-sign component the generic Wilson derivative from the preceding collar note would distinguish them unless (C−1) C_r=0 pointwise, where C=s²+γ²u² and C_r=dC/dr. This follows because x=(C−1)/r², y=C_r/(2r), and the signed witness is proportional to xy u.

Accordingly ((C−1)²)_r=0 throughout that component, and C is constant (including the possibility C=1). There u²=(C−1+2m/r)/(1+γ²). It cannot have an interior finite endpoint where u becomes zero: the derivative of a smooth square at a zero is zero, but the one-sided derivative of this expression is −2m/[(1+γ²)r²]≠0. The contrary-sign component must therefore reach infinity. There C→1; if C is identically 1 the same formula gives r u²=2m/(1+γ²)>0, contradicting the falloff. Thus u₁=u₂ everywhere, including zeros; radial Codazzi now fixes both k=du/dr. No assumed real analyticity or division by C−1 at a node is needed. This theorem uses the full asymptotic end; it does not erase the exact finite-collar black/white ambiguity, and it excludes throats where s=0 or zero mass.

## Exact radial cost after the angular gauge is fixed

For a time-reversed pair K and −K on any such spherical region, one can analytically gauge-match **the entire angular part** at every radius. In the regular Cartesian frame e=N dρ+r dN, let g(r,N)=exp(θ(r) τ_N), θ=2 arctan(γu/s); s>0 ensures a smooth single choice, with θ=0 where u=0. In the convention A^g=gAg⁻¹−dg g⁻¹, this rotates the angular D^A N coefficient s−iγu into s+iγu. Both angular fields have zero internal N component, including the angular derivative of g. Thus the angular parts are equal as connections, not only as curvatures. Their remaining difference is

    A_+^g−A_− = α τ_N dρ,     α=2γk−dθ/dρ
              =2γu(s'+γ² k u)/C=γu C_r/C.

Here u'=sk and C'=2s(s'+γ²k u). The exact formula shows explicitly why a constant-C whole collar is gauge blind. No large/unbounded gauge transformation or data-dependent frame per measured loop is used.

## Complete ADM-regular pairs with fixed horizon disagreement but almost equal bounded Wilson data everywhere

Fix m,γ and any inner radius r_min between 2mγ²/(1+γ²) and 2m. This keeps s>0 and includes both the target horizon and nearby trapped/anti-trapped spheres. Choose a fixed smooth f(x) which is 1 for x≤1 and 0 for x≥2, 0≤f≤1. For any sufficiently large R define

    u_±(r)=±sqrt[2m/((1+γ²)r)] f(r/R),
    s²=1−2m/r+u_±²,          k_±=du_±/dr,         q=dr²/s²+r²dΩ².

These are exactly smooth spacelike Schwarzschild data in the corresponding future/past horizon charts (the same embedding construction as in the collar note). For r≥2R they are time-symmetric static Schwarzschild data with standard asymptotic falloff and the same time orientation at infinity; each belongs to the stated uniqueness class. For r≤R they are exactly the C=1 flat-Barbero-connection collar data. Their q agree everywhere and their difference in θ_out at r=2m is 4/[(2m)√(1+γ²)], independent of R; the sign patterns are future versus past marginal.

The only nonzero gauge-matched radial discrepancy occurs on R<r<2R. There

    C−1=−(2m/r)[1−f(r/R)²],    |C_r|≤c_f m/R²,
    |u|≤sqrt[2m/((1+γ²)R)],     C≥1−2m/R.

Consequently ||A_+^g−A_−||_(L∞(q))≤c_(γ,f) m^(3/2) R^(−5/2). For any rectifiable marked loop λ the Duhamel identity for compact unitary transport gives dist(Hol(A_+^g,λ),Hol(A_−,λ))≤length_q(λ) ||A_+^g−A_−||∞ in the fixed bi-invariant group metric. Normalized traces are uniformly Lipschitz on SU(2), and conjugation at a basepoint does not change them. Hence, for every fixed resource length L,

    sup_(all loops length≤L anywhere on the end) |W_+(λ)−W_−(λ)|
       ≤ c_(γ,f) L m^(3/2) R^(−5/2) →0.

This uniform estimate covers loops deliberately placed in the far transition shell, not just near-horizon loops or pointwise-convergent fixed supports. It proves nonuniform stability of reconstructing near-horizon time orientation in that data metric. It is an upper bound on distinguishability for bounded lengths, not a claim that some particular longer loop attains the inverse scaling or that infinite-precision measurements from an entire end fail uniqueness. A mixed triad/connection or matter readout is not a pure trace and is not limited by this estimate.

**Proof boundary.** ALSchwarzschildWilsonGlobal checks the exact angular rotation, residual radial numerator, behavior at finite zeros, the cutoff-family mass algebra and fixed null-expansion discrepancy. The smooth extension, global uniqueness and uniform holonomy bounds are analytical consequences of the displayed actual spherical vacuum equations. No new statement is made about isolated-horizon counting or full quantum LQG.
