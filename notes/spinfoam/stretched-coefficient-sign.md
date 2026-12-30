[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Nonzero actual unrestricted line-branch candidate
**Independent audit pending; not end-to-end Lean, not proof of exact full graph exponent.**

Line-branch Hessian density from stretched-critical-line.md. Split forms sum same as merge forms S>0. Normalize both I by real change of cycle coordinates; pair rows orthonormal bases. Mixed complementary minors equal k or 1−k, k∈[0,1], within-group pair=1. r_i=log a_i,h_i=e^(−2r_i), Θ=±2 arctanγ. Split r S₀±u, merge M₀±v, R=S₀−M₀. Relative three variables have fixed Jacobian. Cauchy–Binet:
```
det[Σ h_i(1∓iγε_i)L_i†L_i]/√(∏h_i)=2(1+γ²)[cosh(2R+iΘ)+B(u,v)],
B=k cosh(2(u+v))+(1−k)cosh(2(u−v))≥1.
```
G(R;u,v) even, nonincreasing in |R| at fixed u,v: Fermi cylindrical coords give positive mixture of 1D convolutions F_{ρ,u}*F_{ρ,v}(R), F_{ρ,u}(t)=f_ρ(t+u)f_ρ(t−u), f_ρ(t)=φ(arcosh(coshρ cosh t)). f even log-concave: r convex (ρ=0 |t|), log(r/sinh r) decreases with second derivative −1/r²+csch²r<0. Thus each F even decreasing, convolution retains by layer-cake interval intersections.

For |Θ|<π, B≥1, g(R)=Re[1/(B+cosh(2R+iΘ))] even, starts positive and has at most one sign switch +→− from numerator B+cosΘ cosh(2R). Total integral strictly positive via shift contour by iΘ after rescale 2R; no poles until Im ±π, tails vanish. EVERY symmetric partial integral positive because removed tails nonpositive once switch reached. Layer-cake of positive even decreasing G yields ∫Gg>0; odd imaginary integrates zero. Finiteness via |det(A+iB)|≥det A and within-group AM≥GM, ∫G dr<∞. Fourier integrate b gives positive delta/Jacobian (Gaussian regularize, remove), no γ-dependent Maslov factor; residual two complex Gaussian determinant inverse positive-continuation branch. D⁴V nonzero limit up to sign for compact positive shapes, continuous locally bounded below; compact stationary and uniform tail allow full unrestricted exhaustion. Thus diagonal A∼C(shape,γ)D⁻² on 3-parameter stretched line, C>0. Θ(D³) admissible labels in compact dyadic shape box produce Θ(D) per block; unrestricted positive vacuum ≥cK, Θ(K) on box. Full graph only Oε(K^(14/3+ε)) upper as of this note. This is analytic candidate, compare numerical near-linear arXiv:2112.14781 (different stated boundary data); no literature central claim refuted.
Core MelonStretchedCoefficient 9355d35de82dc52c3255ae28c0145356b28cd23f972056f43338a55af4a27a69.

## Recoupling-basis channel extension (analytic candidate)
All ordinary recoupling-basis diagonal melon channels homogeneous/paired admit cK lower on stretched family. Splits 1,3 merges 2,4, root vectorized P_J/√d_J; offsets s1=s2=+B/2,s3=s4=−C/2. Pair high shorts max H then couple b to H+s. Exact highest CG c_{k+1}/c_k=−√[(j−s−k)(j+s+k+1)/((k+1)(2H−k))], c0→1 others O(D^-k/2); fixed magnetic offsets same sharp coherent-frame tails by Schur resolution. Leading Gram at O=I: ∫||P_J(F_{B,+}⊗F_{C,−})||²; at ρ=0 opposite-polar CG²=(2J+1)(2j1)!(2j2)!/[(j1+j2+J+1)!(j1+j2−J)!]>0 every allowed J. Continuity yields positive open D³ stretched boxes. Does not imply signed superpositions for j>½.
