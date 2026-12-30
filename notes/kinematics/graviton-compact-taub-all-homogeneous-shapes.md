[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The compact Taub group average changes when the actual torus shapes are kept

The scalar-volume-only benchmark froze all homogeneous shear momenta: static TT vacuum then sits at the singular root P²=0. A flat three-torus actually has **five traceless homogeneous metric moduli**, not counting its volume. Keeping their quantum momenta changes the answer even in the no-radiation Fock sector. The ordinary same Gaussian group-average normalization now gives finite nonzero norms at zero TT occupation and with TT radiation; the *exactly static flat point* remains a separate measure-zero configuration, not a normalizable state of this cone measure. This distinction is important before assigning a problem with group averaging to the full compact system.

## They are real vacuum directions, not a regulator

In ADM units 16πG=1, parameterize the homogeneous symmetric momentum by isotropic mI, diagonal shear diag(s+t,−s+t,−2t) and offdiagonal x,y,z. The ADM kinetic form integrated over the volume is

    V [2s²+6t²+2x²+2y²+2z²−3m²/2].

Paired with the corresponding dual homogeneous metric coefficients, rescale the momenta to S=(√(2V)s,√(6V)t,√(2V)x,√(2V)y,√(2V)z) and P=√(3V/2)m. The four global Taub charges on the perturbative compact background are then C=P²−|S|²−H_TT and J_i=P_field,i, up to the fixed sign of C. The previous H_TT=dΓ(|k|) has no radiative homogeneous oscillator. These homogeneous gravitational variables are included independently of that omission. Large torus relabelings do not generate continuous gauge directions at the Euclidean metric (its lattice isometry stabilizer is finite); the local perturbative statement can also be restricted to the finite stabilizer's invariant test functions. No global quantization of torus moduli or full nonlinear constraint algebra is assumed.

As a check against counting formal auxiliary momenta, every nonzero homogeneous null direction has actual vacuum spacetime germs on T³. Let K be the real symmetric initial extrinsic direction with π=K−(tr K)I and τ=tr K. The homogeneous vacuum condition becomes tr(K²)=τ², implying τ≠0 unless K=0. In any constant orthonormal principal axes of K the genuine lapse-one metric is diag((1+uτt)^(2k_i/τ)), on 1+uτt>0, with spatial metric I and extrinsic direction uK at t=0 (overall convention for K can reverse t). Its Hubble rates are H_i=uk_i/(1+uτt); H_i'+H_iΣH_j=0 and Σ(H_i'+H_i²)=u²[tr(K²)−τ²]/(1+uτt)²=0. In original coordinates this is the same matrix exponential with constant tensor entries on the torus; the principal orthogonal axes need not define a lattice relabeling. Any subset of d independent shear directions, 0≤d≤5, is thus an identifiable homogeneous restriction of this quadratic model, not extra spectator matter.

## Dimension threshold for the constraint, including the borderline case

Work after compact spatial translation averaging. With r=|S| and F(P,S)=||Ψ_h(P,S)||² smooth compactly supported in finitely many H_TT eigenspaces, apply δ_T(c)=T exp(−T²c²/2)/√(2π). For each radiative excitation h≥2, ordinary coarea gives the two weights F(±√(h+r²),S)/(2√(h+r²)) integrated against d^d S for every d. For the Fock vacuum h=0:

- If d≥2, the same rule holds with roots ±r and denominators 2r; the result is finite, and there is **no extra atom at r=P=0**.
- For d=1, a test nonzero at the apex instead has I_T=(log T) F(0,0)+O(1), in the Cartesian normalization dP dS.
- For d=0, I_T/√T→2^(-3/4) Γ(1/4)F(0)/√(2π), as in the frozen benchmark.

Here is a proof with the resolution at the tip controlled explicitly. Set

    G(x)=(2π)^(-1/2) ∫_R exp[−(v²−x²)²/2] dv.

Then ∫δ_T(P²−r²)dP=√T G(√T r), and G(x)≤C/(1+x). For x≤1 this follows by a uniform integrable bound; for x≥1 split |v|≤x/2 (exponentially small) and its complement (change variable t=v²−x² with derivative factor ≤1/x on each branch). Also xG(x)→1: near either root change variable to t, use the limiting x/(2√(x²+t))→1/2 and bound away from each root as above. The radial dominating bound C r^(d−2) is integrable at zero exactly for d>1, proving the first statement and absence of an atom. For d=1 straighten the crossing by u=P−S,v=P+S so dP dS=du dv/2. Near the origin replace F by F(0,0) in a fixed small square; the error O(|u|+|v|) is integrable uniformly against δ_T(uv). In each hyperbola sector integrating first in v leaves a truncated normalized Gaussian divided by |u|. Integration from |u|=O(T⁻¹) to a fixed bound yields coefficient 1 for log T including the Cartesian Jacobian; the outside square gives O(1). For d=0 only the quartic tip integral remains. Thus it is inconsistent to first set all five shape momenta **sharply** to zero and then silently use the full model's rigging normalization; that sharp spectral fibre is not an L² state in the full shape space.

## Physical scale and one normalized distribution

For any d≥2 prepare a normalized shape packet χ_σ(S)=σ^(-d/2)χ(S/σ) with smooth compact χ, and independent smooth bounded clock packet φ(P). At h=0 and fixed σ>0,

    I_∞ = ∫ |χ(u)|² [|φ(σ|u|)|²+|φ(−σ|u|)|²]/(2σ|u|) d^du.
    lim_(σ↓0) σ I_∞ = |φ(0)|² ∫ |χ(u)|²/|u| d^du.

Simultaneously σ→0,T→∞ with σ√T→b finite gives

    I_T/√T → |φ(0)|² ∫ |χ(u)|² G(b|u|) d^du.

Substitute v=√T P and S=σu; dominated convergence holds over compact u and bounded b. This separates true fixed-width moduli from insufficiently resolved shear (b≈0). With σ√T→∞ the leading scale is 1/σ instead: use (σ√T)G((σ√T)|u|)≤C/|u| and its pointwise limit; the P-integral concentrates at ±σ|u|→0. The fixed physical full-system weights are not singular at finite nonzero width, even though the limit of artificially sharp shape grows.

For the actual five moduli, take normalized Gaussians |χ_σ(S)|²=π^(-5/2)σ⁻⁵ exp(−r²/σ²) and |φ_α(P)|²=π^(-1/2)α⁻¹ exp(−P²/α²). The two regular vacuum-cone branches have combined norm-squared

    I_∞ = [4/(3π ασ⁵)] A^(-2),      A=σ⁻²+α⁻².

The conditioned expanding-sheet clock momentum has density 2A² P³ exp(−A P²) dP on P>0. This is a **normalizable physical no-graviton state with fluctuating homogeneous shear**, not a new vacuum for each shape and not a flat static state. The result uses |S⁴|=8π²/3 and ∫r³ exp(−A r²)dr=1/(2A²). Gaussian tests follow by the same radial comparison/rapid decay.

**Formalization boundary.** ALTTCompactShearCone verifies the complete five-mode ADM signature and its invertible diagonal coordinates, the actual ADM/extrinsic cone and the scaled Bianchi I Ricci rows, and the double-resolution identity. The Hilbert-space decomposition, Gaussian coarea asymptotics and wave-packet limits above are analytic. All conclusions concern genuine homogeneous moduli and linear graviton modes around a compact flat background at quadratic Taub order, not arbitrary nonlinear LQG physical states.
