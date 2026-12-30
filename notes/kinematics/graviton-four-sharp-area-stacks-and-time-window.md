[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Four stacks of proper-area measurements recover both propagating gravitons: what a time window adds to a sharp loop state

**Setting.** Free vacuum general relativity on the flat spatial 2π-torus, actual two TT polarizations, homogeneous moduli removed, with the normal Fock representation of the preceding notes. No non-Abelian nonlinear dynamics or background-independent clocks are assumed. Choose embedded measuring surfaces in the fixed physical TT/background-coordinate frame (material surfaces would require their own dynamics). Use the **first variation of proper area**, an internal-Gauss-invariant geometric quantity, not the nine independent components of an unconstrained connection. Normalize the spatial metric disturbance as h, q in the preceding oscillator convention. For a planar aperture D with unit normal n,
    
    δA(D)= ½ ∫_D[(tr h)−nᵀ h n] dS=−½∫_D nᵀ h n dS.

Real linear combinations of measured apertures provide signed tangential weights. Sharp smooth tangential weights are enough below; the area operators have no regulator in the sheet-normal direction. At one time their Weyls commute. Here "measure all words" includes controlled products of the corresponding Weyls, not a positive joint law for two noncommuting times.

## Sharp rational sheets extract true spatial modes

For primitive p∈Z³ the compact leaves S(p,z)={x : p·x=z mod 2π}, n=p/|p|, foliate the torus. For a wanted Fourier wave k, weight the measured area on each leaf by the real and imaginary parts of exp(−ik·x). The leaf sum includes exactly the true metric modes k+mp, m∈Z, with phases exp(imz). The vacuum norm of each first-variation smear is finite: the polarization factor T_nn,nn=[1−((k+mp)·n)²/|k+mp|²]²/2 gives, up to fixed geometric constants, a sum
    
    Σ_m |k−(k·n)n|⁴ / |k+mp|⁵ .
    
An omitted zero mode contributes nothing. If k∥p the readout vanishes identically. Otherwise these terms are summable, and phase translation in z is continuous in the one-particle norm by dominated convergence. Integration in z (or Riemann sums, i.e. strong limits of Weyls of actual finite area combinations) therefore isolates m=0. Coarea gives ∫_T³ f=|p|⁻¹∫dz∫_S(p,z)f dS. Thus we obtain the exact complex amplitude L_n(h(k))=nᵀh(k)n (two real quadratures of the spatial Fourier coefficient); no formal evaluation of a distribution on a zero-thickness line. Translation in time yields the same result for the true freely propagated areas.

## Four explicit orientations work for every direction; three cannot be uniformly stable

Use the unit normals along
    
    p₁=(1,0,0),  p₂=(0,1,0),  p₃=(1,1,1),  p₄=(1,2,−1).

Write a real traceless symmetric tensor H with diagonal A,B,−A−B and off-diagonals (d,e,f)=(H₁₂,H₁₃,H₂₃). The unnormalized forms are A,B,2(d+e+f),3B+2(2d−e−2f). Their common null space is spanned by
    
       K = [ 0  1 −4
             1  0  3
            −4  3  0 ],       det K=−24.

A TT wave at any fixed direction has H k=0. No nonzero multiple of K is a TT polarization. Hence these same four actual plane families see both helicities at **every** nonzero wave vector. The numerical lower bound need not be left as compactness. Put M=max_l |L_n_l(H)|, U=(3/2)L_n3, V=3L_n4−(3/2)B. Then H=dK+D, where D has the original diagonal, D₁₂=0, D₁₃=2U+V and D₂₃=−U−V. Thus ‖D‖_F≤√(381/2) M. Since ‖K‖_F=√52, σ_min(K)≥24/(52/2)=12/13. From H k̂=0 one has |d|≤(13/12)‖D‖_F. Consequently
    
    ‖H‖_F < 124 M  (H nonzero),          Σ_l |L_n_l(H)|² ≤ 4‖H‖_F² .
    
The same bound holds for a complex spatial Fourier amplitude because k̂ is real and the norm estimates use absolute values. Constants are deliberately conservative. By contrast, for any three or fewer normal directions the common kernel in the **real** 5-dimensional traceless symmetric space has dimension at least two. Restrict the odd determinant polynomial to its real unit circle: it must vanish somewhere. This gives a nonzero singular traceless tensor H₀, TT for a direction k̂₀. If this direction is irrational one must **not** infer an exactly invisible lattice mode; approximate it by lattice directions and rotate H₀ accordingly. The measured unit polarizations approach zero. Thus four is minimal for an orientation scheme of pure proper-area forms that is uniformly stable over the full ultraviolet torus spectrum. The familiar four ±(1,1,1) tetrahedral normals do *not* work: all pure diagonal traceless perturbations are invisible.

## Two times as an algebra; a nonzero interval as a stable detector

For each independent real oscillator let X=√ω q, P=p/√ω, ω=|k|≥1. The recovered, normalized areas at free time t measure the components of
    
    X(t)=X cos(ωt)+P sin(ωt).

This is the physical TT oscillator after the Barbero change of variables; no assumption that the connection itself is the momentum is needed. For all T outside the countable resonance set ⋃_{k≠0} (π/|k|)Z, the vN algebra generated by the four families at times 0,T is **all** B(H_TT): first isolate a polarization and wave vector as above, then recover P from [X(T)−cos(ωT)X]/sin(ωT) by the Weyl relations. Finite mode displacements generate the full irreducible Fock algebra. At a resonant T the generated algebra is exactly B(H_visible) tensor the abelian quadrature MASA of the resonant oscillators. Two delays with irrational ratio remove all common exact resonances; no uniform quantitative bound follows from this.

Indeed **every finite set of observation times** is ill-conditioned on sufficiently high axial modes k=(n,0,0). Subtract the first time. For any fixed finite list of delays the multiples of their phases on the compact torus have unbounded returns arbitrarily near the identity (the pigeonhole simultaneous approximation argument, or exact periodic returns). Thus all |sin(nT_l)| are arbitrarily small along a sequence. The momentum quadrature can be almost invisible even when the exact algebra is complete.

For continuously sampled delays within any window of length T>0 the observability Gram of (cos ωt,sin ωt) instead has eigenvalues
    
    λ±(ω,T)=T/2 ± |sin(ωT)|/(2ω).

This follows by integrating the squares and product, or by the trace and determinant checked below. On the nonzero-mode torus,
    
    c_T=(T/2)[1−sup_{x≥T}|sin x|/x]>0,        λ+≤T .

For T small, c_T∼T³/12. Therefore the four area stacks over a single time window give a uniformly stable linear recovery of the full two-helicity *phase-space amplitudes*. With the measured Fourier channels weighted by √ω (and the known coarea and −2 normalizations), the integrated sum of squares lies between c_T/124² and 4T times Σ_k(‖X_k‖²+‖P_k‖²). This is the physical one-particle norm, not a claim of unweighted stability against fixed raw detector noise, nor finite-copy stable tomography of every Fock density operator. The zero-frequency background/moduli were excluded explicitly.

## Why two ordinary histograms are not quantum tomography

Ordered Weyl-word expectations at both times distinguish all normal states in the nonresonant case. Two *separately sampled* complete equal-time area distributions need not. On one nonresonant oscillator set Y=aX+bP with b≠0. A known quadratic phase multiplier converts the pair X,Y/b into X,P while preserving X histograms. In the X representation take (h₀+i h₂)/√2 and (h₀−i h₂)/√2, the real even Hermite functions h₀,h₂. The X densities coincide; both Fourier transforms of the individual Hermite functions are real (with opposite eigenvalue), so the P densities coincide too. Undo the quadratic phase on both and tensor the same vacuum in every other graviton mode. These are two distinct normal graviton states with identical *full commuting area families* in both time slices, not with identical mixed-time Weyl words. This complements the explicit earlier state pair that agreed even on the full equal-time sharp polymer shadow but separated already in a later single sharp flux.

Native LQG.Kinematics.ALTTTimeWindowTomography, SHA 9d50f8c2bb49f0dfe2f3993bef4e7cd2b585bbf15e95bc5aa8c3837fd8ed4f3c, checks the four implemented quadratic area forms, their unique traceless kernel, its true adjugate and exclusion on every TT direction, the nonresonant two-time inverse, and the continuous Gram determinant. Surface-smeared Fock limits, uniform analytic estimates, compact recurrence and operator-algebra conclusions are the arguments above, not a full Mathlib certificate. For the underlying loop/physical linearized Fock comparison see [Varadarajan](https://arxiv.org/abs/gr-qc/0204067).
