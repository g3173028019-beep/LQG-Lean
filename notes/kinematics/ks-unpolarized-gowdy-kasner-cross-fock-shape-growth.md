[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The other true gravitational polarization on Kasner/Gowdy: near-singularity Fock production and metric-shape growth are not synonymous

The earlier polarized vacuum Gowdy Fock analysis treated only one actual radiative shape, and the prior unpolarized examples concerned classical metric tomography. The cross polarization has a distinct exact linear potential around a real homogeneous vacuum Kasner member, and generally a much stronger approach-to-singularity particle law. A special pair of Kasner velocities makes its canonical oscillator completely conformal while its invariant target-space shape perturbation still grows. This is a genuine two-polarization linear gravitational benchmark and physical translation rigging, not two scalar colors or a quantization of the full interacting unpolarized wave map.

## Actual unpolarized vacuum gravitational background and two linear polarizations

Use standard vacuum areal Gowdy T³
 g=t^(-1/2)e^(λ/2)(−dt²+dx²)+t[e^P(dy+Qdz)²+e^(−P)dz²],
with periodic x,y,z, equations
 P_tt+t⁻¹P_t−P_xx=e^(2P)(Q_t²−Q_x²),
 Q_tt+t⁻¹Q_t−Q_xx=−2(P_t Q_t−P_x Q_x),
and λ quadratures as in the previously checked true unpolarized geometry. The homogeneous background
 P=v log t+P₀, Q=0, λ=v² log t+λ₀
for fixed v∈R is a genuine vacuum Kasner member (areal time). Write p=δP, q=δQ. Linearization gives
  p_tt+t⁻¹p_t−p_xx=0,
  q_tt+(1+2v)t⁻¹q_t−q_xx=0.
At quadratic order their independent kinetic weights are t and e^(2P₀)t^(1+2v) from the actual hyperbolic target wave-map action of vacuum GR (fixed common gravitational normalization absorbed). The λ perturbation has no independent propagating oscillator: at first order δλ_t=2v p_t, δλ_x=2v p_x, so δλ=2v p+constant; cross q enters λ at higher order. The surviving physical periodic translation constraint through quadratic order is the sum of both radiative momenta, ∫ t[p_t p_x+e^(2P)q_t q_x] dx=0. After the canonical field scalings the difference is a total spatial derivative, exactly checked algebraically; its integral vanishes without throwing away either polarization.

The actual canonical oscillator coordinates are
       ξ_P=√t p,    ξ_Q=e^P₀ t^(1/2+v) q
with their time-dependent derivative conjugate momenta after the standard total derivative. Their equations for Fourier k≠0 are
       ξ̈_P+[k²+1/(4t²)]ξ_P=0,
       ξ̈_Q+[k²+(1/4−v²)/t²]ξ_Q=0 .
They are not identical unless v=0. The cross potential comes from (1/2+v)(1/2−v), verified in Lean. The tangent polarization under exchange of the Killing directions is transformed by P→−P and first-order q→−e^(2P)q; the scaled ξ_Q changes only sign. Hence the cross canonical equation and its massless reference particle law depend on |v|, as geometrically required. On each compact t>0 interval both oscillator evolutions are unitarily implementable in the standard massless |k| Fock reference at some t₀ (even the elementary O(1/|k|) variation estimate suffices in one dimension), create only opposite momentum pairs and preserve the exact physical neutral translation sector. The known polarized result covers ξ_P; the new cross result is as follows.

## Cross-polarization near t=0 total particle number

Set ν=|v|>0. The exceptional ν=1/2 will be addressed separately. For each nonzero k consider the actual normalized solution of the cross oscillator with massless positive-frequency initial data at fixed t₀>0,
      u_k(t₀)=1/sqrt(2|k|),   u'_k(t₀)=−i sqrt(|k|/2).
Relative to instantaneous massless references the exact particle expectation per oscillator is
       n_k(t)=(|u'_k(t)|²+k²|u_k(t)|²)/(2|k|)−1/2 .
Near zero the regular/nonregular Bessel asymptotics give
 u_k(t)=A_k t^(1/2−ν)(1+O_k(t²)) + lower singularity terms,
including subordinate logarithms at integer resonances. In particular A_k is nonzero: if the coefficient of the one-dimensional real singular solution vanished, u_k would be a multiple of the one-dimensional real regular solution and its normalized Wronskian against its conjugate would vanish. For ν≠1/2 the derivative of the leading term is nonzero, so
      t^(1+2ν)n_k(t) → (1/2−ν)² |A_k|²/(2|k|).
The singular-derivative coefficient is checked in the Lean leaf. This pointwise calculation alone is not enough for the all-mode count; the sum can be controlled uniformly.

Write the normalized Hankel solution f_ν(x)=sqrt(πx)H_ν^(2)(x)/2 times a fixed phase (chosen so W=i), with x=|k|t. Then u_k=k^(−1/2)(c_k f_ν(x)+d_k conj f_ν(x)), where c_k,d_k determined at |k|t₀; they are bounded for all integer k≥1 and d_k=O(k⁻²) by the large-argument Hankel asymptotic compared to the instantaneous massless positive-frequency condition. For x≤1 the actual Bessel estimates |f_ν|²+|f'_ν|²≤C x^(−1−2ν) (ν fixed positive) give t^(1+2ν)n_k≤C |k|^(−1−2ν). For x≥1 the pure Hankel massless negative-frequency amplitude is O(x⁻²) (the O(x⁻¹) phase terms cancel between f and f'), and the initial d_k contributes only O(k⁻²); thus n_k≤C(x⁻⁴+k⁻⁴). The tail k>1/t contributes O(t⁻¹) before scaling, hence O(t^(2ν)) after multiplying by t^(1+2ν). The low-range bound permits dominated convergence on the summable k^(−1−2ν) sequence. Counting the two real modes for each k>0,
       lim_(t↓0) t^(1+2ν)〈N_cross(t)〉
          = (1/2−ν)² Σ_(k≥1) |A_k|²/k
          ∈ (0,∞).
This is a true all-mode particle law with an exact strictly positive coefficient depending on initial t₀ and v; it is not obtained by a uniform high-frequency approximation to the fixed low modes. In every case ν>0,ν≠1/2 the cross power dominates the earlier polarized logarithmic-over-t growth asymptotically. The neutral translation rigging retains these excitations: the evolved vacuum creates only opposite Fourier momenta and stays in its exact invariant neutral sector.

At ν=1/2 the potential is identically zero. From the same true initial massless state all n_k(t)=0 exactly at every t, no matter how close to the areal singularity. At ν=0 the two canonical potentials coincide and both have the previously derived polarized logarithmic law; the ν→0 and t→0 limits of the above power result are not asserted uniform. Neither exception is a contradiction of unitary implementability for each compact positive-time interval.

## Actual shape perturbation can grow even with zero particle creation

The squared tangent norm of a cross-polarization perturbation in the genuine hyperbolic Gowdy orbit-shape target is e^(2P)|q|². Its canonical mode variance is |u_k|²/t, because ξ_Q=√t e^P q. For every fixed normalized nonzero k and every ν>0,
     〈e^(2P)|q_k(t)|²〉 ∼ |A_k|² t^(−2ν).
This quantity is invariant under the background basis inversion discussed above. Thus even in the exactly conformal ν=1/2 case of *zero canonical particle production*, the true normalized orbit-shape perturbation grows as t^(-1) in mean square. The linear perturbation analysis eventually ceases to be uniformly small near the singularity at any fixed normalized fluctuation strength; a vanishing canonical particle count is not a geometric stability theorem. Nor should the isolated quadratic Q coordinate contribution to λ backreaction be reported as a basis-invariant effective energy without including nonlinear P adjustments. This precise distinction is useful when matching candidate quantum geometric observables to actual physical gravitational polarization dynamics.

**Grade:** true cross-polarization potential, canonical derivative factor, physical integrated translation density and basis inversion scaling checked in Lean. Actual vacuum wave-map linearization, Bessel mode estimates, all-mode asymptotic and invariant shape interpretation analytical. This is a physical two-polarization free benchmark for the selected Kasner/Gowdy family, not the full nonlinear unpolarized quantum dynamics or a proof of singularity resolution.
