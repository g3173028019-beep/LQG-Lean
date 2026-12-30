[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Real time-dependent physical spectral observable: exact source scalar conservation with moving window, isotropic Newton term and anisotropic quadratic nonvariational residual

The previous static proper-frequency spectral trace (same transported material graph, original H unchanged) removed the coordinate-cutoff quartic vacuum mismatch for a relative *observable*, but not automatically for the true interacting unitary. Here we make the spectral window genuinely time dependent along the actual original homogeneous gravitational dynamics, derive its exact boundary flux/pressure relation from the true scalar mode equations, and calculate the full leading quadratic curvature response on the original homogeneous **triaxial Bianchi I** sector. In isotropic proper time the corrected spectral stress has exactly the Einstein tensor quadratic divergence. In anisotropic proper time it is conserved but has a positive extra shear-squared density and directional pressure residual, which cannot be removed by one metric-only Einstein term or even by a single normalized-clock expansion/shear local quadratic action matching that density. This is an explicit limitation of a moving proper-frequency OBSERVABLE as a candidate renormalized gravitational source. Neither H nor the true time evolution is changed; conservation of a constructed window observable is not asserted to convert it into an actual Hamiltonian counterterm.

## 1. Original exact homogeneous scalar tangent equations and directional stress

Use the unchanged signed Gaussian dust real massless scalar gravity Han–Liu [arXiv:2101.07659v1](https://arxiv.org/abs/2101.07659v1), Eqs (2.34),(2.55),(2.63),(2.65)–(2.68), Appendix A, actual regular diagonal homogeneous finite graph canonical locus proven in han-liu-actual-homogeneous-shear-contact-and-vacuum-tadpole.md. Let a_i(t)>0 be the actual homogeneous diagonal gravitational principal solution on a compact regular proper clock interval (zero classical scalar center, strictly positive reference dust, positive volume). The true finite graph homogeneous equations converge smoothly on such an interval to the corresponding regular diagonal Einstein–dust solution; they are analytic smooth removable-stencil ordinary differential equations as in the canonical/geometry source proofs. Throughout this note a_i at finite μ refers to its actual trajectory, not a forced continuum geometry. Set
    V=a_1 a_2 a_3,  H_i=dot a_i/a_i,  θ=Σ_i H_i,  s2=Σ_i H_i² .
The true scalar sign-average gradient on every such diagonal homogeneous graph gives exactly, for each real nonzero scalar Fourier mode (two independent real modes per ±q),
    ω_μ(t,q)^2=Σ_i λ_i(q)^2/a_i(t)^2,
    λ_i(q)=2 μ^-1 sin(μ q_i/2),  q=2π n;
    φ_ddot+θ φ_dot+ω_μ² φ=0 .
This is not a continuum ansatz for high lattice frequencies. With p_i=λ_i/a_i the physical-frequency components and n_i=p_i/ω (unit direction; here n_i are DIRECTION COSINES, distinct from integer Fourier labels), the genuine scalar proper-clock energy and directional stress times physical volume from the source kinetic and gradient coefficients are, on the exact normalized scalar Gaussian mode solution,
    E_q= V/2 (|dotφ|²+ω²|φ|²),
    P_i,q= V/2 (|dotφ|²−ω²|φ|²) + V p_i² |φ|² .
These are the true vacuum expectation mode values of the physical quadratic scalar term and minus its derivative with respect to log a_i at fixed scalar canonical variables. For a general state the same quadratic forms define the operators. We keep tangent coefficient units (in physical semiclassical expansion the vacuum stress multiplies h). The scalar zero mode is treated separately with fixed finite free energy and has no high-mode contribution. Using the actual mode equation and dotω/ω=−Σ H_i n_i² gives the EXACT conservation
    dot E_q + Σ_i H_i P_i,q=0 .
In particular this is the actual scalar tangent energy transfer on an evolving anisotropic geometry (scalar center zero, genuine leading perturbative field propagation), not a static stress assigned by a fluid equation of state.

## 2. Moving proper spectral window: genuine observable and exact conservation accounting

At each real clock use the same transported material graph's proper frequencies ω_μ(t,q), with ε>0 fixed in physical units. Define the true spectral-window energy and direct stress readouts
    E_ε(t)=Σ_q w_q E_q,   P_i,ε=Σ_q w_q P_i,q,   w_q=exp(−εω_q).
All are finite actual quadratic scalar observables on the genuine finite graph tangent Hilbert, with weights depending on actual time-dependent geometry. Their scalar mode state is transported by the unchanged source quadratic tangent ODE, not reset to the instantaneous vacuum. The actual full finite graph physical state coefficient at each time is obtained by the true fixed-graph h-first packet expansion already established; these are its scalar tangent readouts. Transporting the SAME graph and spectrum under a dust-label reparameterization preserves these weights as in the previous physical spectral trace. This is not a truncation of H. The derivative of the physical energy observable is
    dot E_ε + Σ_i H_i P_i,ε = Σ_q dot w_q E_q
                              = ε Σ_i H_i Σ_q ω_q n_i² w_q E_q .
Thus simply calling the direct weighted stress a covariant renormalized source violates its own moving-window accounting; the energy moves across the window even if all underlying oscillator evolution is unitary. Define the following corrected DIRECTIONAL observable (it is an energy-weighted scalar stress combination on the same true physical chart):
    Ptilde_i,ε=P_i,ε−ε Σ_q ω_q n_i² w_q E_q .
It has the explicit regulator-motion term required by ∂_{log a_i} w_q=+εω_q n_i²w_q. Then exactly for every finite graph and interval time,
    dot E_ε+ Σ_i H_i Ptilde_i,ε=0 ,
or equivalently dotρ_ε+Σ_i H_i(ρ_ε+ptilde_i,ε)=0 for ρ=E/V,p=P/V. There is no division by a vanishing H or θ and no clock singularity. This is an exact consequence of actual dynamics of the scalar modes and actual geometry-dependent spectral observable; it does not require adding interaction terms. Importantly conservation alone does not make this particular `Ptilde` a functional derivative of a covariant action, nor the genuine unfiltered stress coupling that appears in the original H. We will test its leading local behavior rather than assume that identification.

## 3. Uniform actual lattice scalar adiabatic expansion for triaxial geometry

Unlike the earlier isotropic scalar tail, ω(t,q) itself is time dependent even after conformal scaling, and the high-mode physical adiabatic expansion must account for its varying direction. There is a simple exact normalization. Set y=√V φ and U0=−dotθ/2−θ²/4, so 
    y_ddot+(ω²+U0)y=0,
with canonical normalized Wronskian. For each q≠0 let L=sqrt(Σ_i λ_i²), constant in t, and ν=ω/L positive and uniformly bounded away from zero/infinity on the compact regular geometry. All fixed finite derivatives of ν in t are uniformly bounded in modes/mesh because ν is the norm of the fixed unit lattice vector under the smooth regular diagonal inverse frame. Put dτ=ν dt, z=√ν y. Direct differentiation yields the exact constant-frequency equation
    z_ττ+(L²+V_eff) z=0,
    V_eff= (U0−dot r/2+r²/4)/ν²,   r=dotω/ω=dotν/ν.
This change is a positive mode normalization of the true tangent equation and preserves the canonical Wronskian; it is not a different scalar time for physical measurements (we still evaluate proper t). Its proof is the standard two-derivative cancellation after y=ν^-1/2 z: V_eff=U0/ν²−ddotν/(2ν³)+3dotν²/(4ν⁴). Uniform high-mode WKB INITIAL data followed by the actual exact oscillator equation in τ are now available just as for the previous source scalar transport. In particular choose real transport coefficients through sufficiently high finite order, solve the exact ODE, normalize the true Wronskian; the bounded-potential derivative/error proof applies uniformly in L, μ and unit vector. It gives
    z= e^(-iLτ) P/(sqrt(2L)),
    P=1−i c_1/(2L)+O(L^-2),  P_τ'=−i V_eff/(2L)+O(L^-2),
with actual dephased controlled higher derivatives. Parity of the real recurrence and exact Wronskian (|P|²−Im(conj(P)P')/L=1) refine this to
    |P|²=1−V_eff/(2L²)+O(L^-4)
with fixed derivatives, choosing the finite WKB initial order high enough as before. Exact ODE error after such initialization has higher inverse powers, so the expansions are of the genuine transported states, not a replacement adiabatic evolution. At finite many low modes use arbitrary fixed positive normalized states. Their smooth finite-clock transport adds only bounded contributions independent of ultraviolet cutoff. This is a bona fide finite graph positive mode preparation.

Return to proper time y=R e^-iϕ with R=|y|>0. The exact normalized Wronskian gives dotϕ=1/(2R²), denoted W. Define 
    A2=U0−dot r/2+r²/4 .
The true high-mode estimates imply
    |y|²=(1/(2ω))[1−A2/(2ω²)+O(L^-4)],
    W=ω+A2/(2ω)+O(L^-3),
    dot R/R=−r/2+O(L^-2).
These formulas follow from |P|² above and ω=Lν, with derivatives controlled. Consequently using the exact physical definitions in section 1, now E_q=(|dot y−θ y/2|²+ω²|y|²)/2, the genuine mode expectations have
    E_q = ω/2 + (θ+r)²/(16ω) + O(ω^-3),
    P_i,q = ω n_i²/2
       + A2(1−n_i²)/(4ω) + (θ+r)²/(16ω) + O(ω^-3).
For example exact |dot y−θ y/2|²=|y|²[W²+(dot R/R−θ/2)²]; the A2 terms in W+ω²/W cancel at the first inverse power in E, whereas they remain in pressure. The derivative-driven quadratic energy is positive. Errors are uniform in actual all lattice nonzero scalar q on the compact homogeneous regular tube. This is not an assumption of tensor UV stability or a nonadiabatic fixed-h continuum. At any fixed ε>0 one may take actual μ→0 first using λ~|q|, uniform mode bounds and exponential weights, and fixed-mode convergence of the true scalar states; then take ε small. No uniform interchange with unfiltered gravitational high modes is needed.

## 4. Exact leading dynamic quadratic curvature of the moving-window observable

In the resolved continuum of these homogeneous actual states p_i=2π m_i/a_i and ω=|p|. At a given time the momentum-space density is V/(2π)^3. The proper frequency filter is now radial in PHYSICAL p. The leading ω/2 spectral energy is exactly the previous physical spectral trace, whose volume term is 3V/(2π² ε⁴) and finite image correction; its improved pressures are minus the geometric derivative of that trace (indeed ω n_i²/2 * e^-εω(1−εω)), hence their leading divergence is isotropic −3V/(2π² ε⁴). For the next inverse-frequency terms the physical angular integrals determine the quadratic divergence. The difference of their lattice momentum sums and continuum integrals does not alter this coefficient: after scaling p→εp the integrands of degree minus one have integrable origin and exponential tail. More explicitly centered momentum cells have first-order Taylor error cancellation; away from a fixed origin ball the Hessians of degree−1 smooth angular factors times exp(−ε|p|) are O((|p|^-3+ε|p|^-2+ε²|p|^-1)e^(-cε|p|)), with O(log ε^-1) summed norm. The comparable filtered directional-pressure correction has prefactor ε times a degree-zero angular factor, giving bounded summed second-cell errors. High-mode O(ω^-3) remainders also sum at most logarithmically. This identifies the quadratic coefficient separate from unresolved lower adiabatic orders.

Put (h_n=Σ_i H_i n_i²) to distinguish this direction-dependent expansion from the semiclassical parameter h, and (d_n=Σ_i dot H_i n_i², h_{2n}=Σ_i H_i² n_i²). Then r=−h_n and (dot n_i²=2(h_n−H_i)n_i²) (from the true physical momentum redshift). Therefore
    dot h_n = d_n+2 h_n²−2 h_{2n},
    A2=−dotθ/2−θ²/4 + d_n/2−h_{2n}+5 h_n²/4.
With B_n=θ−h_n, the quadratic spectral density coefficient is
    ρ_(2)= (1/(2π² ε²)) <B_n²>/16,
where angle brackets mean the normalized physical spherical average. For the *moving-window-corrected* directional pressure the inverse-frequency term from P_i and the extra εω n_i² factor in the energy correction give
    ptilde_i,(2)= (1/(2π² ε²))[
           <A2(1−n_i²)>/4 + <B_n²>/16 − <n_i² B_n²>/8 ] .
The last factor 1/8 rather than 1/16 is exact radial integration: ε∫ω²e^-εω dω=2/ε² while ∫ωe^-εω dω=1/ε². The physical sphere moments are
    <h_n>=θ/3, <h_n²>=(θ²+2s2)/15,
    <n_i² h_n>=(θ+2H_i)/15, 
    <n_i² h_{2n}>=(s2+2H_i²)/15,
    <n_i² d_n>=(dotθ+2dot H_i)/15,
    <n_i² h_n²>=(θ²+2s2+4θ H_i+8H_i²)/105 .
They follow from the standard isotropic second, fourth and sixth coordinate products (e.g. by rotational symmetry or normalized Gaussian coordinates). Inserting gives the explicit TRUE spectral observable response on any regular actual diagonal expanding/contracting Bianchi trajectory:
    ρ_ε = 3/(2π² ε⁴) + (3θ²+s2)/(240π² ε²) + O(log ε^-1),
    ptilde_i,ε = −3/(2π² ε⁴)
       + [2θ H_i−2dot H_i−6dotθ−3s2−3θ²]/(240π² ε²)
       + O(log ε^-1).                                      (∗)
Here the finite global torus effects are included in the bounded part of the remainder, and lower-order source curvature contributions are not claimed finite. The quadratic coefficients are genuine functions of the actual homogeneous background. Their conservation is also checked directly: derivative of 3θ²+s2 is 6θ dotθ + 2Σ H_i dot H_i, canceled exactly by Σ_i H_i(ρ_(2)+ptilde_i,(2)) using these formulae. No additional clock-smearing was used. The finite treated homogeneous spectral observable, not the full unfiltered source, has this locally conserved response.

## 5. Isotropic Newton renormalization works for this OBSERVABLE; anisotropic mismatch is precise

At actual isotropy H_i=H, θ=3H,s2=3H², formula (∗) becomes
    ρ_(2)=H²/(8π² ε²),
    ptilde_(2)=−(2 dot H+3H²)/(24π² ε²).
Thus exactly (T^{(2)}_{μν}=G_{μν}/(24π² ε²)) on this regular isotropic homogeneous background, including nonstationary t, not just an instantaneous metric comparison. For the actual dust FLRW branch dot H=−3H²/2 the quadratic corrected pressure is zero. A metric-only Einstein tensor subtraction, i.e. Newton coupling renormalization, could remove this second term for the SPECTRAL stress observable at isotropy; the quartic term is the ordinary volume counterterm already found. This does not add such terms to the original physical Hamiltonian.

At genuine anisotropy the same universal covariant Einstein coefficient (fixed by isotropy) fails already in energy density. On Bianchi I (G_{00}=(θ²−s2)/2). Therefore
    ρ_(2) − G_00/(24π² ε²)
       = [3s2−θ²]/(120π² ε²)
       = Σ_i (H_i−θ/3)²/(40π² ε²).
This is strictly positive for nonzero shear. It depends on the actual time variation of the geometry, unlike the static constant-shape cutoff mismatch. The leading metric-only covariant local quadratic-curvature counterterm with two derivatives is Einstein–Hilbert (and its boundary divergence); volume term has already been fixed to the quartic response. Thus no SAME metric-only two-derivative coefficient that matches isotropy cancels the general anisotropic spectral observable's quadratic density. This is not a claim about all curvature orders or all generally covariant regulators.

There is a tempting original-clock-dependent repair that deserves a stronger test than energy alone. A spacetime covariant action made from the normalized original T clock's foliation expansion θ and extrinsic K_ij allows both θ² and s2, without using a material-axis metric or breaking arbitrary S-label relabeling. Any homogeneous local two-derivative scalar of the normalized clock/metric with no independent extra fields (no unnormalized X−1 terms), on this zero intrinsic-curvature, zero spatial-acceleration, unit-normal homogeneous sector, reduces modulo boundary terms to these two quadratic forms. Suppose a local term of this type is matched to the observed quadratic density, i.e. take proper homogeneous configuration Lagrangian density
    L2=(3θ²+s2)/(240π² ε²).
Indeed for action ∫N V L2(H_i=dot log a_i /N)dt, variation in lapse gives energy density L2 by quadratic Euler identity. Directional pressure from variation in log a_i must then be
    p_i^L = L2 −[d/dt(∂ L2/∂H_i)+θ ∂ L2/∂H_i]
          = [s2−3θ²−6dotθ−2dot H_i−2θ H_i]/(240π² ε²).
This is the unique pressure from those two coefficients once their density is fixed across general H_i. Compare the true moving-window stress in (∗):
    ptilde_i,(2)−p_i^L = (θ H_i−s2)/(60π² ε²).
This residual is generically nonzero (vanishes at isotropy) even though its contraction with expansion is zero:
    Σ_i H_i (θ H_i−s2)=0 .
It is a transverse directional stress difference invisible to the homogeneous conservation equation, with exact finite algebra verified in Lean. Thus the particular conserved moving-window prescription is not already the local variational stress of those two normalized-clock geometric terms across all anisotropic backgrounds. Matching energy and conservation does not suffice to identify a covariant subtraction for the true directional gravitational response. One could propose an additional directional regulator correction removing this residual, but conservation alone would leave it undetermined; it would have to follow from a genuine variation of the physical regulator/projector or from a legitimate source prescription. Likewise terms involving unnormalized clock gradients, multipliers, additional reference matter, higher derivatives or nonlocal effects were not covered by this narrow two-derivative comparison. No universal no-go follows.

## 6. Scope and next physical question

The result is a truly time-dependent original-source scalar spectral observable with exact moving-window conservation at finite graph and a resolved explicit quadratic curvature divergence along actual homogeneous triaxial dynamics. It explains when the physical proper-frequency regulator produces the familiar isotropic covariant Newton term and where its naive anisotropic continuation fails. This is more than static Casimir subtraction, but remains an OBSERVABLE construction. The unmodified true Hamiltonian term driving quantum gravitational shear is the unfiltered source scalar stress with its own genuine second-order contact and virtual contributions; it does not automatically equal ptilde. A full real-time renormalized variational spectral regulator and/or a justified source subtraction would have to reproduce actual directional dynamics consistently, including the anisotropic residual just identified (and the zero-mode/background/other-gravity channels). Fixed h and all gravity lattice UV remain open. No material lattice coframe action has been added or assumed allowed.

HanLiuMovingSpectralBianchiStress.lean checks the finite angular contractions, the exact extra shear density polynomial, the normalized-clock pressure difference and its zero-work identity. Actual finite-grid scalar time evolution/adiabatic mode proof, physical moving spectral observables, lattice-to-continuum integrals and local action interpretation are explicit analytical results.
