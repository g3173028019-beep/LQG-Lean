[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact dressed quadratic matter modes and ultraviolet pair-production cancellation in GOP's asymptotic scalar-clock theory

Source: Gambini–Pullin, *Quantum scalar fields interacting with quantum black hole asymptotic regions*, [arXiv:2402.02587v1](https://arxiv.org/html/2402.02587v1), Eqs.11–12,29–30,39–45. This is the genuinely coupled scalar-clock asymptotic model, not the prior vacuum black-hole effective metric. We restrict precisely to the paper's chosen constant f^(1) gravitational branch and its stated first-order gravitationally averaged matter Hamiltonian Eq.40, together with the zeroth-order matter term. Within that approximation we analyze the actual radial lattice quadratic form, derive its positive continuum dressed normal-mode problem exactly, and prove that the true first-order vacuum pair amplitudes have a cancellation absent if one uses the same sign for the aa and a†a kinetic terms. The finite-time leading pair probability and energy are uniformly finite as the continuum ultraviolet cutoff is removed, while the raw instantaneous perturbation vector on the free vacuum has logarithmically divergent norm. No higher-order interacting gravity dynamics or unregulated Fourier impulse of the original full theory is claimed.

## 1. Source normalization and actual finite radial lattice quadratic form

Write c=1−2Λ>0, radial box [x₀,l₀], x₀>0, l₀> x₀, and use the source's ħ=c_light=1 units so ℓ_Pl=√G. The ordinary radial lattice matter Hamiltonian in Eq.11 is
    H_m=Σ_j [P_j²/(2x_j² Δ)+x_j²(φ_(j+1)−φ_j)²/(2Δ)],
with canonical P_j and lattice x_j=x₀+jΔ. Eq.29 has overall *negative* matter coefficient −g₀=−2π^(3/2)√c√G/l₀. For the paper's concrete constant f^(1) gravitational branch Eq.40 the retained quadratic perturbation is +γ Σ x_j² H_(m,j), γ=ℓ_Pl/[2√π√c l₀³]. Factor out −g₀ and reverse/rescale evolution time accordingly, which does not alter transition probabilities or frequency magnitudes. The resulting positive-sign matter generator analyzed here is exactly
    H_h=Σ_j h(x_j)[P_j²/(2x_j² Δ)+x_j²(φ_(j+1)−φ_j)²/(2Δ)],
    h(x)=1−x²/L_c², L_c²=4π² c l₀².
The vacuum counterterm is a scalar in the selected branch and has no effect on pair matrix elements. This is specifically the sum of the source's displayed zeroth and retained constant-branch first-order matter terms, not an assertion that all other H^(1) matrix elements vanish in the full coupled model. Restrict to L_c>l₀, equivalently c>1/(4π²), so h is strictly positive over the box. In particular the relative coefficient γ/g₀ is 1/(4π² c l₀²) in these units and does not itself contain an extra ℓ_Pl suppression. The overall clock-time scale still has √G, and we keep those two effects separate.

Choose Dirichlet radial box endpoints, φ₀=φ_N=0 (the original source uses sine modes; here we specify a mathematically complete Dirichlet sine basis rather than an incomplete choice of even harmonics). Take Δ=(l₀−x₀)/N and include both boundary links. At each fixed finite lattice the quadratic Hamiltonian is strictly positive in its oscillator variables: the momentum weights are positive and a vector of zero gradient energy must have equal φ at all sites, hence zero by the Dirichlet endpoints. All oscillators are real frequency and the actual dressed finite-lattice Gaussian ground state exists. This directly excludes any linear instability of the retained matter dynamics for this parameter regime regardless of perturbation expansion.

The canonical change U_j=x_j φ_j, Π_j=P_j/x_j gives the exact finite form
    Σ h_j Π_j²/(2Δ)+Σ h_j[(x_j/x_(j+1))U_(j+1)−U_j]²/(2Δ).
For fixed smooth fields its continuum limit is readily checked by Taylor on the true lattice difference. More generally the exact finite-lattice squared frequencies are the generalized Rayleigh eigenvalues of the weighted Dirichlet gradient form in φ with numerator Σ Δ h_j x_j² |(φ_(j+1)−φ_j)/Δ|², norm Σ Δ x_j²/h_j |φ_j|². The smooth positive weights on the compact box ensure each fixed frequency converges as Δ→0 to its continuum Sturm–Liouville counterpart: piecewise-linear interpolation converts the gradient to the exact segment derivative and the positive mass quadratures converge on bounded-energy vectors, while sampling smooth continuum Dirichlet trial subspaces gives the matching minmax upper bounds. In detail coefficients on each link differ from their continuous values by O(Δ), uniformly; quadrature of the linearly interpolated squared norm differs from the trapezoid by Δ² times a bounded gradient form, and mass weights are comparably bounded above/below. These estimates supply both minmax directions for each fixed index. We do not claim uniform convergence for modes near the lattice ultraviolet edge.

## 2. Exact dressed continuum normal modes

For the continuum approximation actually used by the source, set u=xφ, π=P/x as canonical radial fields. Integration by parts with fixed Dirichlet endpoints gives
    H_h=1/2 ∫[h π²+h(u'−u/x)²]dx
       =1/2 ∫[h π²+h u'^2+(h'/x)u²]dx.
Indeed the cross term −(h/x)(u²)' integrates to (h'/x−h/x²)u², and the latter −h/x² cancels the explicit h/x². For h as above h'/x=−2/L_c².

Now change the radial coordinate to s=L_c artanh(x/L_c), so dx=h ds and h=sech²(s/L_c). Set q(s)=u(x(s)), p(s)=h(x(s))π(x(s)); this is an exact canonical change because ∫π·du dx=∫p·dq ds. The dressed Hamiltonian is therefore
    H_h=1/2 ∫_(s₀)^(s₁) [p²+q_s²−(2/L_c²)sech²(s/L_c)q²] ds.
The normal-mode operator is the exactly solvable l=1 Pöschl–Teller operator
    L=−∂_s²−(2/L_c²)sech²(s/L_c).
Its Dirichlet spectrum is strictly positive here because the original transformed spatial quadratic form was ∫ h|u'−u/x|² and can vanish only for u proportional to x, excluded by the endpoints. Ordinary weighted Poincaré on the finite box gives the positive lowest eigenvalue. Thus the negative effective potential does not indicate a tachyon; the original boundary domain matters.

With W(s)=tanh(s/L_c)/L_c and A=∂_s+W, the exact factorization L=A* A−1/L_c² and partner A A*−1/L_c²=−∂_s² follow from W'=1/L_c²−W². In the bulk all positive-energy solutions at k²>0 are generated by
    q_±(s;k)=(W(s)∓ik)e^(±iks).
They are independent because the free solutions are independent and A A* acts on them by strictly positive k²+1/L_c². Imposing the two actual Dirichlet conditions gives the exact frequency equation, with L_s=s₁−s₀ and W_i=W(s_i)>0:
    k L_s+arctan(k/W₀)−arctan(k/W₁)=π n, n positive integer.
This follows from the explicit two-column boundary determinant, equivalently exp(2ik L_s)=[(W₀−ik)(W₁+ik)]/[(W₀+ik)(W₁−ik)]. Positive roots are the actual continuum dressed frequencies. Since 0<arctan(k/W₀)−arctan(k/W₁)<π/2, they lie in the corresponding intervals ((n−1/2)π/L_s,nπ/L_s); the self-adjoint Dirichlet problem has its ordinary simple positive spectrum. There is no massless zero mode in this box. On the actual finite lattice all modes also remain positive and the fixed-index frequencies converge to this spectrum as above.

This gives a real closed normal-mode description of the source's retained first-order matter Hamiltonian summed with its zeroth order. Treating h exactly here resums only those displayed quadratic terms; omitted higher-order gravity corrections must not be assumed small at arbitrary times or parameters. The dressed quadratic Hamiltonian by itself has a stationary positive Gaussian vacuum. A sudden use of the zeroth-order vacuum instead is a different state preparation that can produce finite-time excitation.

## 3. Correct canonical first-order pair and number mixing matrices

The continuum free matter field u=xφ has H₀=1/2 ∫(π²+u'^2) dx on this Dirichlet box, length L_box=l₀−x₀. Its complete real normalized modes are e_n=√(2/L_box) sin[k_n(x−x₀)], k_n=πn/L_box, n≥1. The exact h-dependent correction of the retained source quadratic expression is
    V=−1/(2L_c²) ∫[x²(π²+u'^2)+2u²]dx.
The plus 2u² inside the bracket follows from the same true radial cross-term integration as above: ∫x²(u'−u/x)²=∫x²u'^2+2u². Let A_nm=∫x² e_ne_m and B_nm=∫x² e_n'e_m'+2δ_nm. Twice integrating the derivative of e_ne_m, both its value and first derivative vanishing at the endpoints, gives exactly
    B_nm=(k_n²+k_m²) A_nm/2+3δ_nm.
Use q_n=(a_n+a_n†)/√(2k_n), p_n=−i√(k_n/2)(a_n−a_n†). On a finite mode cutoff, after normal ordering the constant, the pair coefficient in Σ P_nm(a_n† a_m†+a_n a_m) and number coefficient in Σ N_nm a_n†a_m are exactly
    P_nm=−[B_nm−k_n k_m A_nm]/(4 L_c² √(k_n k_m)),
    N_nm=−[B_nm+k_n k_m A_nm]/(2 L_c² √(k_n k_m)).
Both are real symmetric. In particular the pair numerator is (k_n−k_m)² A_nm/2+3δ_nm; the number numerator is (k_n+k_m)² A_nm/2+3δ_nm. The different signs follow from the actual canonical momentum i, not a convention about the overall Hamiltonian sign. This is why near-degenerate spatial matrix entries can enhance number-preserving mixing but cancel in vacuum pair production.

For n≠m, elementary radial integration gives, with D_nm=l₀(-1)^(n+m)−x₀,
    A_nm=(2 D_nm/L_box)[1/(k_n−k_m)²−1/(k_n+k_m)²].
Both cosine integrals follow by integrating x² twice; the sine endpoints vanish because the mode phases have integer π. Then the exact off-diagonal pair coefficient is
    P_nm=−D_nm/(L_box L_c²) ·√(k_n k_m)/(k_n+k_m)²    (n≠m),
and the diagonal coefficient is
    P_nn=−3/(4 L_c² k_n).
The apparent (k_n−k_m)^-2 enhancement in A_nm cancels completely in the pair matrix. In particular its diagonal also loses the large k_n x² term. These are direct rederived matrix elements of the stated quadratic H0+H1; if source Eqs.43–45 are read as using the same spatial prefactor for pair and number terms, that reading is not equivalent to the canonical quadratic operator Eq.40, because its actual P² contribution changes sign between pair and number terms. Our statement is for a complete Dirichlet basis and the explicitly specified finite box; changing boundary conditions modifies spatial integral details but not this canonical kinetic sign distinction. We do not claim the source's qualitative small-transition conclusion is refuted.

## 4. Rigorous ultraviolet contrast: instantaneous free-vacuum vector vs finite-time first-order probabilities

At fixed mode cutoff the vacuum-to-pair part of the first-order interaction-picture state after scaled matter time τ is exactly
    ψ_pair^(1)(τ)=−iΣ_(n,m) M_nm(τ) a_n†a_m†|0>,
    M_nm=P_nm ∫₀^τ exp[i(k_n+k_m)t]dt.
The omitted normal-order constant only contributes a vacuum phase. For symmetric M the norm² is exactly 2Σ|M_nm|² by CCR, and its free positive excitation energy is 2Σ(k_n+k_m)|M_nm|². These are finite-mode identities; no improper gravity eigenstates enter the estimate after the selected branch's matter operator is fixed.

For n≠m the exact pair coefficient satisfies
    |P_nm|≤C √(nm)/(n+m)²,
where C=(l₀+x₀)/(π L_c²) in the box normalization. The oscillatory time integral has magnitude at most min(|τ|,2/(k_n+k_m)), hence for every finite τ, in fact uniformly over τ,
    |M_nm|≤C' √(nm)/(n+m)³.
The diagonal M_nn is O(n^-2). Writing s=n+m, the exact sum Σ_(n=1)^(s−1) n(s−n)=(s³−s)/6 proves that Σ off-diagonal |M_nm|² is bounded by a constant times Σ s^-3, and the free energy-weighted sum by Σ s^-2. Both converge absolutely as the ultraviolet mode cutoff tends to infinity in this continuum box approximation. Thus at first order the total vacuum-to-pair probability and energy are uniformly bounded in the continuum ultraviolet cutoff, even without retaining the original lattice regulator. This bound is not a nonperturbative-in-time probability statement about the full coupled gravitational theory: it is the explicit norm of the first-order pair vector. The exact dressed ground state of H_h, rather than the free vacuum, has no time-dependent spontaneous creation from this static quadratic Hamiltonian by itself.

There is a complementary nonuniformity. Since |D_nm|≥L_box>0 for all n≠m, the raw instantaneous off-diagonal P matrix has |P_nm| bounded above and below by nonzero constants times √(nm)/(n+m)². Consequently the truncated norm² of (normal-ordered V)|0> grows logarithmically with the mode cutoff: on complete shells s≤N the summed squared matrix entries are comparable to s³/s⁴=1/s, while the shells up to 2N give the matching upper logarithmic bound. No scalar normal-order counterterm cancels a two-particle vector. The continuum free vacuum is therefore not in the domain of the naive instantaneous perturbation operator acting through this Fock pair series, even though the first-order *integrated* excitation vector and its energy are well defined. At any fixed original finite spin-network lattice cutoff no such domain divergence occurs. The distinction explains why uncontrolled formal transition densities between improper states are not interchangeable with true normalized finite-time probabilities, and why the phase integration must be retained in continuum comparisons. It does not mean the positive dressed quadratic form lacks a well-defined self-adjoint Hamiltonian.

## Status and physical scope

This is the actual radial scalar quadratic Hamiltonian induced by the source's retained branch (Eq.40), with specified Dirichlet box and clock-time normalization. We established actual finite-lattice positivity, fixed-index continuum connection, exact dressed continuum Pöschl–Teller modes, canonical pair versus number mixing, and finite-time leading ultraviolet estimates. No full interacting gravity backreaction, total asymptotic clock Hamiltonian construction or near-horizon scattering theorem is claimed. Finite Lean companion GOPRelationalScalarDressedModes verifies exact algebra of the factorization and pair cancellation. The infinite normal-mode and probability claims are mathematical analytical derivations, separate from the finite Lean kernel targets.
