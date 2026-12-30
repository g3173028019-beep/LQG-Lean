[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Quantum fluctuations of an actual reconstructed metric over a finite clock ratio

The Kasner-velocity result by itself did not measure a nonlinear geometric quantity. Here integrate the *true remaining Einstein metric constraint* between areal clocks t and c t for fixed c>1. Its spatial mean directly determines the change in the average logarithm of the longitudinal metric ruler. A self-adjoint, translation-invariant Wick-subtracted readout exists for every t>0. As t approaches the endpoint its fluctuations have a nonzero Gaussian scaling law, unaffected by any fixed Fock-normal excitation at leading scale. With the actual matched positive gravitational lattice the law has a sharp crossover: increasing the number of spatial nodes cannot be interchanged with endpoint contraction if one asks about this variance. Neither a claim about a non-reduced LQG Hamiltonian nor a claim about quantizing pointwise curvature is needed.

## Exact nonlinear constraint readout and positive-time existence

Use the same polarized vacuum torus, areal time, positive coupling g and orthonormal sine/cosine modes as in continuum-gowdy-quantum-endpoint.md. Write bar for the normalized circle average. Classically
  L(t,c)=Λ̄(c t)−Λ̄(t)=(1/(2π))∫_t^{ct}ds ∫₀^{2π}dσ s[(P_s)²+(P_σ)²] .
The change of the averaged log longitudinal scale density is [L(t,c)−log c]/4. This is translation invariant after areal reduction; it is not the log of the integral of a local scale factor. A fixed homogeneous degree of freedom is separate and contributes only its finite log c term. The gravitational oscillators are those of [Corichi, Cortez and Mena Marugán](https://arxiv.org/abs/gr-qc/0603006), not auxiliary spectator matter. On the selected matched finite lattice use the same quadratic sum with precisely its regularized positive gradient energy; this is the longitudinal *mean* recovered from the reduced energy, not a claim of a separate unaveraged LQG lapse operator.

Choose the outgoing Hankel Fock vacuum, which is normal in the preferred representation: in each real oscillator let the positive-frequency P mode at time s be √(πgℏ/4) H₀⁽²⁾(ωs). Its canonical Wronskian is iℏ in momentum sP_s/g. The rescaled mode √(s/g)P differs at fixed reference s₀ from the massless ξ vacuum by a Bogoliubov coefficient O((ωs₀)⁻²); translation invariance and Hilbert–Schmidt summability imply normality. Wick-subtract that vacuum's expectation for each finite mode. Write d=πgℏ/4, x=ωt, u=H₀⁽²⁾, v=H₁⁽²⁾. The exact one-real-mode operator, before the spatial factor 1/(2π), is
  Q(x)=2A(x) a†a+B(x) a²+conj(B(x)) a†² ,
  A(x)=d∫ₓ^{cx} y(|u|²+|v|²) dy,
  B(x)=d[F(cx)−F(x)],    F(y)=y²(u²+v²)−yuv .
The Hankel recurrence gives F'=y(u²+v²); so the *entire time integration* is done before the cutoff is removed. The vacuum is centered, Var(Q)=2|B|². The real cosine/sine summed operator at each ω commutes with their common rotation, so Q_c+Q_s is well-defined on the residual momentum-zero Hilbert space. The individual cosine or sine Q is not a separate gauge-invariant meter.

A>|B| at every positive x: equality in the integral triangle inequality would require a common constant complex ray for both u and v and across the whole time interval, contrary to their nonzero Hankel Wronskian. At large x, A=O(x) with A/x→4d(c−1)/π, and F(x)=O(1/x): in its expression the two O(1) oscillatory terms cancel (or integrate the outgoing asymptotic e^(−2iy)/y). At x↓0,
  A→(4d/π²)log c,   B→−(4d/π²)log c .
Thus A,B are bounded on any compact x range including zero. For fixed t>0, diagonalize Q(x) by squeezing with tanh(2r)=|B|/A. At high n, r_n=O(n⁻²), ∑sinh²(r_n)<∞ and ∑[A−√(A²−|B|²)]<∞. The product unitary and finite scalar shift conjugate the Wick readout to the self-adjoint number operator sum with weights 2√(A²−|B|²), times the circle normalization. In particular finite-mode vacuum vectors have finite variance since ∑|B|²<∞. The bounded-time integration is essential here; one cannot infer domain results for the instantaneous bare clock derivative. No claim about finite variance on every normal state is made.

## Nonzero continuum law, including fluctuations rather than just the expectation

Put H_c(x)=|F(cx)−F(x)|². It tends to 16 log²c/π⁴ at zero and is O(x⁻²) at infinity. The exact vacuum variance, with both polarizations of the *angular Fourier mode* (real sine and cosine of one physical graviton field), is
  Var L_Wick(t,c)=(gℏ)²/16 Σ_{n≥1} H_c(nt).
Hence
  t Var L_Wick(t,c) → K_c = (gℏ)²/16 ∫₀^∞ H_c(x) dx,    0<K_c<∞ .
For an independent scale check when c=2, the truncated integral up to x=64 is 0.25122312 (not the value of the untruncated integral). The law itself is
  √t L_Wick(t,c) ⇒ Normal(0,K_c).
For x≤R the coefficients A,B are uniformly bounded. In the product Hankel vacuum the spectral laws of the different real oscillators are independent; centered third absolute moments are bounded on this set, e.g. by the fourth vacuum moment of the quadratic polynomial. Lindeberg on this band gives its Gaussian limit. The variance from x>R multiplied by t is O(1/R), uniformly for sufficiently small t; send R→∞. This step is important: high-frequency rare pairs need not have a uniform global fourth moment, and a formal termwise fourth-moment estimate would be insufficient.

The characteristic-operator limit is weakly exp(−s²K_c/2) times the identity *on this representation*. Indeed for bra/ket vectors exciting only finitely many fixed modes, each low-mode characteristic tends strongly to identity as its multiplier √t vanishes and A,B converge. One can verify this on the finite-number core with the spectral bound ∥(e^{iδQ}−1)ψ∥≤|δ|∥Qψ∥, then use density. The high vacuum block has the above universal law, and boundedness extends the weak limit to the whole Fock space and all density-matrix expectations, including physical momentum-neutral states. Thus the centered *distributional* statement, not a variance or energy claim for arbitrary states, holds for every Fock-normal state when the Wick convention is kept fixed. A deterministic subtraction can translate this limiting bell curve but cannot keep the unscaled vacuum readout concentrated in any bounded interval as t→0. This concerns contraction by a **fixed ratio** c, not integration all the way from a fixed upper time: for the latter upper endpoint the large diagonal coefficient changes the rare-event law.

## Which part a finite physical spatial regulator retains

Let h=2π/M with M odd, J=(M−1)/2, Ω(q)=√[4sin²(q/2)+2sin⁴(q/2)]. The earlier matched positive lift of the gauge-fixed true gravitational polarization gives ω_h(n)=Ω(nh)/h between 2n/π and √(3/2)n. Use the Hankel reference for these actual frequencies, the same preferred Fock representation in the limit. The variance is exactly the finite sum above with H_c(tω_h(n)). If h/t→0, dominated low-mode Riemann sums and the uniform O(x⁻²) tail give the continuum K_c with the same √t scaling. If h/t→η∈(0,∞), then
  t Var L_Wick → (gℏ)²/(16η) ∫₀^π H_c(Ω(q)/η)dq .
If h/t→∞ with h→0, all tω_h go to zero and
  h Var L_Wick → (gℏ)² log² c/π³ .
These include all angular modes of the odd lattice. For finite η the variance constants are positive; the √t normalized law is again Gaussian. For h/t→∞ it is √h, not √t, which yields the nonzero Gaussian. The argument at finite η and at infinity uses the bounded-x moment estimate above on every mode; at η=0 retain the tail truncation. The same finite-low-mode approximation proves distributional universality on fixed normal states under the shared reference Fock embedding, with the discrete translation projector as in the preceding note. In the last regime the answer agrees independently with log c times the spatially averaged leading Kasner-velocity square at fixed cutoff: each mode power has vacuum mean C=gℏ/π and variance C².

Time-ratio integration and Wick subtraction make an actual mean log-ruler readout possible for positive clock values. They do not produce a uniformly sharp endpoint metric: to recover the continuum fluctuation coefficient the spatial mesh must resolve distances of order t. This comparison concerns the selected reduced quantum geometry only. The finite algebra (primitive, squeezing determinant, invariance, variance normalization) is checked by Lean; spectral construction, three scaling limits and probability law are analytic.
