[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact Floquet band on actual flat standard LQC negative-Λ cyclic background

## Scope and main result

For every fixed negative cosmological constant in the standard improved flat LQC massless-scalar effective background, source-free minimally coupled massless **spectator scalar** perturbations have a strictly open Floquet-unstable comoving wave-number interval containing the explicit central wave number π/T_η, where T_η is the conformal-time period of the exact cyclic scale factor. The proof uses the actual Hamiltonian background and physical scalar action, not a Mathieu approximation, large modulation expansion, or a numerical scan. The unstable interval exists even for arbitrarily small |Λ|; the central wavelength is physically long compared with the quantum-gravity curvature length throughout each cycle when |Λ|/ρ_c is small. The same ordinary metric tensor equation would have this property if the chosen prescription reduces to it, but we do not claim the deformed-algebra or fully quantized LQC tensor perturbation result. The homogeneous background quantum model can remain sharply peaked in its selected sector while these independent inhomogeneous test modes amplify. Backreaction and the exact joint quantum constraint remain distinct unsolved issues.

Primary background: E. Bentivegna and T. Pawlowski, [arXiv:0803.4446](https://arxiv.org/abs/0803.4446), Eqs.6.1 and B1–B4, the original effective standard-LQC Hamiltonian and total-density Friedmann equation tested against the quantum homogeneous model. This packet does not contradict their bounded homogeneous dispersion estimate; it asks a new physical perturbation question.

## 1. Exact actual periodic background in proper and conformal time

Let κ=8πG, rc=ρ_c>0, L=−Λ/κ>0, P_φ nonzero, and A=P_φ²/2 in a unit fiducial cell. The actual proper-time Hamiltonian is
\[
 C=-rc\,v\sin² b+\frac{P_\phi²}{2v}-L v=0,\qquad v=a³,
\]
with standard improved b and rc=3/(κγ²λ²), λ=√Δ. The conserved scalar momentum gives total density ρ=A/v²−L. Source Eq.B3 is H²=(κ/3)ρ(1−ρ/rc); the original Hamilton equations also give \dot H=−κ(ρ+L)(1−2ρ/rc), valid at both zeros by their smooth extension. Thus the true bounce has ρ=rc and \dot H=κ(rc+L)>0, and the true recollapse has ρ=0 and \dot H=−κL<0. These exclude arbitrary static solutions of a squared Friedmann equation at its roots.

For y=v²=a⁶ the exact polynomial is
\[
 \dot y²=\frac{12κ}{rc}(A-Ly)((rc+L)y-A)
 =\omega²(y-y_B)(y_R-y),\quad
 \omega=\sqrt{12κ L(rc+L)/rc},
\]
with y_B=A/(rc+L), y_R=A/L. The unique smooth Hamiltonian solution starting at the quantum bounce and moving into expansion is
\[
 y(t)=m-d\cos\omega t,\qquad m=(y_R+y_B)/2,\quad d=(y_R-y_B)/2>0 .
\]
The reversed branches join smoothly at recollapse and bounce (also confirmed by the actual signs of \dot H), and repeat indefinitely at the background effective level. The scalar clock \dot φ=P_φ/v is nonzero; the background scalar itself is not periodic but a increases and recollapses in each clock interval.

The proper-time period is 2π/ω. Define conformal time \eta(t)=∫_0^t a(u)^{-1}du, a smooth increasing bijection of ℝ since 0<a_B≤a≤a_R<∞. Then a(\eta) is even about each bounce and each recollapse, has period
\[
 T_\eta=\int_0^{2π/\omega}dt/a(t),\qquad H_\eta=T_\eta/2,
\]
and increases strictly on 0<η<H_η. Both derivatives a' vanish at the two endpoints; the conformal derivative w=a'/a is strictly positive on that open half-cycle. No small amplitude assumption is made.

## 2. Exact physical minimal scalar mode

An independent spectator scalar χ with zero homogeneous expectation on a flat spatial ℝ³ has action, for each real physical Fourier quadrature,
\[
 S_k=\tfrac12\int d\eta\,a²[(\chi')²-k²\chi²],\quad
 p=a²\chi',\qquad \chi''+2w\chi'+k²\chi=0.
\]
Spatial compactification can discretize k, but the band asserted below is continuous for ℝ³; a particular fixed compact topology must be checked for discrete hits. The canonical pair (\chi,p) has exact symplectic transfer of unit determinant because its Hamiltonian flow has zero phase-space divergence:
\[
 \chi'=p/a²,\quad p'=-k² a²\chi.
\]
The alternative canonical mode u=aχ solves u''+(k²−a''/a)u=0, with bounded periodic equivalence of its phase-space variables to (\chi,p). Thus any nontrivial exponential Floquet growth is physical in χ and its derivative, not just the rescaling by a. This is a spectator field, not the background-clock gauge scalar perturbation, and not an assertion about a deformed hypersurface deformation algebra.

## 3. A strict central instability without any numerical spectral problem

For fixed k>0 choose the real Prüfer phase of a nonzero solution by χ=R sinθ, χ'/k=R cosθ, R>0. A real solution cannot have both coordinate and derivative zero unless it vanishes identically. The exact equation therefore gives
\[
 \theta'=k+w\sin(2\theta).
\]
In particular at each boundary θ=nπ/2 the phase derivative is strictly k. Consider k_*=π/(2H_η)=π/T_η. Two independent real initial solutions at the bounce have (χ,p)=(1,0) (N) and (0,1) (D), corresponding to θ_N(0)=π/2, θ_D(0)=0. We show both have χ(H_η)>0 and χ'(H_η)<0.

For N, if the phase is in (π/2,π), then θ'<k_* since w>0. It cannot cross π/2 downward, because at that boundary θ'=k_*>0. It cannot hit π on or before H_η: integrating θ'<k_* on the interval from π/2 would give a total increase strictly less than π/2. Thus θ_N(H_η)∈(π/2,π). This proof does not assume monotonicity within that range.

For D, until first hitting π/2 one has θ'>k_* in (0,π/2), and the phase starts strictly increasing. It must hit π/2 at some t_D<H_η; otherwise integrating gives θ_D(H_η)>π/2, a contradiction to noncrossing. After the first hit it cannot cross downward; while below π its derivative is less than k_*. Hence it cannot hit π within the remaining duration H_η−t_D<H_η. Thus θ_D(H_η) also lies in (π/2,π). The two asserted signs follow strictly.

Let A_k be the half-cycle transfer matrix in the actual (\chi,p) variables, with columns N and D:
\[
 A_k=\begin{pmatrix}a&b\\c&d\end{pmatrix},\quad ad-bc=1.
\]
At k_*, the phase result implies a>0, b>0, c<0, d<0. Because a(\eta) is reflection symmetric about the recollapse, time reversal reverses p but not χ. Set J=diag(1,−1). The second-half forward transfer is exactly J A_k^{-1} J. Thus the true full-period transfer and trace are
\[
 \mathcal M_k=J A_k^{-1}J A_k,\qquad
 \operatorname{Tr}\mathcal M_k
 =2(ad+bc)=4ad-2 .
\]
At k_* we have ad<0, hence Tr M<−2 strictly. Its determinant is one, so the two multipliers are distinct real negative reciprocals, one of modulus >1 and the other <1. Smooth dependence on k preserves Tr M<−2 on an open interval about k_*. This establishes a strict Floquet band at an **explicit physical central scale for every L>0 and A>0** without invoking an inverse-spectral theorem or potential monotonicity. Equivalently, the lowest DN and ND antiperiodic band edges straddle k_*: for their respective positive ground-state modes the same angle integration yields k_DN H_η<π/2<k_ND H_η (ordinary regular Sturm oscillation identifies the first antiperiodic pair). The direct trace proof above is sufficient independently of this optional identification.

## 4. Physical growth, even for normalized quantum test modes

For k in the open band let λ_g<−1 be the growing multiplier, λ_d=1/λ_g the decaying multiplier, and let e_g,e_d be real independent phase-space eigenvectors at the bounce. After n cycles, the actual phase-space vector is λ_g^n c_g e_g+λ_d^n c_d e_d. Except for initial data in one real decaying line, it grows exponentially in any fixed positive norm; a suitable positive physical norm is p²/a_B²+k²a_B²χ² at the repeated identical background phases. Generic real data therefore cannot remain bounded over infinitely many cycles.

For a canonically normalized complex quantum mode, χ p*−χ* p=i (up to the chosen nonzero normalization convention), neither c_g nor c_d can vanish because a complex vector proportional to one real eigenvector has zero symplectic self-pairing. Every such normalized mode necessarily has future exponential growth, independent of the local vacuum convention at the initial bounce. A positive measure of comoving modes exists on ℝ³, and for smooth normalized vacuum mode data any compact subinterval with uniform nonzero growth and nonzero initial growing coefficient has exponentially growing unrenormalized positive finite-band energy. This is a finite-band statement, not an assertion about unrenormalized total vacuum energy. An independent subtraction of a fixed periodic reference cannot cancel this secular finite-band excitation. At sufficiently large perturbation amplitude the underlying test-field approximation breaks down and one must include backreaction. No conclusion is drawn about a fully quantum inhomogeneous negative-Λ state, all modes, or a number of stable cycles in the actual quantum geometry.

## 5. The band center is not a trans-Planckian input for small Λ

Let r=L/(L+rc). Since y(t)=y_R[r+(1−r)\sin²(ωt/2)], the exact conformal period is
\[
 T_\eta=\frac{(L/A)^{1/6}}{\omega}J(r),\quad
 J(r)=\int_0^{2π}[r+(1-r)\sin²(\theta/2)]^{-1/6}d\theta .
\]
For L/rc→0, dominated convergence applies since the integrand is bounded by |\sin(θ/2)|^{-1/3}, integrable at both endpoints. Thus J(r)→J0=2√π Γ(1/3)/Γ(5/6), and
\[
 k_*=\frac{\pi}{T_\eta}\sim
 \frac{\pi\sqrt{12κ}}{J_0}A^{1/6}L^{1/3},\qquad
 \frac{k_*}{a_B}\sim
 \frac{\pi\sqrt{12κ}}{J_0}\,rc^{1/6} L^{1/3}.
\]
The maximum physical wave number within the full cycle occurs at a_B. Relative to the quantum curvature inverse length √(κrc), this goes to zero like (L/rc)^{1/3}. One can choose a sufficiently small positive open subinterval of the unstable band around k_* to retain the same long physical wavelengths. This does not remove the effective-gravity approximation at the bounce itself, but excludes an explanation of the instability solely by input modes exceeding the quantum-gravity wave-number scale. The fiducial scalar momentum A cancels out of this physical scale.

## Verification boundary

The independent finite Std leaf StandardLQCCyclicPerturbationFloquet.lean checks the effective volume factorization, endpoint densities, physical Prüfer derivative numerator, exact reflected monodromy trace and determinant, strict negative-trace implication and Wronskian obstruction. The actual smooth Hamiltonian background, continuous phase comparison, analytic Floquet interpretation and long-wavelength limit are the accompanying derivations, not claimed already kernel-proved. This extends the actual standard-LQC physical background into a definite inhomogeneous test-field observable rather than another homogeneous volume or clock scan, and does not claim a new literature-priority result.