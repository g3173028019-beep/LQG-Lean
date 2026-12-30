[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Regulator refinement from a regular macroscopic contracting slice: a sharp power separates local pinch before the homogeneous bounce from survival to the lower turn

Start the *actual positive-Λ HLL* graph at a fixed nonzero physical torus radius a₀ and fixed total dust mass, not at a regulator-sized cell or with initially finite inhomogeneity. A genuine wavelength-two alternating relative face-area seed ξ₀=g n^(−α), α>0, vanishes in every normalized initial local metric reading as n→∞. Yet for α<3+β² it produces local zero volume in half the cells BEFORE the regulator's own nonsingular homogeneous lower turn, at a macroscopic radius parametrically larger than that lower turn. For α>3+β² it stays negligible through the whole contraction to the turn. At equality the coefficient g, not just the power, decides. This is a controlled nonuniform long/dense-regulator limit of classical graph solutions, not evidence for a continuum singularity at positive radius or a uniform fixed-ħ quantization of vanishing physical cell areas.

**Actual sequence.** Use even side n, fixed λ=Λ/3>0, B=β²>0, A=1+B, C=1/(4AB). Let normalized per-cell energy e=m/n³, m>0 fixed, x₀=a₀/n. In the negative-angle time-reversed principal lobe take the contracting *small-holonomy* root at x₀: y=sin²a=(1−√D)/(2A), D=1−4AB(λx²+e/x). Its initial angle tends to zero; a growing signed checker coordinate does not require starting the universe on a high-holonomy branch. Use b_odd=0 and p_{x,y,±}=x₀²(1±ξ₀). The exact sector continues with the same homogeneous x(t), angle and total energy until either a volume or a clock tip. Let L<U be its turning cell radii. They satisfy e=λLU(L+U), C=λ(L²+LU+U²), L~m/(C n³) and U→√(C/λ)>0.

**A uniform transfer down to the INNER turn.** On this contraction the normalized contrast increases monotonically and exactly obeys
  ξ(x)/ξ₀=(x₀/x)^(3/2) exp[(B/2) ∫_x^{x₀} dX/(X√D(X))].
Do not Taylor-expand the square root before locating its moving zero. Uniformly for L≤X≤x₀,
  D=(1−L/X) [1−(L²+LX+X²)/(U²+UL+L²)] .
The square bracket is 1+O(n⁻²) over the *whole* interval, and the remaining integral grows by at most O(log n). With G(z)=(√z+√(z−1))², z≥1,
  ∫_x^{x₀} dX/(X√D) = log[G(x₀/L)/G(x/L)] + O(n⁻² log n).
Thus the algebraic extrapolation to the lower turning point, used only to decide if positive triads last until then, gives
  ξ_L ~ 2^B g (a₀ C/m)^((3+B)/2) n^(3+B−α).
It is crucial to use the accumulating actual gravitational scalar transport, not just the x^(−3/2) geometric volume factor; neglecting it would miss β² in the critical exponent. Nor is this the full-cycle e^(J) multiplier, since the comparison begins at a macroscopic low-holonomy slice and stops at the *first* lower turn.

**Three sharp cases.** Write a_pin=n x_pin for the physical background radius when the minus parity first reaches zero local volume.
- 0<α<3+B: there is a first pinch with x_pin/L→∞ and x_pin/x₀→0. There G(x/L)~4x/L, so
    a_pin ~ a₀ g^(2/(3+B)) n^(−2α/(3+B)).
  The homogeneous minimum nL~m/(C n²) is parametrically smaller. The remaining proper time to the unperturbed lower turn is asymptotic to (2/(3√m)) a_pin^(3/2): split the true signed time integral at M L (inner contribution O_M(e)), then on X≫L, nX→0 one has |xdot|~√(e/X). No perturbed Einstein solution is continued past its endpoint to define this time; it compares the two preparations.
- α>3+B: ξ_L→0. No local degeneracy anywhere on the contraction and even the maximum normalized alternating volume difference vanishes there.
- α=3+B: put χ=2^B g(a₀ C/m)^((3+B)/2). For χ<1 the physical lower turn is reached with limiting contrast χ; for χ>1 the endpoint is at x_pin/L→z>1, the unique root z^(3/2)G(z)^(B/2)=χ. If χ=1 the limiting lowest layer just touches zero *in rescaled relative variables* at the lower turn; the sign of finite-n subleading corrections requires the more precisely specified seed and is not inferred from the leading law.

**The preceding singularity is genuinely the volume boundary.** The true signed on-site values are e_±=e[1±ξ(1−2λ(nx)³/m)/3]. For any fixed compact radius interval separated from zero the contrast tends to zero uniformly, so the masses are positive there. Below a sufficiently small *fixed* radius one has |1−2λ(nx)³/m|≤1; hence as long as ξ≤1 every local mass stays ≥2e/3. At a preturn pinch in the strict lower-power regime the normalized positive local masses e_±/e→1±1/3. None of these results is an artifact of violating the positive dust branch earlier. For 2<α<3+B even n²ξ₀→0; a smooth interpolation of a fixed unit-period profile of amplitude ξ₀ at frequency n has first and second material derivatives vanishing initially. That statement concerns the marked grid preparation, not a continuum theorem about each interpolated spacetime. All the preturn pinch radii tend to zero; the comparison shows the instability of a cutoff bounce scale, not failure of convergence on every compact interval before the continuum dust crunch.

**One useful separate all-energy consequence of the same bound.** On the growing orientation choose an exact seed that first attains prescribed contrast c≤1 at a lower turn after any integer M≥1 complete cycles, by launching at the preceding lower turn with c exp(−MJ). At every earlier point in those cycles the monotonic d/√x identity gives |ξ|≤c(L/x)^(3/2). Since e=λLU(L+U),
  |ξ| |1−2λx³/e| ≤ c max{1, 2√(LU)/(L+U)} = c .
Thus both parity masses are ≥e(1−c/3) over the *full* experiment at every nonzero energy, including the low-energy band that also admits clock-first trajectories with a different timing. At c=1 this supplies a true, strictly positive-local-mass pinching trajectory for every e, with arbitrarily small launch amplitude by taking M large. It does not erase the distinct lower-energy mass-first case.

[Source HLL Hamiltonian](https://arxiv.org/abs/2005.00883). The finite Lean leaf checks the moving-root factorization, algebra behind the inner primitive, the local mass margin and cycle AM–GM identity. Uniform matched asymptotics and physical proper-time conclusions are analytical. This cutoff experiment does not require a whole build or propagating a quantum state through zero area.
