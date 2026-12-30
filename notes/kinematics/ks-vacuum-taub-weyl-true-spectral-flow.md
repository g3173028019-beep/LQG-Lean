[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A finite quantum-geometry reading predicts a true Weyl spectral crossing on vacuum Taub

Does a regular solution of the vacuum gravitational constraints ever push a **geometric**, compact-space fermion through zero, rather than simply perturbing a free dispersion or moving a spurious real-Barbero lattice Weyl node? In the Lorentzian compact Taub region the answer is yes, with exact threshold m/ℓ=11/2. The first two modes are invariant under the actual time evolution and their Fock occupation under the forward and return crossing can be given exactly. A genuine finite geometric area and the spatial volume indicate which side of the crossing is being measured.

## Actual gravitational spacetime and the two finite electric readings

Use [Taub's homogeneous vacuum solution](https://doi.org/10.2307/1969567), not an arbitrary curve of Berger directions; its Euler-angle metric with the present normalization is also printed explicitly e.g. [§6, Eqs. (6.1)–(6.4)](https://academic.oup.com/mnras/article-pdf/185/4/807/3079975/mnras185-0807.pdf). On the globally hyperbolic finite region U(t)>0 let

    ds²=−dt²/U + a²(σ₁²+σ₂²)+c²σ₃²,
    a²=t²+ℓ², c²=4ℓ² U, U=(ℓ²+2mt−t²)/(t²+ℓ²).

The σ are SU(2) Maurer–Cartan forms normalized by [X₁,X₂]=X₃ and cycles ψ of length 4π in group parameter; ∫σ₁∧σ₂∧σ₃=16π². The interval ends at t=m±√(m²+ℓ²); we do not cross its Cauchy horizons. S³ is simply connected and has its unique spin structure. Put δ=c/a, x=t/ℓ, μ=m/ℓ>0. Then

    δ²=4(1+2μx−x²)/(1+x²)².

No bare Barbero A instead of Γ̃ is put into the Dirac Hamiltonian. The readout from canonical geometry can also be made without a gauge-fixed local triad component: choose a small **finite** embedded ruled rectangle g(u,v)=exp(uX₁)exp(vX₃) on the marked homogeneous group slice, 0≤u≤w, −v₀≤v≤v₀. Its two left-trivialized tangent vectors are a rotation of X₁ by v around X₃ and X₃ itself. They remain orthogonal and have respective lengths a and c for the entire rectangle. Thus D=Area/(2w v₀)=ac exactly; B=TotalVol/(16π²)=a²c exactly. This gives a=B/D and δ=D³/B², in particular the sign of D³−4B² detects the first crossing. These are SU(2)-gauge-invariant metric area and volume, as smooth symbols of the electric geometric observables on a marked KS background. We are not postulating an integrable everywhere-horizontal two-surface (the left horizontal fields do not commute). The marked group construction is isometric under changing group origin/horizontal azimuth. On x>0 the inferred a is monotone and can label slices physically within this solution; no universal Dirac clock or sharply classical joint spectrum is assumed.

## Actual spinor and a sharp vacuum-parameter threshold

For the intrinsic massless Weyl Dirac operator on each three-sphere, choose one chirality and orientation. [Hitchin](https://doi.org/10.1016/0001-8708(74)90021-8) gives the spectrum; [Bakas and Lüst, App. D](https://arxiv.org/pdf/1103.5693) exhibit it in this normalization. The crossing branch has

    aλ⁻_{p,q}=δ/4 − sqrt[4δ²pq+(p−q)²]/(2δ),    p,q=1,2,…,
    multiplicity p+q.

The positive other branch and unpaired branch never count as zero. At p=q=1, λ₁=(δ/4−1)/a with multiplicity 2. No other branch can cross if δ²<32: its zero condition δ⁴=16pqδ²+4(p−q)² requires δ²≥16pq and all other integer pairs have pq≥2.

The first crossing on the **actual vacuum solution** exists at μ=11/2 as a single tangency and occurs transversely on two distinct slices precisely for μ>11/2. For x≤0 the numerator in δ²−16 is strictly negative. For x>0 use the exact factorization

    (1+x²)²(δ²−16)/4
      =(2μ−11)x−(2x−1)²(x²+x+3).

At μ≤11/2 it can only vanish at equality with x=1/2. At μ>11/2 it is strictly positive at 1/2 and negative at x=0 and at large x; its second derivative −18−48x² is strictly negative, giving exactly two simple roots. At either root the numerator of U is positive, so both really are in the smooth Taub region. This distinguishes a touching zero without net local spectral flow from genuine sign changes.

For μ=6 the entire Taub region has δ²<20: 11[5(1+x²)²−(1+12x−x²)]=(11x−6)²+8+55x⁴>0. At x=0, 1/2, 1 respectively the exact δ² are 4, 432/25 and 12. Thus the spectral flow between 0 and 1/2 is +2, and between 1/2 and 1 is −2; it counts **all** possible Weyl zeros in either interval, not only a numerically tracked selected matrix. The total over both intervals is zero. This is a physical Lorentzian realization of the known Berger harmonic spinors, not a correction to or priority claim against Hitchin or the gravitational-instanton literature.

## Actual finite-Fock propagation is not inferred from eigenvalue signs alone

Choose the diagonal left-invariant coframe with zero shift/Fermi time gauge. In the Weyl equation its trace-of-extrinsic-curvature term is removed by the spinor half-density (or, equivalently, by multiplying by the square root of spatial volume density relative to fixed Haar). There is no time-dependent rotation of the spatial triad. The proper-time Hamiltonian on the common Hilbert space is D(t). Up to the global orientation convention, the dimensionless operator is σ₁L₁+σ₂L₂+δ⁻¹σ₃L₃+(δ/4+1/(2δ))I, where the L_i are the normalized SU(2) angular momenta. In the j=1/2, total magnetic zero doublet (|−½,↑⟩, |+½,↓⟩) one obtains the actual matrix

    aD = [[δ/4, 1], [1, δ/4]],

with the two independent Peter–Weyl spectator indices. Hence its antisymmetric vector is the **same vector for every time**, not an adiabatic approximation. On its exact two-mode eigenspace the time propagator is multiplication by exp(−i∫ N(t)λ₁(t)dt), N=U^−½. Start with these two Weyl modes occupied at x=0. At x=1/2 the actual state still occupies them both, now positive modes of the instantaneous sea. Their energy relative to this instantaneous two-mode vacuum is 2λ₁>0. The opposite chirality of a four-component Dirac field has two holes instead: the four-mode relative vector charge is zero, axial occupation imbalance is four, and relative proper energy is 4λ₁, with λ₁=(6√3−10)/(5√5 ℓ). At x=1 the same occupations again agree with that instantaneous vacuum in the selected block. The filled spectator pair is rotationally neutral (exterior square of the SU(2) doublet). Other noncrossing, noncommuting blocks can generally produce extra particle–hole excitations; no global in/out Fock particle count, fully renormalized axial current, Pontryagin equality without boundary corrections, or fermion backreaction is asserted.

KSTaubWeylFlow checks the exact vacuum threshold and global spectral-ceiling certificates, the genuine spin block's fixed crossing eigenspace and commuting evolution, and finite-area/volume conversion. The spacetime solution, complete Berger spectrum, homogeneous metric and proper-time Dirac reductions, and finite-Fock interpretation are analytical as identified.
