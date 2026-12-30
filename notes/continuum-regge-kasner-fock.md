[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# From the genuine finite 4D gravitational Hessian to polarized Gowdy Fock propagation

**What is compared.** Quantize the *quadratic gravitational action* for the
+ waves about the all-original-edge compact curved Kasner Regge backgrounds
of continuum-regge-kasner-{graviton,wave-stability}.md, not a scalar-probe
lattice action. All four directions are refined at the same order; take
n odd, include all nonzero longitudinal lattice modes and choose a uniform
strict CFL margin. On any fixed compact positive proper-time interval,
with the endpoint Gaussian variables specified below, the Bogoliubov
antilinear parts converge in Hilbert–Schmidt norm to the standard
unitary polarized Gowdy evolution, and the quantum implementers converge
strongly up to a common phase. This includes the balanced ±k pair sector.
This is Gaussian quantization of an actual length-Regge Hessian, not a
derivation from the nonlinear EPRL spin sum, a quantum continuum
limit through the Kasner singularity, or a finite-volume Dirac rigging
map. The endpoint choice matters and an explicit wrong choice fails.

Continuum reference: [Corichi, Cortez & Mena Marugán, gr-qc/0603006](https://arxiv.org/abs/gr-qc/0603006),
and the project's canonical-gowdy-physical-fock.md. For unit x-period
we use k=2πm and conformal time η=3T^(4/3)/4: dη=dT/X, S²=4η/3.
Then ξ=Sψ satisfies ξ_ηη+(k²+1/(4η²))ξ=0. A common constant canonical
normalization of all coordinates and momenta for 8πG and torus area
is absorbed on both sides. The homogeneous zero mode is excluded.

## Real finite oscillator and its matching prescription

The predecessor's exact finite, phase-rotated Fourier row is
 p'=p−b u,        u'=u+p'/α,             b=λ β,  λ=4 sin²(πm/n).
Here u=f/s for the exact marked-metric homogeneous Jacobi s, p is the
incoming discrete symplectic momentum per site (n p is its physical
continuum normalization), and α,β>0 are the actual tilt-corrected
Regge coefficients at that layer and that q. Moving diagonal endpoint
terms in the rotated time action to the onsite potential just chooses
the corresponding explicit boundary canonical shift. It is O(n⁻²λ)
per site. The removed spatial Fourier phases are odd in q and act on
the one-particle modes by opposite unitary phases; they do not squeeze
the real fields and tend to zero on each fixed mode. They can be
restored at either boundary. Extend the branch slightly on both sides
if endpoint coefficients need a neighboring slab.

Freeze that layer and use its positive symplectic oscillator:
 Z=sqrt(α b−b²/4),     z=sqrt(Z/2)u+i(p−bu/2)/sqrt(2Z).
The physical impedance is nZ. Its free step is z'=exp(−iθ)z with
cosθ=1−b/(2α), sinθ=Z/α>0. This basis is fixed by the quadratic invariant
of the physical finite Hessian, not by replacing the true lattice
frequency with the continuum one. In the normalized physical variables
write the same formula with Z→nZ,p→np and b→nb (equivalently multiply
z by sqrt(n)). For fixed m the limit centered momentum is S² u_η,
and nZ→S² |k|. Finally apply at each **endpoint** the canonical shear
of physical centered momentum by +D u, with D=s ds/dη determined by a
centered chord of the real homogeneous gravitational tangent s; D is
uniformly bounded and tends to S S_η. This ensures that fixed modes use
the preferred ξ,π=ξ_η, not π−(S_η/S)ξ. For high modes the shear adds
at most C/(n√λ) in the Bogoliubov off-diagonal entry. It changes the
identification at the endpoints, not any interior equation.

## Why there is no hidden ultraviolet pair cloud

Put d=1/n. From the true compact-tube coefficients of the previous
note, α,β lie in compact positive intervals, first forward differences
are O(d), and second ones O(d²), uniformly over q. For the leading
coefficients this follows from h_new=h+h²F(phase,h) with smooth bounded
F and the smooth midpoint phase recursion; thus Δ²h=O(d³) and the
rescaled lapse nh has bounded discrete derivatives of the stated
orders. The O(d²) angular and marked-tangent corrections need not be
differentiated: even arbitrary such bounded corrections preserve both
bounds (also β(q) after dividing the exact time-diagonal term by λ).
The strict CFL margin gives |e^(2iθ)−1|≥c√λ,
|Δθ|≤Cd√λ, and Z≍√λ.

The change of frozen oscillator basis across consecutive levels is
a symplectic Bogoliubov matrix with off-diagonal entry ρ=O(d)
and |Δρ|≤Cd²: its entries use only sqrt(Z_next/Z), its inverse,
and (b_next−b)/sqrt(Z_next Z). The diagonal modulus is 1+O(d²)
by symplecticity. Its phase can be absorbed into θ; this phase
is O(d√λ) (its imaginary part comes from the centered-momentum
shift) and consecutive differences O(d²); hence the gap from both
resonances 0,π is still ≥c√λ on all fine meshes. In the fast-phase
interaction representation amplitudes remain bounded by (1+Cd)^(C/d)
and have adjacent differences O(d). The accumulated antilinear
amplitude therefore reduces, up to O(d), to sums Σ f_j exp(2iΦ_j)
with |f_j|≤Cd, |Δf_j|≤Cd², and Φ_(j+1)−Φ_j=θ_j including the small
diagonal phase. This holds for the actual coupled alpha/beta
recursion, since its slowly varying amplitudes can be included in f_j.

Summation by parts uses e^(2iΦ_j)=Δ[e^(2iΦ_j)]/(e^(2iθ_j)−1).
Boundary terms cost O(d/√λ); variation of f costs the same. Variation
of the reciprocal denominator costs at most
 C(d/√λ+d²/λ) in the complete sum; the last term is ≤C d/√λ for
1≤|m|≤n/2 using n√λ≥4|m|. Including initial and final momentum shears,
the exact antilinear term obeys the uniform bound
             |B_(m,n)| ≤ C/(1+|m|).
This estimate concerns a complete finite physical time interval,
not the unhelpful sum of absolute values of the local squeezes.
It yields a uniform mean-particle tail Σ_|m|>M |B_(m,n)|²≤C/M.
It does not bound the energy-weighted sum by itself.

For every fixed m the genuine classical symplectic propagator in
these same physical variables converges by the prior compact-time
amplitude/momentum proof, and the matched endpoint structures tend to
the ξ massless ones. Extend finite-n propagators by the identity on
omitted Fock oscillators (irrelevant to any eventual fixed m). Dominated
convergence gives Hilbert–Schmidt B_(m,n)→B_m; the linear blocks are
uniformly bounded and converge strongly on the one-particle space.
The diagonal two-mode squeezed vacuum products thus converge in Fock
norm after choosing the vacuum overlap real positive (uniform small
tails and finite-sector convergence). The intertwining of Weyl
operators and their strong continuity extend this to a dense family
and hence strong convergence of the implementing unitaries at each
time pair. Spatial translation symmetry creates only m,−m pairs;
on odd grids this action leaves the integer zero-total-momentum sector
invariant. The exact finite spatial symmetry is cyclic; equality of
an entire discrete Dirac constraint with this continuum constraint is
not asserted.

## Matched versus naive ultraviolet vacua, checked on an actual geometry

In the original *flat* 4D vacuum rectangular solution S=X=1 all
nonlinear angular remainders have zero quadratic part. Thus the
rectangle wave update is the exact full independent-edge + Hessian,
even for nonuniform central times. At fixed c=n h<1, its true
centered impedance divided by the commonly inserted spatial lattice
frequency 2n|sin(q/2)| is r=sqrt(1−c² sin²(q/2)). Merely ignoring
this extra factor at a slice creates (r+1/r−2)/4 particles per
mode in the relative vacuum comparison, bounded below on any fixed
positive-density cutoff band. For c=3/5 at the Nyquist edge r=4/5
and the mismatch is exactly 1/80 per oscillator. Total mismatch
grows linearly in n. **These are not particles created by flat
spacetime**; the warning is about choosing an inequivalent
identification of refining equal-time boundary data.

continuum-regge-kasner-fock.py checks the actual flat, smoothly
varying-clock Hessian for all nonzero modes at n=63,127,255. Matched
finite-time pair counts decrease from 5.73e−9 to 7.28e−11, while the
separate static naive equal-time mismatch is 0.273, 0.551, 1.106.
These floating controls do not substitute for the uniform analytic bound.
Stock Lean 4.37.1 ReggeKasnerFock, compiled source
861634b45bf613bd0c01f515237bd458fd752b586cd2d0bdbb3627dc039cd1d1,
checks the exact frozen symplectic angle/impedance and the rational
Nyquist witness. The scattering estimate and Fock convergence are
analytic project proofs, not kernel-checked as complete theorems.
