[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A nonzero uncut Wilson-to-Wilson volume measurement with exact moment threshold 90

This is a separate positive test of *actual* EPRL dynamics, not a conjectured nonzero coefficient for the six-edge curved Regge packet. Select the previously verified 24-four-cell Lorentzian band at h=0, put an ordinary half-spin Wilson loop around the same valence-q vertex x on both outside slices (q=4 or 6), and sew all the ordinary internal labels. Keep γ any fixed finite real number. We obtain a nonzero finite normalized positive functional on the commuting spectral readouts of the actual q interior side-tetra volumes. It has unbounded support: all q readings agree, its p-th moment is finite exactly for 0≤p<90, and the endpoint diverges. This is not the power 13 of the previously measured outgoing *area* of the vacuum, not a generally positive EPRL path measure, and not a universal volume spectrum.

## Why the observable and the probability law are physical on this channel

The zero labels off the measured loop force the 13 longitudinal spins off x to be a common j; write k for the one at x. With i the normalized junction intertwiner, the q side tetra around the loop all carry (1/2,1/2,j,k). The other 24−q four-cells each give the positive uncut true triangle Uⱼ. The explicitly reflected true theta cell in two-four-wilson-transfer.md is a positive Gram matrix G_(j,k) on that same physical four-leg invariant; the ordered ring has no permutation of the four strand roles. The actual positive sector weight (common boundary normalizations cancel) is
 
   w_(j,k) = dⱼ¹³ dₖ Uⱼ^(24−q) Tr[G_(j,k)^q],       W=Σ_(j,k)w_(j,k)>0.
 
All nonzero vertex integrations and all interior sums have been retained. The two outer half spins couple to cut spin 0 or 1. If k=j>0 both cuts occur; for k=j±1 only 1 occurs; if j=k=0 only 0 occurs. All other k are forbidden. In a one-cut invariant the signed triple grasp Q vanishes. On the two-cut space the exact physical Jacobi formula gives a purely off-diagonal grasp with magnitude α=√[j(j+1)]/2: the numerator of the squared 4Q bond at s=1 is 3[(2j+1)²−1] and its denominator is 3. Thus V=√|Q| equals the scalar
 
   v_(j,k) = [j(j+1)]^(1/4)/√2   for j=k>0;     otherwise 0.
 
This exact operator is independent of the unresolved choice of junction intertwiner. Inserting arbitrary bounded real spectral functions f₁(V),…,f_q(V) at distinct ring tetra therefore gives normalized matrix element Σ w_(j,k)∏ fᵢ(v_(j,k))/W. It is a positive probability functional on this specified observable algebra, not a Born interpretation of unrelated boundary amplitudes. A positive volume reading fixes j=k and all 13 complementary longitudinal labels. Distinct tetra on the ring have identical readings with probability one. The law is nonconstant: the nonzero vacuum-cycle return j=k=0 gives weight at zero, and the diagonal j=k>0 has positive support as proved below. Covariance on any two ring tetra equals the strictly positive finite variance of the same volume.

## A true noncompact large-j lower bound for the volume-carrying blocks

The cut-free high-spin triangle result gives Uⱼ of order dⱼ^(−5/2) at fixed real γ, with a strictly positive leading coefficient (nonmelonic-vacuum-cycle-law.md). The old theta matrix upper bound at b=s=1/2 and k=j gives ∥G_(j,j)∥≤Cγ dⱼ^(−5/2)(1+log dⱼ)³. One must still prove a *matching lower power* in the actual diagonal k=j sectors: positivity at each j alone does not give a power-law volume distribution.

Fix the midpoint of the two-link high-j strand at o by the true Lorentz gauge symmetry; do NOT instead differentiate a moving large-spin leg. The other two middle normals y,z now belong to the two fixed half-spins. Test the positive Gram on the physical unit product of the singlet in (1/2,1/2) and the singlet in (j,j). In its defining carrier-space norm square, project the uncontracted direct k=j leg with E_o^j and that same product of singlets; this is a unit test. The resulting scalar at y,z is
 
   Fⱼ(y,z) = ∫_(H³) Hⱼ(x) L(y,z;x) dx,
   Hⱼ(x) = ∥Tⱼ(o,x)∥²_HS / dⱼ ≥ 0.
 
Here L is the normalized actual invariant trace pairing of the two half-spin transfers from the same integration point x to y,z. In particular L(o,o;x)=∥T_(1/2)(o,x)∥²_HS/2≥0. This uses the normalized cups and the Weyl-real minimal-K Gram from the previous one-face audit; no arbitrary signed high-spin matrix element has been replaced by its absolute value. The projection separates because of the exact product of singlets at these two junctions.

To see dⱼFⱼ(o,o) stays bounded below, take a fixed small radial annulus where the half-spin transfer is bounded below. A highest-weight entry of the actual spin-j compressed single boost, n=2j, can be written (up to conjugate convention)
 
   tₙ(r)=(n+1)e^(nr/2) ∫₀¹ uⁿ [eʳu+e^(−r)(1−u)]^(−1−(1+iγ)n/2) du .
   
This follows directly from the normalized Hopf minimal-K embedding, in which u is the uniform squared absolute first spinor coordinate. Set u=1−v/n and a=1−e^(−2r). After removing the overall factor exp(−iγnr/2) the integral tends to e^(−r)/[1−(1+iγ)a/2]=1/[cosh r−iγ sinh r]. On bounded r the modulus of the rescaled integrand is bounded by C e^(−v/2) because (1−v/n)/√(1−av/n)≤√(1−v/n). It is identically zero for v>n. The limiting absolute square is positive on the annulus; ∥Tⱼ∥²_HS bounds this one magnetic entry from above, and radial angular covariance gives the desired lower integral. For each finite j not covered by the asymptotic, continuity of Tⱼ at r=0 gives Fⱼ(o,o)>0.

The inequality persists on fixed-radius balls for both remaining normals, independently of j. In compact canonical boost charts the two half-spin carrier maps are Lipschitz in operator norm (finite set of smooth K-type vectors at fixed γ), so changing one low-spin transfer costs at most Cγ dist(y,o) or Cγ dist(z,o). The unchanged partner contributes ≤Cφ(r), since φ from nearby centers is bounded by a fixed multiple of φ about o. The previously audited bound sinh²r ∥Tⱼ(o,x)∥²_HS≤C(1+r)² yields ∫Hⱼ(x)φ(r) dx≤C/dⱼ, including r=0 by unitarity. Altogether
 
   |Fⱼ(y,z)−Fⱼ(o,o)| ≤ Cγ [dist(y,o)+dist(z,o)] / dⱼ .
 
Hence |Fⱼ(y,z)|≥cγ/dⱼ on an actual open product of balls of size independent of j. In the full theta Gram the three midpoint spherical factors are bounded below on these balls. The external normalizing factor is (d_(1/2) d_(1/2) dⱼ)^(−1/2); integrating the norm square and the actual d³y d³z gives ∥G_(j,j)∥≥cγ dⱼ^(−5/2). The balls restrict only the *outer nonnegative Gram norm*, not the signed x-integral inside it; that x-integral was controlled on all H³. Thus the result is not a finite-rapidity surrogate.

## Summing over ALL unmeasured internal sectors

For the diagonal positive-volume level j, dⱼ¹³dₖ=dⱼ¹⁴. The 24−q uncut pure triangle factors contribute dⱼ^(−5(24−q)/2), and the q theta factors supply dⱼ^(−5q/2) with at most 3q logarithms upstairs; the physical theta dimension is only two. Consequently, for large j,
 
   cγ dⱼ^(−46) ≤ w_(j,j) ≤ Cγ dⱼ^(−46)(1+log dⱼ)^(3q).
 
There is no cancellation from k≠j: those sectors all have volume exactly zero and nonnegative weights. Since the level v_(j,j) is asymptotic to √(j/2), summing all j with v_(j,j)>v gives cγ v^(−90) ≤ Pr(V>v) ≤ Cγ v^(−90)(1+log v)^(3q). Equivalently the moment series at exponent p has power j^(p/2−46); p=90 already diverges harmonically from the actual diagonal sectors. This proves a cutoff-free nonzero volume readout in a genuinely dynamical, if specialized, boundary matrix element. A universal bulk volume distribution or an arbitrary physical state's volume probability does not follow; no conclusion about the general curved packet's remaining signed amplitude is inferred.

UncutWilsonVolumeLaw.lean checks the SU(2) cut/parity cases, two-channel squared readout, cleared Casimir factor and exponent arithmetic. The above Gram comparison, noncompact carrier integrals, spectrum of the normalized positive observable functional and its moment law are analytic proof candidates, not fully kernel-checked.
