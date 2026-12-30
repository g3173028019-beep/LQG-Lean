[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A restriction removable from the actual physical-box double ratio

This addresses the ORIGINAL, pressure-free R(2C), not a proxy with
absolute Boltzmann weights. It does not (yet) give the value of this
ratio or prove it noncollapsing. This is an analytic result narrowed
to a defined set of genuine microscopic configurations, with independent
Lean checks below. Use the same Han cap, couplings, seven noncompact
frames, signed integral and normalized fundamental row as
continuum-han-local-os.md. Real γ fixed, λ=t³/4, t in the previously
controlled band, η(t)≠0 and A=3m+1.

**Result.** Tile each even four-torus by disjoint cells of 4⁴ lattice
sites, all periods multiples of 8. A block has exactly
6·3²·4²=864 elementary squares with all four sites inside. Mark a
square when its genuine compressed fundamental row has modulus ≤c,
where 0≤c≤50/51. Exclude any configuration having a block with 544
or more marked squares. Let Z̄(C) denote the resulting signed original
integral and Z(C) the unrestricted one. On the actual fixed-physical-size
scaling log L_i/m→3π²/11, along any compatible lattice roundings,

    Z̄(C)/Z(C) → 1,     Z̄(2C)/Z(2C) → 1,
    [Z̄(2C)/Z̄(C)^16] / [Z(2C)/Z(C)^16] → 1.

Thus hard deletion over the ENTIRE exponentially growing box has
vanishing relative error in the pressure-free double ratio. In fact
|log[Z̄(C)/Z(C)]| is exponentially small in m on this scaling.
In particular the signed amplitude of the union of these dense
defect clusters tends to zero relative to Z; we have not applied a
union bound for a signed law. Nothing analogous for a single bad
plaquette anywhere in the box follows by this rate. No interpretation
of 544 as a physical transition, minimal cluster, or optimal exponent.

### Proof, including the sign and the hard limit

Use fixed tile size b, with an even number of tiles per axis. Let D_i∈[0,1]
be an identical real, reflection-compatible tile veto, supported on at
least J distinct internal marked plaquettes. Initially use a continuous
mask invariant under block face permutations. For any u∈[0,1] define

    Z_u = ∫ W ∏_i(1−u D_i),    Z_0=Z>0,

where W is ORIGINAL signed amplitude with exact Haar measure. This is a
finite polynomial and Z_1 imposes the veto. Every cut used in the block
replication is a pair of block boundary seams; the block masks on the
two halves match by reflection. Thus their product is g·θg with bounded
g on a half, and the true positive OS form is still positive after
multiplication by the masks. In particular the normalized OS inequality
for a distinguished real block insertion applies wherever Z_u>0. This
does not require W∏(1−uD_i) to be pointwise nonnegative. The sharp sign
control below *proves* that Z_u remains strictly positive: this is not
assumed all the way to u=1.

Differentiate at u<1. The j-th logarithmic derivative term is the
normalized expectation under the modified law of D_j/(1−uD_j).
Replicate the distinguished patch as in continuum-han-local-os.md.
Write N=V/|B| for the total number of blocks and M for the number of
disjoint replicated blocks, so M≤N≤16M and every cut has an empty
opposite half. The apparent denominator blowup at u→1 must NOT be
estimated by its sup norm. After reflection each copy has the
matching local penalty factor in W_u; these M denominators cancel
EXACTLY against the M factors. All N−M remaining factors are ≤1 in
absolute value. The disseminated numerator is supported on JM marked
faces. With q=max(c,50/51), K=2 momentBound and microscopic one-site
envelope C, the genuine marked-integrand bound implies

   |I_u(D_j/(1−uD_j))|^M  ≤ (K q^m)^(J M) C^V / Z_u.

Choose a common M for all distinguished blocks (translation by block
lengths). Summing the ABSOLUTE bounds only for the derivative terms,
not for probabilities, gives
|Z_u'| ≤ N (Kq^m)^J C^(V/M) Z_u^(1−1/M).
Therefore the positive-root function Y(u)=(Z_u/Z_0)^(1/M) satisfies

    |Y'(u)| ≤ (N/M)(Kq^m)^J (C^V/Z_0)^(1/M) =: e_m .

On the undeformed model the original signed bulk bound is
|log Z_0|≤ε m V uniformly over even boxes, eventually for every ε>0.
Since V/M≤16|B|, for any r in (q,1) there is m₀ independent of all
compatible periods such that e_m ≤ r^(Jm). For m≥m₀ with e_m<1,
|Y(u)−1|≤u e_m until a first zero of Z_u: there can be no such zero by
continuity. This extends to u=1. In particular
|log(Z_1/Z_0)| ≤ M e_m/(1−e_m), with M at most V/|B|.
This also supplies an O(r^(Jm)) rate for the per-site pressure change
uniformly in the lattice, without positing a thermodynamic limit
for the truncated signed model.

For the discontinuous true hard event one can use the Jth smallest
of the finitely many internal |row|. Approximate its ≤c indicator
pointwise by continuous cutoffs equal to 1 up through c, 0 beyond
c+δ, choosing δ↓0 and a common slightly larger c_*<r. The same
uniform estimates hold for every smoothing. At fixed m,V bounded
convergence uses the actual integrable absolute envelope, yielding
the hard partition. The truncation is imposed simultaneously in every
block, not averaged separately in each block.

Finally log V/m→12π²/11. Since 544 log(51/50)>12π²/11, one can
choose q<r<exp(−12π²/(11·544)) if c≤50/51. Thus V r^(544m)→0
exponentially. The bound applies on both C and 2C (multiplying a
fixed length by 2 changes log V only by a constant); the displayed
double ratio follows without subtracting any fitted pressure.
The strict numeric margin holds even with π<3.142 and
log(51/50)>1/50−(1/50)²/2. Conversely the present base cannot certify
J=543 via this rate; π>3.141 and the cubic logarithm upper bound suffice.

**Verification boundary.** Core file HanTiledHardVeto 88bc2377 checks
the arbitrary-list derivative, the tilted score and exact opposite
denominator cancellation, physical count 864, and the strict rational
growth margins; HanChessboardGeometry and HanChessboardRate give the OS
packing/normalization algebra. The original tilted-Haar plus signed
integration and analytic root continuation proof above has not been
kernel-verified end to end. This establishes an actual removable
sector for Han's fixed-box relative partition. Typical weaker defects,
the remaining collective gauge/boost fluctuations, UV noncollapse
and uniqueness of the whole normalized partition remain open.
