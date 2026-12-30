[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Bounded renormalized bulk pressure and a proved signed mesoscopic window

Same original Han real signed ensemble, seven boosts/site and genuine
compact links, same band, q=|eta|>0. This improves the −15 logarithmic
coefficient: there are constants c,C>0 independent of box and UV cutoff
(after a fixed threshold) with

   Z_m(B)^(1/V) ≥ c m^(−15)                   [all even boxes],
   Z_abs,m(B)^(1/V) ≤ C m^(−15+9/(2Lmax))   [same as before].

Thus for physical boxes and at the thermodynamic limit
  log Z_m(B)/V = −15 log m+O(1), p_m=−15 log m+O(1).
This is boundedness of the NEXT intensive term, not existence or a
chosen value of that finite term. It has consequences for the
original signed local measures and actual two-box readout below.

## Uniform sign seed; not an exchange of previous fixed-seed limits

For each physical face set Γ_p=d([U_p],1)^2+Σ_{v∈p}min(D_v,1)^2 as
in the center heat-bath proof. There is a fixed δ=δ(t,gamma)>0 and
an m threshold such that whenever every Γ_p<δ on an even torus,
the whole true integrand has positive sign. From the uniform
centered-row estimate the signed signs of the faces are the appropriate
power of sign(chi_m) whenever their compact measured center is
negative, and + otherwise. The center bits form a closed 2-cochain:
on every cube the ordered conjugated product of its six compact
plaquette matrices is 1; if all six are uniformly close to their
chosen centers their product cannot be −I. This uses only a fixed
six-face neighborhood tolerance. On a periodic even torus, each
fixed ij-plane flux mod 2 is independent of transverse translation
by cube closure and cancellation of the slab boundary sides.
There are an even number of parallel planes, so the TOTAL number of
negative ij-faces is even for each orientation separately, including
nontrivial torus flux sectors. Thus sign(chi_m)^N_neg=+1 on this
whole good set. No positive marginal assumption is used.

The absolute integral on the union of bad faces is bounded by

  6V C^V m^[−15V+(9/2)V/Lmax] exp(−a m)       (a>0 depends on δ).

Indeed reserve fixed fractions of each original angular and radial
envelope for the pivot/small-boost Haar bound. The remaining
fractions pay exp(−a m) when one given Γ_p≥δ: either some D_v is
bounded below or some compact-projective face defect is, and the
latter is bounded by C(1−|τ_p|+Σ min(D_v,1)^2). Summing **absolute
integrals here**, not a signed union bound, is legitimate.

On ANY box the positive tree-gauge small ball of the actual Haar
variables has absolute mass ≥ c₀^V m^(−15V−3/2). The constant c₀>0
is independent of box: every face depends on at most four site
corners and four compact edges, and the gauge-fixed tree links are
exactly 1. Keeping all other 3V+1 compact chords and 7V boosts
inside fixed c/sqrt(m) balls gives Q_p≤C c²/m irrespective of the
tree path lengths. The original row thus gives F_p≥c₁>0 (the unique
plus-center pocket); each Cartesian Haar ball has volume ≥c₂ m^{-3/2}.
This is the same true Haar pocket as continuum-han-log-pressure.md,
now noting its per-site constants do not deteriorate with side.

Comparing the preceding two bounds, the log ratio of bad absolute
mass to pocket is at most
 −a m + C' V + (9/2)(V/Lmax)log m + O(log m+log V).
Since Lmax≥V^(1/4), for some fixed κ>0 depending on t,gamma, this
is ≤−am/2 uniformly on ALL even boxes V≤κm, eventually. Consequently
on such boxes:
 Z_m≥(1−O(exp(−am/2))) c₀^V m^(−15V−3/2);
 the total variation DISTANCE between the normalized full signed
 and absolute configuration laws is O(exp(−am/2)).
For the last estimate split into positive/negative mass, or use
||(signed/Z)−(|signed|/Z_abs)||_TV≤2(Z_abs−Z)/Z.
In particular on closed even mesoscopic boxes with all periods tending
to infinity but V≤κm, the full original SIGNED SU(2) link/boost
microscopic law has the same unique low-temperature center-gas/Haar
limit as |W|. This window does not contain a fixed physical box.

Now choose an even cubic *growing* seed with
log m+1 ≤ L ≤ log m+4. Its V=L^4 is allowed in this sign estimate.
Apply the actual four Hermitian clock replacements as in the earlier
log-pressure derivation; their uniform nuclear bound C^S is independent
of m and all transverse sizes. Each old clock length is L; replacing
all four introduces power [L/(L−1)]^4≤16 and constant loss bounded
by an absolute power of C. The seed exponent coefficient
E_L=(15+3/(2L^4))[L/(L−1)]^4 satisfies (E_L−15)(L−1)≤227.
Thus m^{−(E_L−15)}≥exp(−227), a FIXED positive number. This proves
the claimed O(1) log-density floor for all EVEN target periods, in
particular exponentially large physical ones. Constants may be far
from the true finite bulk counterterm and are not numerically
effective for a modest Casimir cutoff.

## Consequences on actual fixed physical boxes

* For a cut, (1/S)log(||T||_1/ρ) ≤ C + (9/(2K))log m, where K is
  the largest transverse period. On fixed physical boxes and larger
  comparisons, K≫log m. Four telescoping cuts bound
  0≤log Z−Vp_m ≤ C V Σ_i 1/L_i and
  0≤−log R(2B) ≤ C' V Σ_i 1/L_i.
  The term multiplying the boundary area is now bounded, not
  o(log m) or o(m). This is still not a finite O(1) bound on −log R
  itself and does not prove noncollapse of the physical double ratio.
* On every FIXED lattice patch, normalized signed total variation has
  a uniform finite bound C_B independent of m. Use the same true OS
  chessboard replication (V/M≤16|B|) and the absolute pivot upper
  divided by the new lower; the geometric ratio per site is bounded
  once Lmax≫log m. With a specified mark retain the angular/radial
  exponent: local tails ≤C_B exp(−a m w_p),
  ≤C_B exp(−a m min(D_v,1)^2), respectively. Layer-cake on the
  positive TOTAL VARIATION, after taking the local signed pushforward,
  yields O_B(m^{-a}) moments for real trace loss^a, and O_B(m^{-a/2})
  for truncated diameter^a. The compact plaquette gap moments improve
  likewise. Signed bounded α-Hölder projective/gauge test errors are
  now O(m^{-α/2}); signed center heat-bath/calibrated-detector errors
  are O(m^{-1}), without epsilon. Uniform TV plus tight concentration
  near the origins also extend the unique projected-link/boost limit
  to EVERY bounded continuous local test by uniform approximation
  on compact neighborhoods. For signed full SU(2), relative compactness
  holds for local signed marginals; there is no assertion of positivity
  or uniform TV independent of patch size. The absolute Jensen bound
  on E_abs[Γ]/V improves to O(1/m) on the same physical boxes.
* An actual positive center detector in signed W/Z is therefore
  strictly nonzero asymptotically, with O(1/m) error independent of
  the exponentially large torus. Finite absolute-law weak uniqueness
  and the V≤κm whole-signed-law window above remain distinct.

Core HanMesoscopicSignBridge (ec9e9c27) checks transverse parity,
signed/absolute normalization and log-clock loss inequalities, joining
the existing actual cocycle/spectral statements; changing-volume
Haar bounds and the measure/pressure join are analytic, not full
kernel verification.
