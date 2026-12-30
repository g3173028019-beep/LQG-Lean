[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Rotating isolated horizons: which physical ensemble was checked?

These conclusions are NOT interchangeable. Each note specifies its
source model, normalization/physical area, restricted sector, analytic
material and accompanying stock Lean receipt. There was no full build.

* **Positive, integrable real γ.** Ordered puncture colours in SU(2)_k
  with quantum area u√[a(a+2)], endpoint c=2J≤k, nonarea marked
  representation and no extra factor c+1. Extensive-spin exponent
  and strict rotation loss: [rate](horizon-exact-rotating-rate.md),
  kernel d62e796f277d. Actual shell prefactor with both walls:
  [polarized](horizon-rotating-shell-prefactor.md), 97ebacf79d6b;
  [diffusive or stationary](horizon-neutral-diffusion-shell.md),
  e2b4ef0297c6; [slow and finite level](horizon-slow-level-shell.md).
  [Finite puncture readouts](horizon-physical-puncture-law.md),
  a966e4729084. [Capacity and exact cumulative staircase](horizon-capacity-front.md),
  ae10cc1dcd79. The colour capacity is **not classical Kerr extremality**;
  no choice of modulo charge outside this integrable sector is implied.
* **Complex self-dual continuation in arXiv:1607.02380v1.** Its
  large-level contour is generally a signed or imaginary number, not the
  positive degeneracy above. [Exact residue, genuine zero sequences](horizon-selfdual-residue-zeros.md),
  fd188243f951 verifies the all-n puncture numerator and n=7 sign reversal.
  [Exact fixed-colour generating function, no-factorial canonical test](horizon-selfdual-exact-ensemble.md),
  808580ccf495 proves every static coefficient's dephased positivity.
  For the explicitly specified odd-n ds ensemble its unaveraged
  summability abscissa exceeds π at J=0,1; this is not the paper's
  simplified partition function or a universal Hawking temperature.
  [True area density with Gibbs weight](horizon-selfdual-area-with-statistics.md)
  instead has leading πQ, subleading √(2zQ), n∼√(zQ/2), and resolved
  spin sinc response at J∼√Q. These statistical limits are analytic.

Still open here: the full boundary-field constraints, positivity from a
physical Hilbert space at complex γ, extensive-spin canonical density
for a physically selected measure, every modulo assignment outside
c≤k, full nonperturbative black-hole dynamics and evaporation.

**Update to the extensive-spin gap above:** the specified positive
one-colour absolute-residue, ds, Gibbs prescription is now solved for
every *strictly* subextremal macroscopic spin:
[horizon-extensive-selfdual-area.md](horizon-extensive-selfdual-area.md),
kernel 33a3e9e33e29 for pre-cancellation coefficient identity and the
actual four-puncture phase gap. The full signed sum, which need not be
positive, and derivation of the physical measure remain open.
* **Many independently coloured punctures**, in the explicit product-ds
  positive Gibbs ensemble: [actual source contour and rotating shell](horizon-selfdual-many-colours.md).
  Its leading area entropy survives at every fixed interior spin
  fraction, but the first correction and typical n scale as Q^(2/3),
  rather than the single-common-colour Q^(1/2). Scaled colours are
  exponential, without a macroscopic condensate. 8b2ad9941c29 verifies
  the arbitrary-word true-area correction and physical radial Jacobian.
  [The genuine, non-absolute signed angular response](horizon-many-colour-signed-spin.md)
  is a sinc function at J∼Q^(1/3) (not the one-colour √Q), from a
  positive reference saddle uniform in *all* colour shapes. For
  fixed J the leading normalized sign-sensitive correction is
  (2/3)J(J+1)(z/2)^(2/3)Q^(−2/3). Extensive signed sum still open.
* [Thermal true-area correction](horizon-thermal-true-area.md): original many-colour J=0 positive sector; fixed-window entropy through Q^(1/3)log Q and Q^(1/3), with actual incomplete Bessel reduction and joint continuous/lattice local limit. Replacing √(1+s²) by s removes the Q^(1/3)log Q term. Kernel mass-shell/transfer algebra a13d70ad4d97, thermodynamic calculation analytic.
* [Measured bulk Gauss charge of a neutral horizon, not just its endpoint](horizon-bulk-cut.md): Maxwell distribution for a genuine fixed fractional-area cut; joint finite cuts have the positive excursion heat bridge including a CS wall. Ordinary singlet fusion-basis entropy mean = ½log(κA t(1−t))+1−(EulerGamma+log2)/2+o(1), variance π²/8−1. Exact minimum CS level L* gives the maximal coupled-flux law pathwise; native arbitrary-word channel gluing and true level 44f9e40fdaac.
* [True all-word mixed horizon and shared-frame distinction](horizon-mixed-cut.md): exactly E_N=log E(h+1), E_D=E log(h+1) under extended ordinary SU(2) local operations; the two asymptotic constants differ. A single independently gauge-twirled edge is separable; m identical edges under one collective averaging lose only log(m h(h+2)/3)+O(1), not their extensive entanglement. Native full partial transpose and dimension check a55ae201aea9.
* [Two separated measured regions of the neutral horizon](horizon-separated-readout.md): with macroscopic bath and measured word, mutual information tends (3/2)log[(1−r)(1−s)/(1−r−s)]. Local spin plus actual coherent-orientation POVMs attain its full limit as a jointly Gaussian three-vector closure, not just an analogous entropy formula. Arbitrary bounded-colour words and stated Lindeberg extension; not the complementary half-log or unconditional colour mixture. Native finite magnetic trace/beta moments a1c8c062fa90.
* [No shared frame between two separated regions](horizon-relative-frame.md): independent twirling keeps exactly finite classical total-spin magnitude information. Losing relative orientation reduces weak signal from (3/2)q² to q⁴/2; near complementary Gaussian shares keep only one of three half-logarithms. Whole Haar character/radial-law proof analytic, finite normalization/coefficient e43ed3d0fea4.
* [Exact finite horizon separability threshold](horizon-finite-bath-threshold.md): for a uniform all-qubit neutral SU(2) horizon, retained nonempty A|B is separable iff at least half the punctures are discarded, otherwise NPT; explicit positive product-twirl mixture vs an exact true Casimir witness. At fixed macroscopic fraction below half the total negativity is nevertheless exponentially small with explicit rate; 2+2+2 gives log(6/5). Finite binomial+positive mixture+parity native 20014addd006.
* [Full conditional transpose and actual square-root entanglement crossover](horizon-complete-bath-negativity.md): exp E_N = E max(1,(h+k+2)/(p+2)) exactly; the negative and zero total-spin sectors have a closed factorial decomposition. Tracing p~√N gives a Maxwell–erf law and leaves finite nonzero entanglement, while exact separability still waits until half the horizon. Native full signed/absolute sums 3ddf0dbbe693.
* [Actual many-colour separable reconstruction](horizon-physical-coherent-recovery.md): the local coherent measurement/repreparation channel is within O(V^−1/2) of the true reduced singlet in both ordinary AND partially transposed trace norm, so its distillable entanglement vanishes with any qualifying macroscopic bath despite nonzero readable mutual information. An independent finite angular-capacity deficit gives a quantitative NPT witness for arbitrary bath representations; no converse claimed. True output noise 4df26ac658eb.
* Native exact source-recoupling supplement 1387c5b9b1f3: constructs and proves by two-index telescoping the whole terminating signed CG/₃F₂ sum for **every** admissible spin and angular sector in [the finite-bath spectrum](horizon-complete-bath-negativity.md), removing the special-function summation as an external dependency.
* [An actual higher-colour counterexample to a naive area threshold](horizon-coloured-capacity-counterexample.md): retain spins 3/2+3/2, discard three spin-1, hence >half area/punctures and equal capacity, yet E_N=log(73/70). An arbitrary many-puncture bounded-colour family stays genuinely NPT at every finite size; all-integer-word signed angular Casimir and complete example native 726cd8cef773. A finite arbitrary-colour evaluator accompanies the proof.
