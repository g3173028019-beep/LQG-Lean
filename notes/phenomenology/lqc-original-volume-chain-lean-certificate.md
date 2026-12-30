[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Direct Lean proof of the arbitrary-length original complex volume-chain estimate

The analytic [proof excluding a zero atom](lqc-negative-exponential-no-zero-point-spectrum.md) used a weighted Poincaré estimate with an anchor chosen in the moving high-volume potential band. These two Lean modules now verify the whole finite-complex-array and arbitrary-window argument, not just a one-link algebraic example. Both use only core Lean/Std, and the proofs are generic in an ordered commutative coefficient ring.

* `LQCExponentialVolumeLinkHardy.lean`: for links with positive resistance s_i, reciprocal conductance w_i and two-component jumps Δ_i, the full identity for **any finite list** is
  (Σ s_i)(Σw_i||Δ_i||²)−||ΣΔ_i||²=Σ_{i<j}s_i s_j||w_jΔ_j−w_iΔ_i||².
  The right side is proved nonnegative by induction. The physical neighboring complex scalar values telescope exactly on n,…,n+m. No neighboring links are omitted and unequal weights are allowed.
* `LQCExponentialOriginalGapWindow.lean`: for arbitrary nonnegative site masses b_i, it proves
  Σ_{i=n}^{n+m−1}b_i||u_i||²≤2(Σb_i)[||u_{n+m}||²+(Σs_i)(Σw_i||u_{i+1}−u_i||²)].
  It also proves existence of an actual site attaining at most the weighted average in **every nonempty outer band**. Thus the proof does not assume u_1=0 or prescribe data at a fictitious endpoint.

In the original source n=|ν|/(4λ)≥1, w_i=i+1/2, s_i=1/w_i, b_i=1/i, and the two real components are exactly the real and imaginary parts of the original orientation-even geometric amplitude. The common 12πG multiplier in Θ is outside the normalized link form. The infinite difference-operator spectral problem is not replaced by a finite spectrum: these exact finite estimates apply to every compact support before passing by density and are the local chain step of the original Hilbert-space proof. Neither the full weak PDE nor the proof of sharp-window rigging is claimed to have been ported to finite algebra by this addition.
