[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact extension-dependent Green kernel and original-volume relative spectral trace

Hβ is the original densitized positive-4n mLQC-I gravity operator in the [unitary tape-to-radial chart](tr-laguerre-liouville.md), on L²(ds/s), w=π/2. In the physical comparison below use Rβ(z)=(Hβ−z)⁻¹, not (z−Hβ)⁻¹. Set z=−ν² with Re ν>0; initially z nonreal. For real negative gaps continue only where no eigenpole is hit. The true x=log s radial operator is −∂ₓ²−e²ˣ. Its limit-point solution on the left is Jν(s). On the right the physical wall requires sin(s−π/4−β)/√s, so one may choose vβ=cos(wν−β)Yν+sin(wν−β)Jν. Their x-Wronskian is 2cos(wν−β)/π. Thus the derivative jump −1 of the Green kernel gives
```
 Rβ(s,t;z) = −w Jν(s_<)[Yν(s_>)+tan(wν−β)Jν(s_>)].
 ΔR=Rf−Ri=C(ν)|Jν⟩⟨J_barν| ,
 C(ν)=−w[tan(wν−βf)−tan(wν−βi)]
     =w sin(βf−βi)/[cos(wν−βf)cos(wν−βi)] .
```
The last bra is conjugated from the conjugate-order vector, so the kernel is analytic Jν(s)Jν(t), not Jν(s)overline{Jν(t)}. Both defect vectors lie in L² since Re ν>0 (left endpoint) and the right endpoint is limit circle. In **actual volume coordinates** every (n,m) entry is C(ν)bₙ(ν)bₘ(ν), with the explicit Laguerre overlaps from the calibration. All extension dependence of a resolvent experiment is in this rank-one response; no determinant of infinite tape matrices is needed.

## Full relative trace, including the subtle threshold sign
Taking identical complex order in the Bessel Wronskian integral gives ∫Jν²ds/s=1/(2ν) by the analytic coincident-order limit; this is not the squared norm at non-real ν. Therefore
```
 Tr ΔR(z)= C(ν)/(2ν)=−∂_z log[cos(wν−βf)/cos(wν−βi)] .
```
The log derivative is single valued and the arbitrary constant branch does not matter. A pole of the final extension alone at ν=b>0 yields coefficient −2b J_b(s)J_b(t)/(z+b²): it has exactly the residue of the physical unit gravitational bound state. At z=0 the two cases are different:
* If both endpoints are nonvertical then C(ν) is bounded; the trace can have an O(1/√(−z)) threshold singularity, locally integrable in energy.
* If only βf is vertical, C(ν)=+1/ν+O(1), Tr ΔR=−1/(2z)+O(1/√(−z)). The sign is reversed if only βi is vertical. Nevertheless every fixed original tape entry has at most the *weaker* O(1/√(−z)) singularity. Neither theory has a zero eigenprojection. The half coefficient lives in the **relative trace**, not in a countable normalizable state at zero. Equal vertical endpoints give ΔR=0.

For real smooth compactly supported spectral response χ on ℝ one obtains the finite trace
```
 Tr[χ(Hf)−χ(Hi)]
  = Σ_{af>0}χ(−af²) − Σ_{ai>0}χ(−ai²)
    +(1_vert,f−1_vert,i)χ(0)/2
    − (1/(2π)) ∫₀∞ χ(k²)[Dβf(k)−Dβi(k)]dk .
```
Here the sums are over the actual negative towers, with finitely many terms in the support, and D is the positive-clock original-volume delay of [the crossing-count note](tr-scattering-threshold-count.md). To derive the sign, at z=k²+i0 the chosen branch has ν=−ik. The perturbation determinant there is the ratio of cosβ−i sinβ tanh(wk) for the two extensions. The physical future/past scattering phase ratio is this determinant divided by its complex conjugate. Hence Im Tr ΔR dE=−½(Dβf−Dβi)dk. The minus sign depends on the stated future/incoming clock convention. At a negative pole the Poisson jump of (−a²−z)⁻¹ has unit positive mass. At zero the upper/lower boundary jump of −1/(2z) has mass +½, and the remaining square-root singularity is locally integrable. One justification for passing to the operator trace: the resolvent difference is rank one with trace norm ≤2/|Im z|, so the usual almost-analytic smooth functional calculus gives trace-class χ(Hf)−χ(Hi) and permits the trace inside the integral. Collapsing the contour (or using distributional boundary values) against compactly supported χ gives the displayed identity. Individual χ(Hβ) need not be trace class. This is not a heat trace e^(−tHβ), which would be invalid for the gravitational spectrum unbounded below.

For β±=π/2±wκ with κ→0+, χ of fixed compact support near zero sees the lone newborn term +χ(−κ²); the continuum loss tends to −χ(0), not +χ(0), by the actual delta-like delay. Thus Tr[χ(H+)−χ(H−)]→0. If one compares only one side to vertical there is also the explicit half term. Smooth responses do not acquire a spurious unbalanced state, even though a sharp sign projection has a nonuniform change. This conclusion is about the true relative operator trace; the independent regulated group-average behavior depends on the scalar test and need not coincide.

**Exact finite-gap check.** From horizontal βi=0 to vertical βf=π/2, the true continuum *delay difference is identically zero*, even though their individual volume-site readouts differ. Here C=π/sin(πν). The two full negative towers plus their relative half-threshold term give Tr ΔR(−1/4)=π: the difference of the absolutely convergent even/odd negative-tower resolvent sums is π−2, while the threshold term supplies 2. To see this without any continuum integral, apply the classical alternating partial fraction for π csc(πν) to Σ over positive integer orders; alternatively evaluate at ν=1/2 by partial fractions and the Leibniz series π/4. At γ=1 even a single original geometric site is resolved: b₁(1/2)=−√2 exp[−arsinh(1)/2], hence ⟨e₁,ΔR(−1/4)e₁⟩=2π(√2−1). A direct independent tower-sum evaluation reproduced the trace to 25 digits. No zero-energy eigenstate has been inserted at either finite site.

## Relative soft resolvents converge in trace norm
Use the true log-volume embedding I_K and q=lim cotβ/(wK) of [the Robin proof](tr-soft-volume-robin.md). For any fixed nonreal z choose u=√(−z) with Re u>0. The full compressed rescaled difference is
```
 I_K [(Hf/K²−z)⁻¹−(Hi/K²−z)⁻¹] I_K*
 = K C(Ku) |I_K√K J_{Ku}⟩⟨I_K√K J_{K bar u}| .
```
On closed positive X windows the exact Γ volume-row coefficient gives
I_K√K J_{Ku}→−e^(−uX), locally uniformly. To justify uniformity at complex orders tending to 0, the GR coefficient and uniform wall O(n⁻¹) estimate in the strip proof apply to a compact neighborhood of the small orders with real part ≥0 and bounded imaginary part; 1/Γ(1−Ku)→1 and the exact cell normalization cancels √n. The full norm is independently exact by the distinct, conjugate-order Wronskian:
```
 K‖J_{Ku}‖² = sinh(πK Im u)/(2πK Re u Im u) → 1/(2Re u) .
```
Use the continuous formula if Im u=0. It equals the squared norm of e^(−uX) on X>0, hence convergence of both embedded defect vectors is strong on the full ambient L²(ℝ), with zero extension on X≤0. Moreover K C(Ku)→(u+qf)⁻¹−(u+qi)⁻¹ by expanding the two tangents, with reciprocal zero at a fixed nonvertical (Dirichlet) endpoint. There are no complex-z poles. Finally ‖|a⟩⟨b|‖₁=‖a‖‖b‖ and bilinearity imply **trace-norm**, not just strong, convergence to the difference of the two half-line Robin resolvents, the kernel
```
 [(u+qf)⁻¹−(u+qi)⁻¹] exp[−u(X+Y)],   X,Y>0 .
```
Its trace is the same coefficient divided by 2u. This improves the topology only for **differences between extensions**, not the absolute generalized strong-resolvent statement of the preceding note. It controls all bounded detector traces of the relative resolvent, uniformly on the bounded-observable unit ball, with no assumption on high volume moments.

**Verification boundary.** The original radial Green solution, boundary distributions, smooth functional calculus and trace-norm limits are analytic arguments; none is billed as a full replayed Lean theorem. The stock leaf checks the domain-dependent rank-one coefficient, correct energy derivative, normalized residue and rescaled image differences.

Pinned stock Lean 4.37.1, ThiemannRelativeGreen 334df533ea951616399a1b3a134fc5d9f064a8cc2dc66468f7a4ffe9260e06e7.
