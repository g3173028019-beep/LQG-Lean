import LQG.Geometry.GeneralCoherentPhysicalLimits
import LQG.Geometry.GeneralCoherentSquareLimit

/-! Connected fluctuations of actual pair and triple fluxes in the normalized
Haar-projected closed coherent states. The off-diagonal shape data and signed
orientation are centered on their own actual normals, not on a fixed example. -/
namespace LQG.Geometry.GeneralCoherentFluctuations
noncomputable section
open Matrix Finset Complex Filter
open scoped Topology
open LQG.Kinematics.Graph
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.GeneralCoherentEnvelope (equalSpins normal Closed FrameLower)
open LQG.Geometry.GeneralCoherentReadout (reading)
open LQG.Geometry.GeneralCoherentPhysicalMonomials
open LQG.Geometry.GeneralCoherentPhysicalLimits
open LQG.Geometry.GeneralCoherentPolynomial (polynomial)
open LQG.Geometry.GeneralCoherentSquareLimit (square_limit)
open LQG.Geometry.FluxTetrahedron (jac)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def variance (u:ι→SU2) (n:ℕ) (A:Mat (SpinBasis (equalSpins (ι:=ι) n))) :=
  reading u n (A*A)-(reading u n A)^2

theorem dot_second (u:ι→SU2) (he:Even (Fintype.card ι)) (hc:Closed u)
    {γ:ℝ} (hg:0<γ) (hf:FrameLower u γ) (i j:ι) (hij:i≠j) :
    Tendsto (fun n:ℕ=>reading u (n+2) (scaledDot (n+2) i j*scaledDot (n+2) i j))
      atTop (𝓝 ((((normal u i ⬝ᵥnormal u j)/4:ℝ):ℂ)^2)) := by
  have hH(n:ℕ) (_:0<n):(polynomial n (dotAxes i j) (fun _=>1))ᴴ=polynomial n (dotAxes i j) (fun _=>1) := by rw [dot_poly n i j hij];exact dot_herm n i j hij
  have hG(n:ℕ) (_:0<n) (v:SpinBasis (equalSpins (ι:=ι) n)→ℂ) (hv:gauss (geomLegs (equalSpins n)) v):gauss (geomLegs (equalSpins n)) (polynomial n (dotAxes i j) (fun _=>1)*ᵥv) := by rw [dot_poly n i j hij];exact dot_closed n i j v hv
  simpa only [dot_poly _ i j hij,dot_classical u i j hij] using square_limit u he hc hg hf (dotAxes i j) (fun _=>1) hH hG

theorem grasp_second (u:ι→SU2) (he:Even (Fintype.card ι)) (hc:Closed u)
    {γ:ℝ} (hg:0<γ) (hf:FrameLower u γ) (i j k:ι) (hij:i≠j) (hik:i≠k) (hjk:j≠k) :
    Tendsto (fun n:ℕ=>reading u (n+2) (scaledGrasp (n+2) i j k*scaledGrasp (n+2) i j k))
      atTop (𝓝 ((((jac (normal u i) (normal u j) (normal u k))/8:ℝ):ℂ)^2)) := by
  have hH(n:ℕ) (_:0<n):(polynomial n (graspAxes i j k) signs)ᴴ=polynomial n (graspAxes i j k) signs := by rw [grasp_poly n i j k hij hik hjk];exact grasp_herm n i j k hij hik hjk
  have hG(n:ℕ) (_:0<n) (v:SpinBasis (equalSpins (ι:=ι) n)→ℂ) (hv:gauss (geomLegs (equalSpins n)) v):gauss (geomLegs (equalSpins n)) (polynomial n (graspAxes i j k) signs*ᵥv) := by rw [grasp_poly n i j k hij hik hjk];exact grasp_closed n i j k v hv
  simpa only [grasp_poly _ i j k hij hik hjk,grasp_classical u i j k hij hik hjk] using square_limit u he hc hg hf (graspAxes i j k) signs hH hG

theorem dot_variance_zero (u:ι→SU2) (he:Even (Fintype.card ι)) (hc:Closed u)
    {γ:ℝ} (hg:0<γ) (hf:FrameLower u γ) (i j:ι) (hij:i≠j) :
    Tendsto (fun n:ℕ=>variance u (n+2) (scaledDot (n+2) i j)) atTop (𝓝 0) := by
  have h1 := (dot_limit u he hc hg hf i j hij).comp (tendsto_add_atTop_nat 1)
  have h2 := dot_second u he hc hg hf i j hij
  simpa only [variance,Function.comp_def,sub_self] using h2.sub (h1.pow 2)

theorem grasp_variance_zero (u:ι→SU2) (he:Even (Fintype.card ι)) (hc:Closed u)
    {γ:ℝ} (hg:0<γ) (hf:FrameLower u γ) (i j k:ι) (hij:i≠j) (hik:i≠k) (hjk:j≠k) :
    Tendsto (fun n:ℕ=>variance u (n+2) (scaledGrasp (n+2) i j k)) atTop (𝓝 0) := by
  have h1 := (grasp_limit u he hc hg hf i j k hij hik hjk).comp (tendsto_add_atTop_nat 1)
  have h2 := grasp_second u he hc hg hf i j k hij hik hjk
  simpa only [variance,Function.comp_def,sub_self] using h2.sub (h1.pow 2)
#print axioms dot_second
#print axioms grasp_second
#print axioms dot_variance_zero
#print axioms grasp_variance_zero
end
end LQG.Geometry.GeneralCoherentFluctuations
