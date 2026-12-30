import LQG.Geometry.CoherentProjectedSquare
import LQG.Geometry.CoherentNormalizedError

namespace LQG.Geometry.CoherentObservableTransfer
noncomputable section
open Matrix MeasureTheory Complex
open LQG.Kinematics.Graph LQG.SpinFoam.Edge
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.CoherentProjectedSquare (projected_operator normalized_operator)
open LQG.Geometry.CoherentAreaScale (normalized)
open LQG.Geometry.GaussBell (P)
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.CoherentSaddlePhase (base kernel_power)
open LQG.Geometry.CoherentSaddleTwoSided (normSqPacket)
open LQG.Geometry.CoherentNormalizedError (norm_kernel_cast normPacket_pos)

def reading (m d:ℕ) (A:Mat (SpinBasis (pairedSpins m m))) : ℂ :=
    (star (normalized m) ⬝ᵥ(A*ᵥnormalized m))/(m:ℂ)^d

def ratio (n shift:ℕ) (f:SU2→ℂ) : ℂ := (∫g:SU2,f g*kernel (pairedSpins n n) dirs g ∂H)/(normSqPacket (n+shift):ℂ)

theorem normalized_insert {n shift d:ℕ} (hm:0<n+shift) (A:Mat (SpinBasis (pairedSpins (n+shift) (n+shift))))
    (hH:Aᴴ=A) (hG:∀v,gauss (geomLegs (pairedSpins (n+shift) (n+shift))) v → gauss (geomLegs (pairedSpins (n+shift) (n+shift))) (A*ᵥv))
    (f:SU2→ℂ) (he:∀g:SU2,let s:=pairedSpins (n+shift) (n+shift); star (coherentBasis s dirs) ⬝ᵥ(A*ᵥcoherentBasis s (fun i=>g*dirs i))=((n+shift:ℂ)^d)*(f g*kernel (pairedSpins n n) dirs g)) :
    reading (n+shift) d A=ratio n shift f := by
  let m:=n+shift
  let s:=pairedSpins m m
  let u:=coherentBasis s dirs
  have hn : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  have hp : (normSqPacket m:ℂ)≠0 := by exact_mod_cast (normPacket_pos m).ne'
  have h : star (P s*ᵥu) ⬝ᵥ(A*ᵥ(P s*ᵥu))=((n+shift:ℂ)^d)*(∫g:SU2,f g*kernel (pairedSpins n n) dirs g ∂H) := by
    rw [projected_operator s u A hH hG,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with g
    rw [show action s g*ᵥu=coherentBasis s (fun i=>g*dirs i) from action_coherent s dirs g]
    exact he g
  rw [reading,normalized_operator]
  change ((star (P s*ᵥu) ⬝ᵥ(A*ᵥ(P s*ᵥu)))/(normSqPacket m:ℂ))/(m:ℂ)^d=_
  rw [h]
  unfold ratio m
  push_cast
  have hn' : (n:ℂ)+(shift:ℂ)≠0 := by exact_mod_cast hm.ne'
  have hp' : (normSqPacket (n+shift):ℂ)≠0 := hp
  field_simp [hn',hp']

theorem ratio_diff (n shift:ℕ) (f:SU2→ℂ) (hf:Continuous f) (lam:ℂ) :
    ratio n shift f-lam=(∫g:SU2,(f g-lam*(base g)^shift)*kernel (pairedSpins n n) dirs g ∂H)/(normSqPacket (n+shift):ℂ) := by
  have hA : Integrable (fun g:SU2=>f g*kernel (pairedSpins n n) dirs g) H := (hf.mul (kernel_cont _ _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB : Integrable (kernel (pairedSpins (n+shift) (n+shift)) dirs) H := (kernel_cont _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h (g:SU2) : (f g-lam*(base g)^shift)*kernel (pairedSpins n n) dirs g=f g*kernel (pairedSpins n n) dirs g-lam*kernel (pairedSpins (n+shift) (n+shift)) dirs g := by rw [kernel_power,kernel_power,pow_add];ring
  simp_rw [h]
  rw [integral_sub hA (hB.const_mul _),integral_const_mul,←norm_kernel_cast]
  unfold ratio
  have hp : (normSqPacket (n+shift):ℂ)≠0 := by exact_mod_cast (normPacket_pos (n+shift)).ne'
  field_simp [hp]

#print axioms normalized_insert
#print axioms ratio_diff
end
end LQG.Geometry.CoherentObservableTransfer
