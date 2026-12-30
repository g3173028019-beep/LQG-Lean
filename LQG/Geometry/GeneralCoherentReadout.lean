import LQG.Geometry.GeneralCoherentSaddle
import LQG.Geometry.CoherentProjectedSquare
namespace LQG.Geometry.GeneralCoherentReadout
noncomputable section
open Matrix Finset Complex MeasureTheory
open LQG.Kinematics.Graph
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.HighValenceHaarRank (allProjector)
open LQG.Geometry.HighValenceRealHaar (P_herm)
open LQG.Geometry.VertexJointGaussRank (P_range P_fixes P_entry net_cont)
open LQG.Geometry.VertexGaugeFlow (net)
open LQG.Geometry.GeneralCoherentHaar
open LQG.Geometry.GeneralCoherentEnvelope (base equalSpins base_power)
open LQG.Geometry.GeneralCoherentSaddle (packetNorm)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem pair_integral (s:ι→ℕ) (v w:SpinBasis s→ℂ) : star v ⬝ᵥ (allProjector s*ᵥw)=∫g:SU2,star v ⬝ᵥ(net s g*ᵥw) ∂H := by
  change (∑p:SpinBasis s,star (v p)*(∑q:SpinBasis s,allProjector s p q*w q))=∫g:SU2,∑p:SpinBasis s,star (v p)*(∑q:SpinBasis s,net s g p q*w q) ∂H
  simp only [P_entry,Finset.mul_sum]
  have hc (p q:SpinBasis s) : Integrable (fun g:SU2=>star (v p)*(net s g p q*w q)) H := (continuous_const.mul ((net_cont s p q).mul continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum (f:=fun p g=>∑q:SpinBasis s,star (v p)*(net s g p q*w q)) univ (fun p _=>integrable_finsetSum _ (fun q _=>hc p q))]
  apply sum_congr rfl
  intro p _
  rw [integral_finsetSum (f:=fun q g=>star (v p)*(net s g p q*w q)) univ (fun q _=>hc p q)]
  simp only [integral_const_mul,integral_mul_const]

theorem projected_operator (s:ι→ℕ) (v:SpinBasis s→ℂ) (A:Mat (SpinBasis s)) (hH:Aᴴ=A)
    (hG:∀w,gauss (geomLegs s) w → gauss (geomLegs s) (A*ᵥw)) :
    star (allProjector s*ᵥv) ⬝ᵥ(A*ᵥ(allProjector s*ᵥv))=∫g:SU2,star v ⬝ᵥ(A*ᵥ(net s g*ᵥv)) ∂H := by
  have hfix:allProjector s*ᵥ(A*ᵥ(allProjector s*ᵥv))=A*ᵥ(allProjector s*ᵥv) := P_fixes s _ (hG _ (P_range s v))
  rw [star_mulVec,←dotProduct_mulVec,P_herm,hfix]
  calc
    _ = star (A*ᵥv) ⬝ᵥ(allProjector s*ᵥv) := by rw [star_mulVec,←dotProduct_mulVec,hH]
    _ = ∫g:SU2,star (A*ᵥv) ⬝ᵥ(net s g*ᵥv) ∂H := pair_integral s _ _
    _ = _ := by apply integral_congr_ae;filter_upwards [] with g;rw [star_mulVec,←dotProduct_mulVec,hH]

def weight (u:ι→SU2) (m:ℕ) : ℂ := ↑((Real.sqrt (packetNorm u m))⁻¹:ℝ)
def normalized (u:ι→SU2) (m:ℕ) : SpinBasis (equalSpins (ι:=ι) m)→ℂ := weight u m • packet (equalSpins m) u

theorem raw_norm_real (u:ι→SU2) (m:ℕ) : star (packet (equalSpins m) u) ⬝ᵥpacket (equalSpins m) u=(packetNorm u m:ℂ) :=
  (Complex.conj_eq_iff_re.mp (star_dotProduct (packet (equalSpins m) u) (packet (equalSpins m) u)).symm).symm

theorem norm_kernel_cast (u:ι→SU2) (m:ℕ) : (packetNorm u m:ℂ)=∫g:SU2,kernel (equalSpins m) u g ∂H := by rw [←packet_norm];exact (raw_norm_real u m).symm

theorem normalized_unit (u:ι→SU2) (m:ℕ) (hp:0<packetNorm u m) : star (normalized u m) ⬝ᵥnormalized u m=1 := by
  have hr : star (weight u m)=weight u m := by simp [weight]
  rw [normalized,star_smul,hr,smul_dotProduct,dotProduct_smul,raw_norm_real,smul_eq_mul,smul_eq_mul]
  have he : (Real.sqrt (packetNorm u m))⁻¹*((Real.sqrt (packetNorm u m))⁻¹*packetNorm u m)=1 := by
    calc
      _ = ((Real.sqrt (packetNorm u m))⁻¹)^2*packetNorm u m := by ring
      _ = _ := by rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  unfold weight
  exact_mod_cast he

theorem normalized_gauss (u:ι→SU2) (m:ℕ) : gauss (geomLegs (equalSpins m)) (normalized u m) := by
  have h : gauss (geomLegs (equalSpins m)) (packet (equalSpins m) u) := P_range _ _
  intro a
  rw [normalized,mulVec_smul,h a,smul_zero]

theorem normalized_operator (u:ι→SU2) (m:ℕ) (hp:0<packetNorm u m) (A:Mat (SpinBasis (equalSpins (ι:=ι) m))) :
  star (normalized u m) ⬝ᵥ(A*ᵥnormalized u m)=(star (packet (equalSpins m) u) ⬝ᵥ(A*ᵥpacket (equalSpins m) u))/(packetNorm u m:ℂ) := by
  have hr : star (weight u m)=weight u m := by simp [weight]
  have hwR : ((Real.sqrt (packetNorm u m))⁻¹)^2=(packetNorm u m)⁻¹ := by rw [inv_pow,Real.sq_sqrt hp.le]
  have hw : weight u m*weight u m=(packetNorm u m:ℂ)⁻¹ := by
    change ((↑((Real.sqrt (packetNorm u m))⁻¹:ℝ):ℂ)*↑((Real.sqrt (packetNorm u m))⁻¹:ℝ))=_
    rw [←Complex.ofReal_mul,←pow_two,hwR,Complex.ofReal_inv]
  rw [normalized,star_smul,hr,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  rw [←mul_assoc,hw,div_eq_mul_inv,mul_comm]

def reading (u:ι→SU2) (m:ℕ) (A:Mat (SpinBasis (equalSpins (ι:=ι) m))) : ℂ := star (normalized u m) ⬝ᵥ(A*ᵥnormalized u m)
def ratio (u:ι→SU2) (n shift:ℕ) (f:SU2→ℂ) : ℂ := (∫g:SU2,f g*kernel (equalSpins n) u g ∂H)/(packetNorm u (n+shift):ℂ)

theorem normalized_insert (u:ι→SU2) {n shift:ℕ} (hp:0<packetNorm u (n+shift)) (A:Mat (SpinBasis (equalSpins (ι:=ι) (n+shift))))
    (hH:Aᴴ=A) (hG:∀v,gauss (geomLegs (equalSpins (n+shift))) v → gauss (geomLegs (equalSpins (n+shift))) (A*ᵥv))
    (f:SU2→ℂ) (he:∀g:SU2,let s:=equalSpins (n+shift); star (coherent s u) ⬝ᵥ(A*ᵥcoherent s (fun i=>g*u i))=f g*kernel (equalSpins n) u g) : reading u (n+shift) A=ratio u n shift f := by
  unfold reading ratio
  rw [normalized_operator u _ hp]
  unfold packet
  rw [projected_operator _ _ A hH hG]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with g
  rw [action_coherent]
  exact he g

theorem ratio_diff (u:ι→SU2) (n shift:ℕ) (hp:0<packetNorm u (n+shift)) (f:SU2→ℂ) (hf:Continuous f) (lam:ℂ) :
    ratio u n shift f-lam=(∫g:SU2,(f g-lam*(base u g)^shift)*kernel (equalSpins n) u g ∂H)/(packetNorm u (n+shift):ℂ) := by
  have hA : Integrable (fun g:SU2=>f g*kernel (equalSpins n) u g) H := (hf.mul (kernel_cont _ _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB : Integrable (kernel (equalSpins (n+shift)) u) H := (kernel_cont _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h (g:SU2) : (f g-lam*(base u g)^shift)*kernel (equalSpins n) u g=f g*kernel (equalSpins n) u g-lam*kernel (equalSpins (n+shift)) u g := by rw [base_power,base_power,pow_add];ring
  simp_rw [h]
  rw [integral_sub hA (hB.const_mul _),integral_const_mul,←norm_kernel_cast]
  unfold ratio
  have hp' : (packetNorm u (n+shift):ℂ)≠0 := by exact_mod_cast hp.ne'
  field_simp [hp']
#print axioms projected_operator
#print axioms normalized_unit
#print axioms normalized_insert
#print axioms ratio_diff
end
end LQG.Geometry.GeneralCoherentReadout
