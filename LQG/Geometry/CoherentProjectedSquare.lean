import LQG.Geometry.CoherentGraspSecondCoeff
import LQG.Geometry.CoherentNormalizedError

namespace LQG.Geometry.CoherentProjectedSquare
noncomputable section
open Matrix Finset Complex MeasureTheory
open LQG.Kinematics.Graph LQG.SpinFoam.Edge
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.GaussBell (P P_range P_fixes)
open LQG.Geometry.CoherentGraspTransition (Q)
open LQG.Geometry.CoherentGraspSecondCoeff (coeff2 insert_grasp_square)
open LQG.Geometry.CoherentProjectedIntegral (Q_closed Q_herm pair_integral)
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.CoherentAreaScale (normalized rawPacket)
open LQG.Geometry.CoherentSaddleTwoSided (normSqPacket)
open LQG.Geometry.CoherentNormalizedError (normPacket_pos)

theorem projected_operator (s:Spins) (v:SpinBasis s→ℂ) (A:Mat (SpinBasis s)) (hH:Aᴴ=A)
    (hG:∀w,gauss (geomLegs s) w → gauss (geomLegs s) (A*ᵥw)) :
    star (P s*ᵥv) ⬝ᵥ(A*ᵥ(P s*ᵥv))=∫g:SU2,star v ⬝ᵥ(A*ᵥ(action s g*ᵥv)) ∂H := by
  have hp : (P s)ᴴ=P s := LQG.SpinFoam.Edge.selfAdjoint s
  have hfix : P s*ᵥ(A*ᵥ(P s*ᵥv))=A*ᵥ(P s*ᵥv) := P_fixes s _ (hG _ (P_range s v))
  rw [star_mulVec,←dotProduct_mulVec,hp,hfix]
  calc
    _ = star (A*ᵥv) ⬝ᵥ(P s*ᵥv) := by rw [star_mulVec,←dotProduct_mulVec,hH]
    _ = ∫g:SU2,star (A*ᵥv) ⬝ᵥ(action s g*ᵥv) ∂H := pair_integral s _ _
    _ = _ := by apply integral_congr_ae;filter_upwards [] with g;rw [star_mulVec,←dotProduct_mulVec,hH]

def measured2 (n:ℕ) : ℂ := star (packet (pairedSpins n n) dirs) ⬝ᵥ((Q n*Q n)*ᵥpacket (pairedSpins n n) dirs)

theorem projected_square_integral (n:ℕ) :
    measured2 (n+2)=(n+2:ℂ)^6*(∫g:SU2,coeff2 n g*kernel (pairedSpins n n) dirs g ∂H) := by
  let s:=pairedSpins (n+2) (n+2)
  let v:=coherentBasis s dirs
  let A:=Q (n+2)*Q (n+2)
  have hH : Aᴴ=A := by unfold A;rw [conjTranspose_mul,Q_herm]
  have hG (w:SpinBasis s→ℂ) (hw:gauss (geomLegs s) w) : gauss (geomLegs s) (A*ᵥw) := by
    change gauss (geomLegs s) ((Q (n+2)*Q (n+2))*ᵥw)
    rw [←mulVec_mulVec]
    exact Q_closed _ _ (Q_closed _ _ hw)
  change star (P s*ᵥv) ⬝ᵥ(A*ᵥ(P s*ᵥv))=_
  rw [projected_operator s v A hH hG]
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with g
  rw [show action s g*ᵥv=coherentBasis s (fun i=>g*dirs i) from action_coherent s dirs g]
  exact (insert_grasp_square n g).trans (by ring)

theorem normalized_operator (n:ℕ) (A:Mat (SpinBasis (pairedSpins n n))) :
    star (normalized n) ⬝ᵥ(A*ᵥnormalized n)=(star (rawPacket n) ⬝ᵥ(A*ᵥrawPacket n))/(normSqPacket n:ℂ) := by
  have hr : star (LQG.Geometry.CoherentAreaScale.weight n)=LQG.Geometry.CoherentAreaScale.weight n := by simp [LQG.Geometry.CoherentAreaScale.weight]
  have hwR : ((Real.sqrt (normSqPacket n))⁻¹)^2=(normSqPacket n)⁻¹ := by rw [inv_pow,Real.sq_sqrt (normPacket_pos n).le]
  have hw : LQG.Geometry.CoherentAreaScale.weight n*LQG.Geometry.CoherentAreaScale.weight n=(normSqPacket n:ℂ)⁻¹ := by
    change ((↑((Real.sqrt (normSqPacket n))⁻¹:ℝ):ℂ)*↑((Real.sqrt (normSqPacket n))⁻¹:ℝ))=_
    rw [←Complex.ofReal_mul,←pow_two,hwR,Complex.ofReal_inv]
  rw [normalized,star_smul,hr,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  rw [←mul_assoc,hw,div_eq_mul_inv,mul_comm]

def normRead2 (n:ℕ) : ℂ := star (normalized n) ⬝ᵥ((Q n*Q n)*ᵥnormalized n)
def reduced2 (n:ℕ) : ℂ := normRead2 n/(n:ℂ)^6

theorem normalized_square_integral (n:ℕ) : reduced2 (n+2)=(∫g:SU2,coeff2 n g*kernel (pairedSpins n n) dirs g ∂H)/(normSqPacket (n+2):ℂ) := by
  have hn : (n+2:ℂ)≠0 := by exact_mod_cast (show n+2≠0 by omega)
  have hp : (normSqPacket (n+2):ℂ)≠0 := by exact_mod_cast (normPacket_pos (n+2)).ne'
  have he : normRead2 (n+2)=measured2 (n+2)/(normSqPacket (n+2):ℂ) := normalized_operator _ _
  rw [reduced2,he,projected_square_integral]
  push_cast
  field_simp [hn,hp]

#print axioms projected_operator
#print axioms projected_square_integral
#print axioms normalized_square_integral
end
end LQG.Geometry.CoherentProjectedSquare
