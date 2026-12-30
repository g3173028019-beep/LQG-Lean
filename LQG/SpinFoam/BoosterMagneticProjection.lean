import LQG.SpinFoam.PhysicalFaceReturn
import LQG.SpinFoam.PhysicalIntertwiner
import LQG.SpinFoam.BoosterValence

/-! Minimal four-valent Lorentzian booster with physical coherent
tetrahedral data. Both compact rotations act simultaneously on four legs;
their two Haar integrals give the two actual SU₂ intertwiner projectors.
No virtual shell sum or replacement of a four-simplex by this block. -/
namespace LQG.SpinFoam.Magnetic
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin Edge Laplace LightlikePort
open Complex MeasureTheory Finset Matrix
open scoped ComplexConjugate
noncomputable section

def rotateDirections (h:SU2)(U:Directions):Directions:=fun i=>h*U i
def fourLinks(γ:ℝ)(s:Spins)(X Y:Frame)(U V:Directions):ℂ:=
  ∏i,physicalFace γ (s i) X Y (ray (U i)) (reverseRay (ray (V i)))
def compactFour(γ:ℝ)(s:Spins)(X Y:Frame)(U V:Directions):ℂ:=
  ∫u:SU2,∫v:SU2,fourLinks γ s X Y (rotateDirections u U) (rotateDirections v V) ∂H ∂H
def muFour(γ r:ℝ)(s:Spins)(p:Ix s):ℂ:=∏i,magneticTransfer γ r (s i) (p i)
def boosterDensity(γ R:ℝ)(s:Spins)(U V:Directions):ℂ:=
  (coherentPhase γ*(Real.pi:ℂ))^4*
    ∑p:Ix s,muFour γ (R/2) s p*(Edge.packet s U p*conj (Edge.packet s V p))

private theorem haar_continuous_int {f:SU2→ℂ}(h:Continuous f):Integrable f H:=h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem rotated_column_cont (s:Spins)(U:Directions)(p:Ix s):Continuous (fun u:SU2=>coherentBasis s (rotateDirections u U) p):=
  (basis_cont s p).comp (continuous_pi (fun i=>continuous_id.mul_const (U i)))

theorem integrated_column (s:Spins)(U:Directions)(p:Ix s):
  (∫u:SU2,coherentBasis s (rotateDirections u U) p ∂H)=Edge.packet s U p:=by
  change (∫u:SU2,coherentBasis s (fun i=>u*U i) p ∂H)=_
  simp_rw [compact_columns];rw [integral_finsetSum (f:=fun q g=>action s g p q*coherentBasis s U q) univ (fun q _=>haar_continuous_int ((action_cont s p q).mul continuous_const))]
  simp only [integral_mul_const,Edge.packet,Matrix.mulVec,dotProduct,edgeProjector,Matrix.of_apply]

theorem four_midpoint (γ r:ℝ)(s:Spins)(U V:Directions):
   fourLinks γ s (cartanFrame (-r)) (cartanFrame r) U V=(coherentPhase γ*(Real.pi:ℂ))^4*
    ∑p:Ix s,muFour γ r s p*(coherentBasis s U p*conj (coherentBasis s V p)):=by
  have one(i:Fin 4):physicalFace γ (s i) (cartanFrame (-r)) (cartanFrame r) (ray (U i)) (reverseRay (ray (V i)))=
    (coherentPhase γ*(Real.pi:ℂ))*∑k:MagIx (s i),magneticTransfer γ r (s i) k*(D (s i) (U i) k 0*conj (D (s i) (V i) k 0)):=by
    rw [midpoint_packet γ r (s i) (U i,V i),diagonal_packet]
  unfold fourLinks;simp_rw [one];rw [prod_mul_distrib,Fintype.prod_sum]
  simp only [prod_const,card_univ,Fintype.card_fin];apply congrArg ((coherentPhase γ*(Real.pi:ℂ))^4*·)
  apply sum_congr rfl;intro p _;simp only [muFour,coherentBasis,prod_mul_distrib,map_prod]

theorem midpoint_booster (γ r:ℝ)(s:Spins)(U V:Directions):
    compactFour γ s (cartanFrame (-r)) (cartanFrame r) U V=boosterDensity γ (2*r) s U V:=by
  unfold compactFour; simp_rw [four_midpoint,integral_const_mul]
  let L(u:SU2)(p:Ix s):=coherentBasis s (rotateDirections u U) p
  let B(v:SU2)(p:Ix s):=coherentBasis s (rotateDirections v V) p
  have ev(u:SU2):(∫v:SU2,∑p:Ix s,muFour γ r s p*(L u p*conj (B v p)) ∂H)=
      ∑p:Ix s,muFour γ r s p*(L u p*conj (Edge.packet s V p)):=by
    rw [integral_finsetSum (f:=fun p v=>muFour γ r s p*(L u p*conj (B v p))) univ (fun p _=>haar_continuous_int (continuous_const.mul (continuous_const.mul (continuous_conj.comp (rotated_column_cont s V p)))))]
    simp only [integral_const_mul,B,integral_conj,integrated_column]
  change (coherentPhase γ*↑Real.pi)^4*(∫u:SU2,∫v:SU2,∑p:Ix s,muFour γ r s p*(L u p*conj (B v p)) ∂H ∂H)=_
  simp_rw [ev]
  rw [integral_finsetSum (f:=fun p u=>muFour γ r s p*(L u p*conj (Edge.packet s V p))) univ (fun p _=>haar_continuous_int (continuous_const.mul ((rotated_column_cont s U p).mul continuous_const)))]
  simp only [integral_const_mul,integral_mul_const,L,integrated_column,boosterDensity,show 2*r/2=r by ring]

#print axioms integrated_column
#print axioms midpoint_booster
end
end LQG.SpinFoam.Magnetic
