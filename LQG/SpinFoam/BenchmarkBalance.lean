import LQG.SpinFoam.BenchmarkBoundary
import LQG.SpinFoam.GeometricClosure
import LQG.SpinFoam.NodeClosure

/-! A single signed-volume relation for the five future unit normals, with
the area/dihedral weights, enforces all fifteen rotation equations on the
actual coherent 5:2 boundary. No closure is assumed in the boundary data. -/
namespace LQG.SpinFoam.Benchmark
open Complex Matrix Finset
open scoped BigOperators
noncomputable section

def volumeWeight (a : Tet) : ℝ := if a=0 then -4*cBase else 1
def nodeScale (a : Tet) : ℝ := if a=0 then 5/sBase else 2/sSide

theorem normal_barycentre : (∑ a : Tet,volumeWeight a • boostGram (frames a))=0 := by
  simp_rw [frames_gram]
  rw [Fin.sum_univ_succ,Fin.sum_univ_four]
  have h0 : normal 0=baseN := rfl
  have h1 : normal 1=(Real.sqrt 22)⁻¹ • sideN 0 := rfl
  have h2 : normal 2=(Real.sqrt 22)⁻¹ • sideN 1 := rfl
  have h3 : normal 3=(Real.sqrt 22)⁻¹ • sideN 2 := rfl
  have h4 : normal 4=(Real.sqrt 22)⁻¹ • sideN 3 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [volumeWeight,h0,h1,h2,h3,h4,baseN,sideN,corner,cBase,hermitianFour,smul_eq_mul,Complex.real_smul] <;> ring

theorem cross_weight : 2/sSide*(-4*cBase)=5/sBase := by
  unfold cBase sBase sSide
  have h3 : Real.sqrt 3≠0 := by positivity
  have h22 : Real.sqrt 22≠0 := by positivity
  field_simp [h3,h22]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤22)]

theorem edge_weights (e : Face) :
    nodeScale e.val.1*volumeWeight e.val.2=spinUnits e/sFace e ∧
    nodeScale e.val.2*volumeWeight e.val.1=spinUnits e/sFace e := by
  have hb : e.val.2≠0 := by intro h;have he:=e.property;rw [h] at he;exact (Fin.not_lt_zero _ he)
  by_cases ha : e.val.1=0
  · simp [nodeScale,volumeWeight,spinUnits,sFace,baseClass,ha,hb]
    linear_combination cross_weight
  · simp [nodeScale,volumeWeight,spinUnits,sFace,baseClass,ha,hb]

theorem r_components (e : Face) :
    boostC (eigenRatio e)=(cFace e:ℂ) ∧ boostS (eigenRatio e)=(sFace e:ℂ) := by
  unfold boostC boostS
  rw [←ofReal_inv,eigen_inv,eigenRatio];push_cast;constructor <;> ring

theorem edge_rest (e : Face) (k : Fin 3) :
    restAxis (frames e.val.1) k (boostGram (frames e.val.2))=sFace e * boundaryAxis k (data.front e) ∧
    restAxis (frames e.val.2) k (boostGram (frames e.val.1))=sFace e * boundaryAxis k (data.back e) :=
  rest_face_components _ _ (wedge e).nz (wedge e).ux (wedge e).uy (wedge e).saturates (wedge e).critical _
    (wedge e).ratio _ _ (r_components e).1 (r_components e).2 k

theorem balance (a : Tet) (k : Fin 3) : nodeClosure data a k=0 := by
  let P := restAxis (frames a) k
  let F (b:Tet) := nodeScale a * (volumeWeight b * P (boostGram (frames b)))
  have self : F a=0 := by simp [F,P,rest_self]
  have zero : (∑ b,F b)=0 := by
    change (∑ b,nodeScale a * (volumeWeight b * P (boostGram (frames b))))=0
    rw [←Finset.mul_sum]
    have hz := congrArg P normal_barycentre
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at hz
    rw [hz,mul_zero]
  rw [←nodeSumNeighbors a F self] at zero
  rw [←zero]
  unfold nodeClosure
  apply Finset.sum_congr rfl
  intro e _
  rw [data_j]
  have he := edge_weights e
  have hs := (cs_pos e).2
  by_cases hf : e.val.1=a
  · subst a
    simp only [nodeComponent,if_true,F,P]
    rw [(edge_rest e k).1,←mul_assoc,←mul_assoc,he.1,div_mul_cancel₀ _ hs]
  · by_cases hb : e.val.2=a
    · subst a
      simp only [nodeComponent,if_neg hf,if_true,F,P]
      rw [(edge_rest e k).2,←mul_assoc,←mul_assoc,he.2,div_mul_cancel₀ _ hs]
    · simp [nodeComponent,hf,hb]

#print axioms normal_barycentre
#print axioms balance
end
end LQG.SpinFoam.Benchmark
