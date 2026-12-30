import LQG.Geometry.SingletKernel

namespace LQG.Geometry.CoherentProjection
noncomputable section
open LQG.Geometry.TetraGrasp LQG.Geometry.PauliGrasp LQG.Geometry.SingletKernel
open scoped BigOperators
/-- Standard component scalar product on four fundamental edges. -/
def inner4 (f g : K4) : ℂ := ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
  starRingEnd ℂ (f a b c d)*g a b c d
def leftOverlap (v : K4) := inner4 (sample (pair 1 0)) v
def rightOverlap (v : K4) := inner4 (sample (pair 0 1)) v
theorem left_contract (f : K4) : leftOverlap f = f true false true false - f true false false true -
  f false true true false + f false true false true := by
  simp [leftOverlap,inner4,Fintype.sum_bool,sample,pair,basis,eps] <;> ring
theorem right_contract (f : K4) : rightOverlap f = f true true false false - f true false false true -
  f false true true false + f false false true true := by
  simp [rightOverlap,inner4,Fintype.sum_bool,sample,pair,basis,eps] <;> ring

theorem pair_gram (u v : ℂ) :
 leftOverlap (sample (pair u v)) = 4*u+2*v ∧ rightOverlap (sample (pair u v)) = 2*u+4*v := by
  rw [left_contract,right_contract]
  constructor <;> simp [sample,pair,basis,eps] <;> ring

def project (f : K4) : K4 := sample (pair ((2*leftOverlap f-rightOverlap f)/6)
       ((2*rightOverlap f-leftOverlap f)/6))

theorem fixes_gauss {f : K4} (hf : Closed f) : project f = f := by
  rw [gauss_exact hf]
  let u := f true false true false
  let v := f true true false false
  change project (sample (pair u v))=sample (pair u v)
  obtain ⟨h1,h2⟩ := pair_gram u v
  simp only [project,h1,h2]
  have hu : (2*(4*u+2*v)-(2*u+4*v))/6=u := by ring
  have hv : (2*(2*u+4*v)-(4*u+2*v))/6=v := by ring
  rw [hu,hv]

theorem project_closed (f : K4) : Closed (project f) := pair_closed _ _
theorem projection_law (f : K4) : project (project f)=project f := fixes_gauss (project_closed f)
theorem overlap_preserved (f : K4) :
 leftOverlap (project f)=leftOverlap f ∧ rightOverlap (project f)=rightOverlap f := by
  unfold project
  obtain ⟨h1,h2⟩ := pair_gram ((2*leftOverlap f-rightOverlap f)/6) ((2*rightOverlap f-leftOverlap f)/6)
  constructor <;> first | (rw [h1]; ring) | (rw [h2]; ring)

def bit (x : Spinor) (a : Bool) := if a then x.1 else x.2
def product (x y z w : Spinor) : K4 := fun a b c d => bit x a*bit y b*bit z c*bit w d
theorem product_overlaps (x y z w : Spinor) :
 leftOverlap (product x y z w)=eps x y*eps z w ∧ rightOverlap (product x y z w)=eps x z*eps y w := by
  rw [left_contract,right_contract]
  constructor <;> simp [product,eps,bit] <;> ring

#print axioms left_contract
#print axioms right_contract
#print axioms pair_gram
#print axioms fixes_gauss
#print axioms project_closed
#print axioms projection_law
#print axioms overlap_preserved
#print axioms product_overlaps
end
end LQG.Geometry.CoherentProjection
