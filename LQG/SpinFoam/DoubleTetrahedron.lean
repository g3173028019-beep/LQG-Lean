import LQG.SpinFoam.NodeSelection

/-! A genuine internal face first occurs for two four-simplices glued along
TWO distinct tetrahedra. On the labeled K₅ choose tetrahedra 0 and 1.
Their connecting strand (0,1) closes after sewing. Its spin is distinct
from the four-spin intermediate edge basis labels and from booster shells. -/
namespace LQG.SpinFoam.Edge
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Complex MeasureTheory Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section

def sharedFace : Face := leg 0
def secondLeg : Fin 4→Face := Fin.cases sharedFace (fun i:Fin 3 =>
  ⟨(1,i.succ.succ),by change (1:ℕ) < i.val+1+1;omega⟩)
def secondSpins (D : Boundary) : Spins := fun i=>D.twoSpin (secondLeg i)

def secondJoint (D : Boundary) (v : Directions) : Boundary :=
  {D with source:=fun e=>if e.val.1=1 then ray (v (sideIndex e)) else D.source e,
          sink:=fun e=>if e.val.2=1 then ray (v 0) else D.sink e,
          source_norm:=fun e=>by split;exact ray_unit _;exact D.source_norm _,
          sink_norm:=fun e=>by split;exact ray_unit _;exact D.sink_norm _}

theorem commute_joints (D : Boundary) (u v:Directions) : atJoint (secondJoint D v) u=secondJoint (atJoint D u) v := by
  cases D
  dsimp only [atJoint,secondJoint]
  congr 1
  funext e
  by_cases h:e.val.1=0
  · simp [h]
  · simp [h]

def doubleValue (γ:ℝ) (D:Boundary) (c:ℕ) (uv:Directions×Directions) :=
  jointValue γ (secondJoint D uv.2) c uv.1

theorem double_cont (γ:ℝ) (D:Boundary) (c:ℕ) : Continuous (doubleValue γ D c) := by
  apply vertex_param_continuous (D:=fun uv:Directions×Directions => atJoint (secondJoint D uv.2) uv.1) D c
    continuous_const (fun _ _=>rfl)
  · intro e;by_cases h:e.val.1=0
    · simp only [atJoint,h,if_true];exact ray_cont.comp ((continuous_apply _).comp continuous_fst)
    · by_cases h':e.val.1=1
      · simp only [atJoint,secondJoint,h,h',if_false,if_true];exact ray_cont.comp ((continuous_apply _).comp continuous_snd)
      · simp only [atJoint,secondJoint,h,h',if_false];exact continuous_const
  · intro e;by_cases h:e.val.2=1
    · simp only [atJoint,secondJoint,h,if_true];exact ray_cont.comp ((continuous_apply _).comp continuous_snd)
    · simp only [atJoint,secondJoint,h,if_false];exact continuous_const

def doubleMeasure : Measure (Directions×Directions) := Ω.prod Ω

def twoTetraSew (γ:ℝ) (A B:Boundary) (ca cb:ℕ) (_:localSpins A=localSpins B) (_: secondSpins A=secondSpins B) : ℂ :=
  (weights (localSpins A)*weights (secondSpins A))*∫ uv,conj (doubleValue γ A ca uv)*doubleValue γ B cb uv ∂doubleMeasure

theorem compact_double_integrable (γ:ℝ) (A B:Boundary) (ca cb:ℕ) :
    Integrable (fun uv=>conj (doubleValue γ A ca uv)*doubleValue γ B cb uv) doubleMeasure := by
  have : IsFiniteMeasure doubleMeasure:=by unfold doubleMeasure;infer_instance
  exact (((Complex.continuous_conj.comp (double_cont γ A ca)).mul (double_cont γ B cb)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

theorem double_iterated (γ:ℝ) (A B:Boundary) (ca cb:ℕ) (h0:localSpins A=localSpins B) (h1:secondSpins A=secondSpins B) :
    twoTetraSew γ A B ca cb h0 h1=weights (secondSpins A)*∫ v,sew γ (secondJoint A v) (secondJoint B v) ca cb h0 ∂Ω := by
  let f := fun uv:Directions×Directions => conj (doubleValue γ A ca uv)*doubleValue γ B cb uv
  change (weights (localSpins A)*weights (secondSpins A))*(∫ uv,f uv ∂Ω.prod Ω)=
    weights (secondSpins A)*∫ v,weights (localSpins A)*(∫ u,f (u,v) ∂Ω) ∂Ω
  rw [integral_prod_symm f (compact_double_integrable γ A B ca cb),integral_const_mul]
  ring

#print axioms compact_double_integrable
#print axioms double_iterated
end
end LQG.SpinFoam.Edge
