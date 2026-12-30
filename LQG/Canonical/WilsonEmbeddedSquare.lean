import LQG.Canonical.WilsonVacuumAlmostSure
import LQG.Kinematics.EmbeddedPolygonalGraph

/-! A fixed based square in the full R³ *polygonal* Ashtekar–Lewandowski
construction. Its four actual segment variables have independent Haar law.
Uniform dilation fixes the base point, so finer loops share segments with
coarser loops; no across-scale independence is needed. -/
namespace LQG.Canonical.Plaquette.Embedded
open LQG.Kinematics.Graph LQG.Kinematics.Graph.PL MeasureTheory Matrix Filter Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

def v₀ : Point := 0
def v₁ : Point := ![1,0,0]
def v₂ : Point := ![1,1,0]
def v₃ : Point := ![0,1,0]
def fromP : Fin 4→Point := ![v₀,v₁,v₂,v₃]
def toP : Fin 4→Point := ![v₁,v₂,v₃,v₀]
def lines (i:Fin 4) := carrier (fromP i) (toP i)
def eqn (i:Fin 4) (x:Point) : Prop := ![x 1=0,x 0=1,x 1=1,x 0=0] i

theorem on_line {i:Fin 4} {x:Point} (h:x∈lines i) : eqn i x := by
  obtain ⟨r,rfl⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  fin_cases i <;> norm_num [eqn,fromP,toP,v₀,v₁,v₂,v₃,AffineMap.lineMap_apply_module',
    Pi.smul_apply,Pi.sub_apply,Pi.add_apply]

private theorem line_inj : Function.Injective lines := by
  intro i j h
  have hs := on_line (i:=j) (x:=fromP i) (h ▸ left_mem_affineSpan_pair _ _ _)
  have ht := on_line (i:=j) (x:=toP i) (h ▸ right_mem_affineSpan_pair _ _ _)
  fin_cases i <;> fin_cases j <;> simp_all [fromP,toP,v₀,v₁,v₂,v₃,eqn]

private theorem distinct (i:Fin 4) : fromP i≠toP i := by
  intro h; have a:=congrFun h 0; have b:=congrFun h 1
  fin_cases i <;> norm_num [fromP,toP,v₀,v₁,v₂,v₃] at *

def grid : LineGrid (Fin 4) where
  len _ := 1
  support := lines
  site k i := ![fromP k,toP k] i
  injFlag := by
    rintro ⟨k,i⟩ ⟨l,j⟩ he
    have hk:=line_inj (congrArg Prod.fst he); change k=l at hk; subst l
    have h:=congrArg Prod.snd he
    have h' : i=j := by
      fin_cases i <;> fin_cases j <;> first | rfl | exact (distinct _ h).elim | exact (distinct _ h.symm).elim
    subst j; rfl
  lineEq k j := by fin_cases j; rfl

def square (a:Segment→SU2) := Infinite.ordered 4 (fun i=>a (fromP i,toP i))
theorem square_haar : MeasurePreserving square law H := by
  let idx : Fin 4 ↪ grid.Atom := ⟨fun i=>⟨i,(0:Fin 1)⟩,fun _ _ h=>congrArg Sigma.fst h⟩
  have h:=grid.select_haar idx (fun _=>false)
  exact (Infinite.ordered_Haar 3).comp h

def scale (r:ℝ) (hr:r≠0) : Point ≃ᵃ[ℝ] Point :=
  (LinearEquiv.smulOfNeZero ℝ Point r hr).toAffineEquiv

def sq (r:ℝ) (a:Segment→SU2) :=
  square fun e=>a (r • e.1,r • e.2)

theorem sq_law (r:ℝ) (hr:r≠0) : MeasurePreserving (sq r) law H :=
  square_haar.comp (affine_invariance (scale r hr))

theorem shrinks (v:Point) : Tendsto (fun n:ℕ=>(2:ℝ)⁻¹^n • v) atTop (𝓝 0) := by
  have h:=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(2:ℝ)⁻¹) (by norm_num)
  simpa using h.smul_const v

#print axioms square_haar
#print axioms sq_law
end
end LQG.Canonical.Plaquette.Embedded
