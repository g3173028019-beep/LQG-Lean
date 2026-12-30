import LQG.Canonical.HLLActualVertexVolumeGauge
import LQG.Canonical.HLLActualCloverCovariance
import Mathlib.Data.ZMod.Basic

/-! The actual finite periodic cubic lattice used in the HLL formulas:
one edge in every positive Cartesian direction, six oriented germs
at each vertex, and the exact four corrected oriented plaquette steps
for each ordered pair. The local AL tangents are outward ±Cartesian
rays, with all nonincident actual edges as zero spectators. -/
namespace LQG.Canonical.HLLActualCubicTorus
open LQG.Kinematics LQG.Kinematics.Graph
open LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualCloverCovariance LQG.Canonical.HLLActualVertexVolumeGauge
noncomputable section
attribute [local instance] Classical.decEq
variable (N : ℕ) [NeZero N]
abbrev Vtx := Fin 3 → ZMod N
abbrev Edge := Vtx N × Fin 3

def delta (d : Dir) : Vtx N := fun i => if i=d.1 then (if d.2 then 1 else -1) else 0
def opposite (d : Dir) : Dir := (d.1,!d.2)

theorem delta_opposite (d : Dir) : delta N (opposite d) = -delta N d := by
  funext i
  rcases d with ⟨j,b⟩
  cases b <;> by_cases h : i=j <;> simp [delta,opposite,h]

def graph : Graph (Vtx N) (Edge N) :=
  ⟨Prod.fst,fun e => e.1 + delta N (e.2,true)⟩

def step (v : Vtx N) (d : Dir) : (graph N).Step v (v+delta N d) := by
  rcases d with ⟨i,b⟩
  cases b with
  | true => exact .fwd (v,i)
  | false =>
    have he : (graph N).target (v+delta N (i,false),i) = v := by
      change v+delta N (i,false)+delta N (i,true) = v
      have hd : delta N (i,false) = -delta N (i,true) := delta_opposite N (i,true)
      rw [hd,add_assoc,neg_add_cancel,add_zero]
    exact cast (congrArg (fun a => (graph N).Step a (v+delta N (i,false))) he)
      (Step.bwd (Γ:=graph N) (v+delta N (i,false),i))

def square (v : Vtx N) (d e : Dir) : Square (graph N) v where
  q := v+delta N d
  r := v+delta N d+delta N e
  s := v+delta N e
  e₁ := step N v d
  e₂ := step N (v+delta N d) e
  e₃ := by
    have h : (v+delta N d+delta N e)+delta N (opposite d) = v+delta N e := by
      rw [delta_opposite]
      abel
    exact cast (congrArg ((graph N).Step (v+delta N d+delta N e)) h)
      (step N (v+delta N d+delta N e) (opposite d))
  e₄ := by
    have h : (v+delta N e)+delta N (opposite e) = v := by
      rw [delta_opposite]
      abel
    exact cast (congrArg ((graph N).Step (v+delta N e)) h)
      (step N (v+delta N e) (opposite e))

def clover : Clover (graph N) where
  dst v d := v+delta N d
  step := step N
  square := square N

/-- Actual Cartesian tangent of a positive-axis link. -/
def axisVec (i : Fin 3) : LQG.Geometry.FluxTetrahedron.V :=
  fun j => if j=i then 1 else 0

def tangent (v : Vtx N) (e : Edge N) : LQG.Geometry.FluxTetrahedron.V :=
  if (graph N).source e=v then axisVec e.2
  else if (graph N).target e=v then -axisVec e.2 else 0

def geom : VertexTangents (graph N) where
  tangent := tangent N
  incident v e h := by
    by_contra hn
    push_neg at hn
    exact h (by simp [tangent,hn.1,hn.2])

theorem delta_pos_nonzero (hN : 1<N) (i : Fin 3) : delta N (i,true) ≠ 0 := by
  intro hc
  have h := congrArg (fun a : Vtx N => a i) hc
  haveI : Fact (1<N) := ⟨hN⟩
  have hn : (1 : ZMod N) ≠ 0 := one_ne_zero
  apply hn
  simpa [delta] using h

theorem no_self_loop (hN : 1<N) (e : Edge N) :
    (graph N).target e ≠ (graph N).source e := by
  intro hc
  apply delta_pos_nonzero N hN e.2
  have h : e.1+delta N (e.2,true) = e.1+0 := by simpa [graph] using hc
  exact add_left_cancel h

theorem tangent_forward (v : Vtx N) (i : Fin 3) :
    tangent N v (v,i) = axisVec i := by simp [tangent,graph]

theorem tangent_backward (hN : 1<N) (v : Vtx N) (i : Fin 3) :
    tangent N v (v+delta N (i,false),i) = -axisVec i := by
  have hd : delta N (i,false) = -delta N (i,true) := delta_opposite N (i,true)
  have htarget : (graph N).target (v+delta N (i,false),i)=v := by
    change v+delta N (i,false)+delta N (i,true) = v
    rw [hd,add_assoc,neg_add_cancel,add_zero]
  have hsource : (graph N).source (v+delta N (i,false),i) ≠ v := by
    intro h
    exact no_self_loop N hN _ (htarget.trans h.symm)
  simp [tangent,htarget,hsource]

#print axioms square
#print axioms no_self_loop
#print axioms tangent_forward
#print axioms tangent_backward
end
end LQG.Canonical.HLLActualCubicTorus
