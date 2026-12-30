import LQG.Kinematics.AnchoredOrbitFibers
import Mathlib.Algebra.DirectSum.Module
/-! Exact Hilbert target after the spatial constraint: one copy of the
residual-invariant Gauss intertwiner fiber for each geometric color
orbit. The kinematic cylindrical test domain is dense, its expansion is
faithful, and *every* target fiber, not just an unspecified image, occurs. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
open PL MeasureTheory
open scoped DirectSum
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
abbrev Test:=⨁n:Pin.Color,block n
def atom (n:Pin.Color) (x:block n):Test:=DirectSum.of (fun k:Pin.Color=>↥(block k)) n x
def synth:Test→ₗ[ℂ]SpinChart.fixed:=DirectSum.toModule ℂ Pin.Color SpinChart.fixed (fun n=>(block n).subtype)
def rig:Test→ₗ[ℂ]Physical:=DirectSum.toModule ℂ Pin.Color Physical (fun n=>(transfer n).comp (block n).subtype)
theorem kin_atom (n:Pin.Color) (x:block n):synth (atom n x)=x.val:=DirectSum.toModule_lof .. 
theorem rig_atom (n:Pin.Color) (x:block n):rig (atom n x)=transfer n x.val:=DirectSum.toModule_lof ..
theorem recover (n:Pin.Color) (w:Test):(block n).orthogonalProjectionOnto (synth w)=w n:=by
  induction w using DirectSum.induction_on with
  | zero=>simp
  | add a b ha hb=>rw [map_add,map_add,ha,hb];rfl
  | of m v=>
    change (block n).orthogonalProjectionOnto (synth (atom m v))=_;rw [kin_atom]
    by_cases c:m=n
    · subst m;rw [DirectSum.of_eq_same];exact (block n).orthogonalProjectionOnto_mem_subspace_eq_self v
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm c)]
      apply Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      exact ((block n).mem_orthogonal v.val).mpr (fun u hu=>perpendicular (Ne.symm c) hu v.property)
theorem unique:Function.Injective synth:=by
  intro a b h;apply DFinsupp.ext;intro n;rw [←recover n a,←recover n b,h]
theorem kinematic_dense:(LinearMap.range synth).topologicalClosure=⊤:=by
  have inc:Submodule.span ℂ (Set.range Pin.ket)≤LinearMap.range synth:=by
    apply Submodule.span_le.mpr;rintro _ ⟨⟨n,i⟩,rfl⟩
    exact ⟨atom n ⟨Pin.ket ⟨n,i⟩,contains_ket n i⟩,kin_atom ..⟩
  exact top_unique (Pin.total ▸ Submodule.topologicalClosure_mono inc)
theorem physical_complete:(LinearMap.range rig).topologicalClosure=⊤:=by
  apply top_unique;intro x _
  have lift (o:Class):lp.single 2 o (x o)∈LinearMap.range rig:=by
    let w:block (ref o):=⟨(x o).val,(x o).property.1⟩
    exact ⟨atom (ref o) w,(rig_atom ..).trans (fiber_lifts o (x o))⟩
  apply (LinearMap.range rig).isClosed_topologicalClosure.mem_of_tendsto (lp.hasSum_single (p:=2) (by norm_num) x)
  exact Filter.Eventually.of_forall (fun s=>(LinearMap.range rig).le_topologicalClosure ((LinearMap.range rig).sum_mem (fun o _=>lift o)))
def changeBlock (F:G) (n:Pin.Color):block n→ₗ[ℂ]block (F•n):=((gauss F).toLinearMap.comp (block n).subtype).codRestrict _ (fun x=>block_moves F n x.property)
def shiftPacket (F:G):Test→ₗ[ℂ]Test:=DirectSum.toModule ℂ Pin.Color Test (fun n=>(DirectSum.lof ℂ Pin.Color (fun k:Pin.Color=>↥(block k)) (F•n)).comp (changeBlock F n))
theorem moves_atom (F:G) (n:Pin.Color) (x:block n):shiftPacket F (atom n x)=atom (F•n) (changeBlock F n x):=DirectSum.toModule_lof ..
theorem actual_move (F:G) (p:Test):synth (shiftPacket F p)=gauss F (synth p):=by
  induction p using DirectSum.induction_on with
  | zero=>simp
  | of n x=>change synth (shiftPacket F (atom n x))=gauss F (synth (atom n x));rw [moves_atom,kin_atom,kin_atom];rfl
  | add p q hp hq=>simp only [map_add,hp,hq]
theorem invariant (F:G) (p:Test):rig (shiftPacket F p)=rig p:=by
  induction p using DirectSum.induction_on with
  | zero=>simp
  | of n x=>change rig (shiftPacket F (atom n x))=rig (atom n x);rw [moves_atom,rig_atom,rig_atom];exact transfer_move .. 
  | add p q hp hq=>simp only [map_add,hp,hq]
def physicalForm (u v:Test):ℂ:=inner ℂ (rig u) (rig v)
theorem null (u:Test):physicalForm u u=0 ↔ ∀o:Class,(rig u) o=0:=by
  rw [physicalForm,inner_self_eq_zero];constructor
  · intro h o;rw [h];rfl
  · intro h;apply lp.ext;exact funext h
#print axioms unique
#print axioms kinematic_dense
#print axioms physical_complete
#print axioms actual_move
#print axioms invariant
end LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
