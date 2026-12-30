import LQG.Geometry.ZeroSpinAreaConsistency
import LQG.Geometry.ActualVolume
import Mathlib.Order.WithBot

namespace LQG.Geometry.ZeroSpinVolumeConsistency
noncomputable section
open Matrix Finset
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.FluxTetrahedron (V)
open LQG.Geometry.ZeroSpinLeg
open LQG.Geometry.ZeroSpinAreaConsistency (extend_cfc)
variable {ι:Type} [Fintype ι] [LinearOrder ι]
local instance : LinearOrder (Option ι) := inferInstanceAs (LinearOrder (WithBot ι))
local instance (priority := 2000) optionLT : LT (Option ι) := inferInstanceAs (LT (WithBot ι))

theorem some_lt_some (i j:ι) : (some i:Option ι) < some j ↔ i<j := by change ((i:WithBot ι)<(j:WithBot ι)) ↔ i<j; exact WithBot.coe_lt_coe

theorem not_lt_none (i:Option ι) : ¬i < none := by change ¬ (show WithBot ι from i)<⊥; exact WithBot.not_lt_bot _

def embTriple : Triple ι ↪ Triple (Option ι) where
  toFun t:=(some t.1,some t.2.1,some t.2.2)
  inj' := by
    intro t u h
    apply Prod.ext
    · exact Option.some.inj (congrArg Prod.fst h)
    · apply Prod.ext
      · exact Option.some.inj (congrArg (fun t:Triple (Option ι)=>t.2.1) h)
      · exact Option.some.inj (congrArg (fun t:Triple (Option ι)=>t.2.2) h)

def extendT (T:ι→V) (t₀:V) : Option ι→V := fun i=>match i with | none=>t₀ | some j=>T j

theorem embedded_mem (t:Triple ι) (h:t∈triples (ι:=ι)) : embTriple t∈triples (ι:=Option ι) := by
  have ht:t.1<t.2.1 ∧ t.2.1<t.2.2 := (mem_filter.mp h).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  exact ⟨(some_lt_some _ _).mpr ht.1,(some_lt_some _ _).mpr ht.2⟩

theorem orientation_embed (T:ι→V) (t₀:V) (t:Triple ι) : orientation (extendT T t₀) (embTriple t)=orientation T t := rfl

theorem grasp_embed (n:ι→ℕ) (t:Triple ι) : grasp (geomLegs (addZero n)) (embTriple t)=extendOp n (grasp (geomLegs n) t) := by
  change grasp (geomLegs (addZero n)) (some t.1,some t.2.1,some t.2.2)=_
  simp only [grasp,some_flux,map_add,map_sub,map_mul]

theorem grasp_new_zero (n:ι→ℕ) (i j:Option ι) : grasp (geomLegs (addZero n)) (none,i,j)=0 := by simp only [grasp,none_flux,zero_mul,mul_zero,zero_add,sub_zero]

theorem excluded_grasp (n:ι→ℕ) (t:Triple (Option ι)) (ht:t∈triples (ι:=Option ι)) (hn:t∉(triples (ι:=ι)).map embTriple) : grasp (geomLegs (addZero n)) t=0 := by
  rcases t with ⟨a,b,c⟩
  cases a with
  | none=>exact grasp_new_zero n b c
  | some a=>
    have ht' : (some a:Option ι)<b ∧ b<c := (mem_filter.mp ht).2
    cases b with
    | none=>exact (not_lt_none _ ht'.1).elim
    | some b=>
      cases c with
      | none=>exact (not_lt_none _ ht'.2).elim
      | some c=>
        exfalso;apply hn
        apply mem_map.mpr
        refine ⟨(a,b,c),?_,rfl⟩
        exact mem_filter.mpr ⟨mem_univ _,(some_lt_some _ _).mp ht'.1,(some_lt_some _ _).mp ht'.2⟩

theorem Q_extension (n:ι→ℕ) (T:ι→V) (t₀:V) : actualQ (addZero n) (extendT T t₀)=extendOp n (actualQ n T) := by
  have hsub:(triples (ι:=ι)).map embTriple⊆triples (ι:=Option ι) := by
    intro t ht
    obtain ⟨s,hs,rfl⟩:=mem_map.mp ht
    exact embedded_mem s hs
  unfold actualQ raw
  change (∑t∈triples (ι:=Option ι),(orientation (extendT T t₀) t:ℂ) •grasp (geomLegs (addZero n)) t)=extendOp n (∑t∈triples (ι:=ι),(orientation T t:ℂ) •grasp (geomLegs n) t)
  rw [←Finset.sum_subset hsub (fun t ht hn=>by rw [excluded_grasp n t ht hn,smul_zero]),Finset.sum_map,map_sum]
  apply sum_congr rfl
  intro t _
  rw [orientation_embed,grasp_embed,extend_smul]

theorem spectral_extension (n:ι→ℕ) (T:ι→V) (t₀:V) (f:ℝ→ℝ) : cfc f (actualQ (addZero n) (extendT T t₀))=extendOp n (cfc f (actualQ n T)) := by rw [Q_extension,←extend_cfc n (actualQ n T) (LQG.Geometry.ActualVolume.herm n T)]

theorem volume_extension (κ:ℝ) (n:ι→ℕ) (T:ι→V) (t₀:V) : Vop κ (addZero n) (extendT T t₀)=extendOp n (Vop κ n T) := spectral_extension n T t₀ (shape κ)

theorem inverse_extension (κ:ℝ) (n:ι→ℕ) (T:ι→V) (t₀:V) : Vinv κ (addZero n) (extendT T t₀)=extendOp n (Vinv κ n T) := spectral_extension n T t₀ (fun r=>(shape κ r)⁻¹)

theorem volume_cylindrical (κ:ℝ) (n:ι→ℕ) (T:ι→V) (t₀:V) (v:SpinBasis n→ℂ) : Vop κ (addZero n) (extendT T t₀)*ᵥextendVec n v=extendVec n (Vop κ n T*ᵥv) := by rw [volume_extension,extend_action]

#print axioms Q_extension
#print axioms inverse_extension
#print axioms volume_cylindrical
end
end LQG.Geometry.ZeroSpinVolumeConsistency
