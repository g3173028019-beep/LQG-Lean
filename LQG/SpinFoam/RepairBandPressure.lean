import LQG.SpinFoam.RepairMixedSidePressureAll
import LQG.SpinFoam.RepairMatchingAnchor

/-! Actual 24-flag physical incidence and its sum of the proved local
strict real gains. Radial log count and ordinary face weights use the
true original rank incidences, not independent per-vertex color sums. -/
namespace LQG.SpinFoam.RepairBandPressure
open Finset
open RepairMixedSidePressure RepairMatchingAnchor
open FiniteJSmallRadialComplement
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def radial0(t:Flag):ℕ:=t.1
def radial1(t:Flag):ℕ:=t.2.1
def radial2(t:Flag):ℕ:=t.2.2
def side0(t:Flag):PhysicalEdge:=(t.2.1,t.2.2)
def side1(t:Flag):PhysicalEdge:=(t.1,t.2.2)
def side2(t:Flag):PhysicalEdge:=(t.1,t.2.1)
def radiusSet : Finset ℕ := nodes.toFinset
def edgeSet : Finset PhysicalEdge := edges.toFinset

theorem sides_exact(t:Flag)(ht:t∈flagSet):
    sideSet t={side0 t,side1 t,side2 t} ∧
    side0 t≠side1 t ∧ side0 t≠side2 t ∧ side1 t≠side2 t := by
  have H:∀t∈flags,sideSet t={side0 t,side1 t,side2 t} ∧
    side0 t≠side1 t ∧ side0 t≠side2 t ∧ side1 t≠side2 t := by decide +kernel
  exact H t (by simpa [flagSet] using ht)

lemma sum_sides (t:Flag)(ht:t∈flagSet)(f:PhysicalEdge → ℝ):
    ∑e∈sideSet t,f e=f (side0 t)+f (side1 t)+f (side2 t) := by
  classical
  obtain ⟨h,ha,hb,hc⟩:=sides_exact t ht
  rw [h,sum_insert (by simp [ha,hb]),sum_pair hc,add_assoc]

theorem radial_each (u:ℕ)(hu:u∈radiusSet):
    ((flagSet.filter (fun t=>radial0 t=u)).card=6 ∧
      (flagSet.filter (fun t=>radial1 t=u)).card=0 ∧
      (flagSet.filter (fun t=>radial2 t=u)).card=0) ∨
    ((flagSet.filter (fun t=>radial0 t=u)).card=0 ∧
      (flagSet.filter (fun t=>radial1 t=u)).card=4 ∧
      (flagSet.filter (fun t=>radial2 t=u)).card=0) ∨
    ((flagSet.filter (fun t=>radial0 t=u)).card=0 ∧
      (flagSet.filter (fun t=>radial1 t=u)).card=0 ∧
      (flagSet.filter (fun t=>radial2 t=u)).card=6) := by
  have H:∀u∈nodes,
    ((flagSet.filter (fun t=>radial0 t=u)).card=6 ∧
      (flagSet.filter (fun t=>radial1 t=u)).card=0 ∧
      (flagSet.filter (fun t=>radial2 t=u)).card=0) ∨
    ((flagSet.filter (fun t=>radial0 t=u)).card=0 ∧
      (flagSet.filter (fun t=>radial1 t=u)).card=4 ∧
      (flagSet.filter (fun t=>radial2 t=u)).card=0) ∨
    ((flagSet.filter (fun t=>radial0 t=u)).card=0 ∧
      (flagSet.filter (fun t=>radial1 t=u)).card=0 ∧
      (flagSet.filter (fun t=>radial2 t=u)).card=6) := by decide +kernel
  exact H u (by simpa [radiusSet] using hu)

theorem genuine_radials(t:Flag)(ht:t∈flagSet):
    radial0 t∈radiusSet ∧ radial1 t∈radiusSet ∧ radial2 t∈radiusSet := by
  have H:∀t∈flags,radial0 t∈radiusSet ∧ radial1 t∈radiusSet ∧ radial2 t∈radiusSet := by decide +kernel
  exact H t (by simpa [flagSet] using ht)

lemma sum_radial_map (f:Flag → ℕ)(hf:∀t∈flagSet,f t∈radiusSet)(r:ℕ → ℝ):
    (∑t∈flagSet,r (f t)) =
      ∑u∈radiusSet,((flagSet.filter (fun t=>f t=u)).card:ℝ)*r u := by
  classical
  calc
    _ = ∑t∈flagSet,∑u∈radiusSet,if f t=u then r u else 0 := by
      apply sum_congr rfl;intro t ht
      simp [hf t ht]
    _ = ∑u∈radiusSet,∑t∈flagSet,if f t=u then r u else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl;intro u hu
      rw [←sum_filter]
      simp

/-- Exactly two logs per independent radial history: one label
dimension weight and one dyadic shell count. Rank one and three
occur six times, rank two four times. -/
theorem radial_cost_identity (r:ℕ → ℝ):
    (∑t∈flagSet,(r (radial0 t)/3+r (radial1 t)/2+r (radial2 t)/3)) =
      2*∑u∈radiusSet,r u := by
  rw [sum_add_distrib,sum_add_distrib,←sum_div,←sum_div,←sum_div,
    sum_radial_map radial0 (fun t ht=>(genuine_radials t ht).1),
    sum_radial_map radial1 (fun t ht=>(genuine_radials t ht).2.1),
    sum_radial_map radial2 (fun t ht=>(genuine_radials t ht).2.2),
    sum_div,sum_div,sum_div,←sum_add_distrib,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro u hu
  rcases radial_each u hu with h|h|h <;> rw [h.1,h.2.1,h.2.2] <;> push_cast <;> ring

lemma sum_edge_map (f:PhysicalEdge → ℝ):
    (∑t∈flagSet,∑ e∈sideSet t,f e)=2*∑e∈edgeSet,f e := by
  classical
  calc
    _ = ∑t∈flagSet,∑e∈edgeSet,if carries e t then f e else 0:=by
      apply sum_congr rfl;intro t ht
      exact sum_filter (s:=edgeSet) (p:=fun e=>carries e t) (f:=f)
    _ = ∑e∈edgeSet,∑t∈flagSet,if carries e t then f e else 0:=sum_comm
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl;intro e he
      rw [←sum_filter]
      simp [each_edge_two e he]

/-- Actual dimension logs including all ordinary and radial colors
and h of each true flag. The gains are the operator log bounds obtained
from the real ordered source/middle/sink maps. -/
def coordinates (r:ℕ → ℝ)(m n:PhysicalEdge → ℝ)(h:Flag → ℝ)
    (da db:Flag → Fin 3 → ℝ)(fa fb:Flag → ℝ)(t:Flag):X :=
  ![r (radial0 t),r (radial1 t),r (radial2 t),
    m (side0 t),m (side1 t),m (side2 t),
    n (side0 t),n (side1 t),n (side2 t),h t,
    da t 0,da t 1,da t 2,db t 0,db t 1,db t 2,fa t,fb t]

def wholeCost (r:ℕ → ℝ)(m n:PhysicalEdge → ℝ):ℝ :=
  2*(∑u∈radiusSet,r u)+(∑e∈edgeSet,(m e+n e))/2

def wholeSurplus (r:ℕ → ℝ)(m n:PhysicalEdge → ℝ)(h:Flag → ℝ):ℝ :=
  ∑t∈flagSet,(r (radial0 t)+r (radial1 t)+r (radial2 t)
      +(∑e∈sideSet t,m e)+(∑e∈sideSet t,n e)-2*h t)

theorem cost_exact (r:ℕ → ℝ)(m n:PhysicalEdge → ℝ)(h:Flag → ℝ)
    (da db:Flag → Fin 3 → ℝ)(fa fb:Flag → ℝ):
    (∑t∈flagSet,cost (coordinates r m n h da db fa fb t))=wholeCost r m n := by
  have hc(t:Flag)(ht:t∈flagSet):
    cost (coordinates r m n h da db fa fb t)=
      (r (radial0 t)/3+r (radial1 t)/2+r (radial2 t)/3)+
        ((∑e∈sideSet t,m e)+(∑e∈sideSet t,n e))/4 := by
    rw [sum_sides t ht m,sum_sides t ht n]
    simp [cost,coordinates]
    ring
  rw [sum_congr rfl hc,sum_add_distrib,radial_cost_identity,←sum_div,sum_add_distrib,
    sum_edge_map,sum_edge_map,wholeCost,sum_add_distrib]
  ring

theorem actual_band_strict (r:ℕ → ℝ)(m n:PhysicalEdge → ℝ)(h:Flag → ℝ)
    (da db:Flag → Fin 3 → ℝ)(fa fb:Flag → ℝ)(B:Flag → Branch)
    (g:∀t∈flagSet,Gains (coordinates r m n h da db fa fb t))
    (p:∀t∈flagSet,RepairMixedSidePressure.Polygon (coordinates r m n h da db fa fb t) (B t)):
    (∑t∈flagSet,gain (coordinates r m n h da db fa fb t))-wholeCost r m n
       ≥ 2*(∑t∈flagSet,h t)+wholeSurplus r m n h/96 := by
  have hi(t:Flag)(ht:t∈flagSet):
    gain (coordinates r m n h da db fa fb t)-cost (coordinates r m n h da db fa fb t) ≥ 
      2*h t+(r (radial0 t)+r (radial1 t)+r (radial2 t)
      +(∑e∈sideSet t,m e)+(∑e∈sideSet t,n e)-2*h t)/96 := by
    have hh:=strict_gain _ (B t) (g t ht) (p t ht)
    rw [sum_sides t ht m,sum_sides t ht n]
    simpa [surplus,coordinates,add_assoc] using hh
  have H:=sum_le_sum hi
  rw [sum_add_distrib,←mul_sum,←sum_div] at H
  have he:(∑t∈flagSet,(gain (coordinates r m n h da db fa fb t)-cost (coordinates r m n h da db fa fb t)))=
      (∑t∈flagSet,gain (coordinates r m n h da db fa fb t))-wholeCost r m n := by
    rw [sum_sub_distrib,cost_exact]
  rw [he] at H
  exact H

#print axioms radial_cost_identity
#print axioms actual_band_strict
end
end LQG.SpinFoam.RepairBandPressure
