import LQG.Canonical.SpecialLoopTetrahedron
import LQG.Kinematics.HaarRefinement
/-! Actual geometry of the six loops used for the joint column. The
chosen cubic loops have the prescribed first-order tangencies, are
simple away from the common vertex, and cannot hit any incident ray
in their interior. Splitting each at its midpoint thus gives two
independent graph edges per loop; their SU(2) product has the required
Haar law. -/
namespace LQG.Canonical.SpecialLoop.Tetra
noncomputable section
open Matrix Finset MeasureTheory LQG.Geometry.FluxTetrahedron
open LQG.Canonical.VarTetra (edge)
open LQG.Canonical.SpecialLoop (wi wj distinctEnds)
open LQG.Kinematics.Graph (SU2 H graphHaar contract)
theorem face_formula (d:Fin 6) (a b:ℝ):blend (coeff d a b)=a •edge (wi d)+b •edge (wj d):=by
  simp only [blend,coeff,add_smul,sum_add_distrib,ite_smul,zero_smul]
  simp
theorem endpoints (d:Fin 6):γ d 0=0 ∧ γ d 1=0:=by
  simp [γ,face_formula,A,B]
theorem curve_analytic (d:Fin 6) (t:ℝ):AnalyticAt ℝ (γ d) t:=by
  rw [show γ d=(fun t=>A t •edge (wi d)+B t •edge (wj d)) from funext (fun t=>face_formula d _ _)]
  unfold A B;fun_prop
theorem tangents (d:Fin 6):
    HasDerivAt (γ d) (edge (wi d)) 0 ∧ HasDerivAt (γ d) (-edge (wj d)) 1:=by
  have h(t:ℝ):HasDerivAt (γ d)
      (((1-t)^2-2*t*(1-t)) •edge (wi d)+(2*t*(1-t)-t^2) •edge (wj d)) t:=by
    have m:= (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
    have x:HasDerivAt A ((1-t)^2-2*t*(1-t)) t:=by
      convert (hasDerivAt_id t).mul (m.pow 2) using 1 <;> first |rfl|(simp only [Pi.pow_apply,Pi.sub_apply,id_eq];ring)
    have y:HasDerivAt B (2*t*(1-t)-t^2) t:=by
      convert ((hasDerivAt_id t).pow 2).mul m using 1 <;> first |rfl|(simp only [Pi.pow_apply,Pi.sub_apply,id_eq];ring)
    rw [show γ d=(fun s=>A s •edge (wi d)+B s •edge (wj d)) from funext (fun s=>face_formula d _ _)]
    exact (x.smul_const (edge (wi d))).add (y.smul_const (edge (wj d)))
  constructor
  · simpa using h 0
  · simpa using h 1
def solo (k:Fin 4) (a:ℝ) (j:Fin 4):ℝ:=if k=j then a else 0
theorem ray (k:Fin 4) (a:ℝ):blend (solo k a)=a •edge k:=by simp [blend,solo,ite_smul]
theorem ray_zero (k:Fin 4) (a:ℝ):∃s,solo k a s=0:=by
  by_cases h:k=0
  · exact ⟨1,by simp [solo,h]⟩
  · exact ⟨0,by simp [solo,h]⟩
theorem avoids_spokes (d:Fin 6) (k:Fin 4) {t r:ℝ} (ht:t∈Set.Ioo 0 1)
    (hr:0≤r):γ d t≠r •edge k:=by
  intro e;rw [←ray k r] at e
  obtain ⟨a,b⟩:=interior_pos ht
  have c:=sparse_unique _ _ (nonnegative d _ _ a.le b.le)
      (fun j=>by simp only [solo];split_ifs <;>linarith) (sparse d _ _) (ray_zero k r) e
  have unique (q:Fin 4) (hq:wi d=q ∨ wj d=q):q=k:=by
    have pos:0<coeff d (A t) (B t) q:=(positive_coordinates d a b q).2 hq
    rw [congrFun c q] at pos;by_contra h;simp [solo,Ne.symm h] at pos
  exact distinctEnds d ((unique _ (Or.inl rfl)).trans (unique _ (Or.inr rfl)).symm)
theorem injective_interior (d:Fin 6):Set.InjOn (γ d) (Set.Ioo 0 1):=by
  intro t ht s hs e
  obtain ⟨a,b⟩:=interior_pos ht;obtain ⟨x,y⟩:=interior_pos hs
  have c:=sparse_unique _ _ (nonnegative d _ _ a.le b.le) (nonnegative d _ _ x.le y.le)
      (sparse d _ _) (sparse d _ _) e
  have p:A t=A s:=by simpa [coeff,Ne.symm (distinctEnds d)] using congrFun c (wi d)
  have q:B t=B s:=by simpa [coeff,distinctEnds d] using congrFun c (wj d)
  have param(z:ℝ):z*(A z+B z)=B z:=by unfold A B;ring
  apply mul_right_cancel₀ (add_pos a b).ne'
  calc t*(A t+B t)=B t:=param t
       _=B s:=q
       _=s*(A t+B t):=by rw [p,q,param]
/-- Each split loop is contracted in path order; equality is of the full
joint probability measures, not just a claim of equal means. -/
theorem holonomy_law :
    MeasurePreserving (fun h:Fin 6→SU2×SU2=>fun d=>(h d).1*(h d).2)
      (Measure.pi fun _:Fin 6=>H.prod H) (graphHaar (Fin 6)):=
  LQG.Kinematics.Graph.graph_subdivide_haar
#print axioms curve_analytic
#print axioms tangents
#print axioms avoids_spokes
#print axioms injective_interior
#print axioms holonomy_law
end
end LQG.Canonical.SpecialLoop.Tetra
