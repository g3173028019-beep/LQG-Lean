import LQG.Canonical.VarTetra
import LQG.Canonical.SixGraspIdentity
/-! Embedded transverse regulator underlying the six special loops:
use the four tetrahedral unit rays and the open two-ray cones. Unique
nonnegative cone coordinates (with at least one missing ray) ensure
that loops in different wedges have disjoint interiors; no independent
holonomy is attributed to two copies of the same geometrical curve. -/
namespace LQG.Canonical.SpecialLoop.Tetra
noncomputable section
open Matrix Finset LQG.Geometry.FluxTetrahedron
open LQG.Canonical.VarTetra (edge inner)
open LQG.Canonical.SpecialLoop (wi wj distinctEnds)
def blend (c:Fin 4→ℝ):V:=∑i,c i •edge i
theorem paired (c:Fin 4→ℝ) (j:Fin 4):blend c ⬝ᵥedge j=(4/3)*c j-(1/3)*∑i,c i:=by
  have h(i:Fin 4):c i*(edge i ⬝ᵥedge j)=(if j=i then (4/3)*c i else 0)-(1/3)*c i:=by
    rw [LQG.Canonical.VarTetra.inner];by_cases a:i=j <;> simp [a,Ne.symm] <;>ring
  simp only [blend,sum_dotProduct,smul_dotProduct,smul_eq_mul,h,sum_sub_distrib,←Finset.mul_sum]
  simp
theorem sparse_unique (c d:Fin 4→ℝ) (hc:∀i,0≤c i) (hd:∀i,0≤d i)
    (cz:∃i,c i=0) (dz:∃i,d i=0) (h:blend c=blend d):c=d:=by
  have eq(i):=(paired c i).symm.trans ((congrArg (fun w:V=>w ⬝ᵥedge i) h).trans (paired d i))
  obtain ⟨p,hp⟩:=cz;obtain ⟨q,hq⟩:=dz
  funext i;linarith [eq p,eq q,eq i,hp,hq,hd p,hc q]
def coeff (d:Fin 6) (a b:ℝ) (i:Fin 4):ℝ:=(if wi d=i then a else 0)+(if wj d=i then b else 0)
def spare:Fin 6→Fin 4:=![2,1,1,0,0,0]
theorem missing (d:Fin 6):wi d≠spare d ∧ wj d≠spare d:=by fin_cases d <;>decide
theorem sparse (d:Fin 6) (a b:ℝ):∃i,coeff d a b i=0:=⟨spare d,by simp [coeff,(missing d).1,(missing d).2]⟩
theorem positive_coordinates (d:Fin 6) {a b:ℝ} (ha:0<a) (hb:0<b) (i:Fin 4):
    0<coeff d a b i ↔ wi d=i ∨ wj d=i:=by
  by_cases x:wi d=i <;> by_cases y:wj d=i <;> simp [coeff,x,y,ha,hb,add_pos ha hb]
theorem nonnegative (d:Fin 6) (a b:ℝ) (ha:0≤a) (hb:0≤b) (i:Fin 4):
    0≤coeff d a b i:=by unfold coeff;split_ifs <;>linarith
theorem face_identified (d e:Fin 6)
    (h:∀i:Fin 4,(wi d=i ∨ wj d=i)↔(wi e=i ∨ wj e=i)):d=e:=by
  let P(d:Fin 6):Finset (Fin 4):={wi d,wj d}
  have he:P d=P e:=by ext i;simpa [P,eq_comm] using h i
  have inject : Function.Injective P:=by decide +revert
  exact inject he
def A(t:ℝ):ℝ:=t*(1-t)^2
def B(t:ℝ):ℝ:=t^2*(1-t)
def γ (d:Fin 6) (t:ℝ):V:=blend (coeff d (A t) (B t))
theorem interior_pos {t:ℝ} (h:t∈Set.Ioo 0 1):0<A t ∧ 0<B t:=by
  have a:=h.1;have b:=sub_pos.mpr h.2;constructor <;>simp only [A,B] <;>positivity
theorem disjoint_interiors {d e:Fin 6} (ne:d≠e) {t s:ℝ}
    (ht:t∈Set.Ioo 0 1) (hs:s∈Set.Ioo 0 1):γ d t≠γ e s:=by
  intro h;obtain ⟨a,b⟩:=interior_pos ht;obtain ⟨x,y⟩:=interior_pos hs
  have c:=sparse_unique _ _ (nonnegative d _ _ a.le b.le) (nonnegative e _ _ x.le y.le)
    (sparse d _ _) (sparse e _ _) h
  apply ne;apply face_identified;intro i
  rw [←positive_coordinates d a b,←positive_coordinates e x y,congrFun c i]
#print axioms sparse_unique
#print axioms disjoint_interiors
end
end LQG.Canonical.SpecialLoop.Tetra
