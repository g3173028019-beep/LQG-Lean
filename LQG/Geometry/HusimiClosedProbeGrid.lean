import LQG.Geometry.HusimiConicDivision
/-! (m+1)^2 finite single-spin coherent probes separate ALL complex
bidegree-(m,m) symbols. Shell j has only 2(m−j)+1 phases. Tensor the
grids for arbitrarily many unequal spins. Physical circles take Y=conj X;
different positive radii may be chosen in disjoint annuli per face. -/
namespace LQG.Geometry.HusimiClosedProbeGrid
open Lean.Grind Std LQG.Geometry.HusimiConicDivision LQG.Geometry.HusimiAngularInterpolation
open LQG.Geometry.VolumeEigenChannel (cancelF)
variable {R:Type} [Field R]
structure Cloud (R:Type) where
 t:R
 nodes:List (R×R)
def good (m:Nat) (c:Cloud R) :Prop:= c.t≠0 ∧ (c.nodes.map Prod.fst).Nodup ∧
 c.nodes.length=2*m+1 ∧ ∀p∈c.nodes,p.1*p.2=c.t

inductive Valid:Nat→List (Cloud R)→Prop
 | base (r:Cloud R) : good 0 r→Valid 0 [r]
 | step {m:Nat} {q:List (Cloud R)} (r:Cloud R) : good (m+1) r→
      (∀l∈q,l.t≠r.t)→Valid m q→Valid (m+1) (r::q)

def cost (c:List (Cloud R)):Nat:=(c.map (fun r=>r.nodes.length)).sum
theorem sample_count {m:Nat} {q:List (Cloud R)} (h:Valid m q):cost q=(m+1)^2 := by
 induction h with
 | base r g=>have e:=g.2.2.1;simp [cost,e]
 | step r g _ _ ih=>
   change r.nodes.length+_=_
   change _+cost _=_;rw [ih,g.2.2.1];simp only [Nat.pow_succ];grind

def sampled (q:List (Cloud R)) (p:R×R):Prop:=∃c∈q,p∈c.nodes
theorem unique {m:Nat} {q:List (Cloud R)} (V:Valid m q)
 {f:Biv R} (hb:Bound m f) (Z:∀p,sampled q p→f p.1 p.2=0):
 ∀x y,f x y=0 := by
 induction V generalizing f with
 | base r H=>
   obtain ⟨nz,nd,sz,on⟩:=H
   have ex:∃p,p∈r.nodes:=by cases eq:r.nodes with
                              | nil=>simp [eq] at sz
                              | cons p t=>exact ⟨p,by simp [eq]⟩
   obtain ⟨p,hp⟩:=ex
   have z:=Z p ⟨r,by simp,hp⟩
   intro x y;rw [zero_degree hb x y p.1 p.2,z]
 | @step m Q r H sep _ ih=>
   obtain ⟨nz,nd,sz,on⟩:=H
   obtain ⟨c,g,hg,D⟩:=HusimiConicDivision.split (m+1) r.t hb
   have row0 (p:R×R) (hp:p∈r.nodes):angular (m+1) c p.1 p.2=0 := by
    have z:=Z p ⟨r,by simp,hp⟩;have d:=D p.1 p.2;rw [on p hp] at d;grind
   have c0:=ring_unique (m+1) c r.t nz r.nodes nd (by omega) on row0
   have A0 (x y:R):angular (m+1) c x y=0:=by
    unfold angular
    have e:=sigma_eq (2*(m+1)+1) (fun j=>c j*mode (m+1) j x y) (fun _=>0) (by
       intro i hi;rw [c0 i (by omega)];grind)
    have zero (s:Nat):sigma s (fun _=> (0:R))=0 := by
      induction s with
      | zero=>rfl
      | succ i ih=>rw [sigma_succ,ih];grind
    exact e.trans (zero _)
   have small (p:R×R) (hp:sampled Q p):g p.1 p.2=0:=by
    obtain ⟨l,hl,pl⟩:=hp
    have allOn {q:List (Cloud R)} {k:Nat} (v:Valid k q):∀s∈q,∀e∈s.nodes,e.1*e.2=s.t:=by
      induction v with
      | base s h=>intro c hc;have eq:=List.mem_singleton.mp hc;subst c;exact h.2.2.2
      | step r h _ _ iv=>intro s hs;rcases List.mem_cons.mp hs with rfl|z;exact h.2.2.2;exact iv _ z
    have off:p.1*p.2≠r.t:=by rw [allOn (by assumption:Valid m Q) l hl p pl];exact sep l hl
    have z:=Z p ⟨l,.tail _ hl,pl⟩;have d:=D p.1 p.2;rw [A0] at d
    apply cancelF _ _ (p.1*p.2-r.t) (by grind);grind
   have g0:=ih (by simpa only [Nat.add_one_sub_one] using hg) small
   intro x y;rw [D,A0,g0];grind

abbrev Setup (R:Type):=Nat×List (Cloud R)
def admissible (sets:List (Setup R)):=∀s∈sets,Valid s.1 s.2
def productSample : List (Setup R)→List (R×R)→Prop
 | [],[]=>True | s::ss,p::ps=>sampled s.2 p ∧ productSample ss ps | _,_=>False
def sections : List (Setup R)→(List (R×R)→R)→Prop
 | [],_=>True
 | s::ss,f=>(∀v,Bound s.1 (fun x y=>f ((x,y)::v))) ∧ ∀p,sections ss (fun v=>f (p::v))

/-- Hence unequal products of magnetic coherent probes separate every
separately physical spin-degree symbol, including entangled input. -/
theorem tensor_unique (sets:List (Setup R)) (ok:admissible sets)
 (f:List (R×R)→R) (poly:sections sets f) (Z:∀v,productSample sets v→f v=0):
 ∀v,v.length=sets.length→f v=0 := by
 induction sets generalizing f with
 | nil=>intro v hv;have z:v=[]:=List.length_eq_zero_iff.mp hv;subst v;exact Z [] trivial
 | cons s ss ih=>
   intro v hv;cases v with
   | nil=>simp at hv
   | cons p t=>
    have valid:=ok s (by simp)
    have more:admissible ss:=fun j hj=>ok j (.tail _ hj)
    apply ih more (fun u=>f (p::u)) (poly.2 p) _ t (by simpa using hv)
    intro u U
    have z:=unique valid (poly.1 u) (fun b B=>Z (b::u) ⟨B,U⟩)
    exact z p.1 p.2
#print axioms sample_count
#print axioms unique
#print axioms tensor_unique
end LQG.Geometry.HusimiClosedProbeGrid
