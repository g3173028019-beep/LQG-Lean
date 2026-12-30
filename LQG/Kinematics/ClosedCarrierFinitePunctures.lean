import LQG.Kinematics.ClosedCarrierCommutingSites
import LQG.Kinematics.ClosedCarrierPhysicalRefinement
/-! The abstract seam clock and single-crossing formula applied to a
real finite cyclic lattice, including its exceptional closing edge.
A point pulse acts on exactly the one incoming edge, not both adjacent
edges. Its operator on a path is still the transport of the modified
configuration, through any number of complete turns and retracings. -/
namespace LQG.Kinematics.ClosedCarrier.CyclicWord
universe u
open Laws
variable {G:Type u} [One G] [Mul G] [Inv G] [Laws G]
variable (N:Nat) (hn:0<N)
def base:Fin N:=⟨0,hn⟩
theorem between_periodic (A:Fin N→G) (s t k:Int):
    between (bank N hn A) (s+k*N) (t+k*N)=between (bank N hn A) s t:=by
  unfold between;rw [show t+k*N-(s+k*N)=t-s by omega,eval_deck]
def field (A:Fin N→G):Field (Fin N) G where
  hol x y n:=between (bank N hn A) x.val (y.val+n*N)
  unit x:=by rw [Int.zero_mul,Int.add_zero,between_same]
  glue x y z n m:=by
    have e:=between_periodic N hn A (y.val:Int) (z.val+m*N) n
    rw [←e,between_cut]
    congr 1;rw [Int.add_mul];omega
def successor (x:Fin N):Fin N:=if h:x.val+1<N then ⟨x.val+1,h⟩ else base N hn
def edge (F:Field (Fin N) G) (x:Fin N):G:=
  if x.val+1<N then F.hol x (successor N hn x) 0 else F.hol x (base N hn) 1
theorem one_link (B:Int→G) (i:Int):between B i (i+1)=B i:=by
  unfold between;rw [show i+1-i=1 by omega]
  change B i*1=B i;exact unitR _
theorem at_vertex (x:Fin N):vertex N hn (x.val:Int)=x:=by
  apply Fin.ext;change (((x.val:Int)%(N:Int)).toNat)=x.val
  rw [Int.emod_eq_of_lt (by omega) (by have hx:=x.isLt;omega)]
  rfl
theorem actual_edges (A:Fin N→G) (x:Fin N):edge N hn (field N hn A) x=A x:=by
  unfold edge;split
  next h=>
    simp only [field,successor,h,dif_pos,Int.zero_mul,Int.add_zero,Int.natCast_succ,one_link,bank,at_vertex]
  next h=>
    have eq:(N:Int)=x.val+1:=by have hx:=x.isLt;omega
    change between _ x.val (0+1*(N:Int))=_
    rw [Int.one_mul,Int.zero_add,eq,one_link]
    exact congrArg A (at_vertex N hn x)

def mark (p:Fin N) (hp:0<p.val):Field.Mark (Fin N) (base N hn) where
  site:=p
  after x:=decide (p.val≤x.val)
  before_seam:=by simp [base];omega
  atSite:=by simp
theorem marked_order {p q:Fin N} (hp:0<p.val) (hq:0<q.val) (pq:p.val<q.val):
    Field.Mark.Earlier (mark N hn p hp) (mark N hn q hq):=by
  constructor
  · change decide (q.val≤p.val)=false;simp;omega
  · change decide (p.val≤q.val)=true;simp;omega
  · intro x;change decide (q.val≤x.val)=true→decide (p.val≤x.val)=true;simp;omega

/-- On any ordering-compatible chart a return across the old seam
from after p to before p does not cross p itself, so no insertion. -/
theorem closing_silent {P:Type v} {b:P} (p:Field.Mark P b) (A:Field P G) (k:G) (x y:P)
    (hx:p.after x=true) (hy:p.after y=false):
    (p.insert k A).hol x y 1=A.hol x y 1:=by
  rw [(p.insert k A).normal b,A.normal b,p.new_frame,p.new_frame,p.new_cycle]
  simp only [Field.Mark.changed,hx,hy,ite_true,Bool.false_eq_true,ite_false,power_one,inv_mul,assoc,inv_left]
theorem exactly_one (A:Field (Fin N) G) (k:G) (p x:Fin N) (hp:0<p.val):
    edge N hn ((mark N hn p hp).insert k A) x=
      if x.val+1=p.val then edge N hn A x*k⁻¹ else edge N hn A x:=by
  let m:=mark N hn p hp
  unfold edge;by_cases interior:x.val+1<N
  · simp only [interior,ite_true];let y:=successor N hn x
    have yv:y.val=x.val+1:=by simp [y,successor,interior]
    by_cases hit:x.val+1=p.val
    · have same:y=p:=Fin.ext (yv.trans hit)
      have lo:m.after x=false:=by change decide (p.val≤x.val)=false;simp;omega
      have hi:m.after y=true:=same ▸ m.atSite
      rw [if_pos hit]
      change (m.insert k A).hol x y 0=A.hol x y 0*k⁻¹
      rw [m.positive_crossing _ _ _ _ lo hi,same]
      change A.hol x p 0*k⁻¹*A.hol p p 0=_
      rw [A.unit,unitR]
    · rw [if_neg hit];apply m.no_crossing
      change decide (p.val≤x.val)=decide (p.val≤y.val)
      have e:(p.val≤x.val) ↔ p.val≤y.val:=by omega
      by_cases h:p.val≤x.val
      · simp [h,e.mp h]
      · have f:¬p.val≤y.val:=fun g=>h (e.mpr g);simp [h,f]
  · simp only [interior,ite_false]
    have last:x.val+1=N:=by have hx:=x.isLt;omega
    have miss:x.val+1≠p.val:=by have hp':=p.isLt;omega
    rw [if_neg miss];apply closing_silent
    · change decide (p.val≤x.val)=true;simp;have hp':=p.isLt;omega
    · exact m.before_seam
#print axioms actual_edges
#print axioms exactly_one
end LQG.Kinematics.ClosedCarrier.CyclicWord
