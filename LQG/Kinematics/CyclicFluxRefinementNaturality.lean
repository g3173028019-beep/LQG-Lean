import LQG.Kinematics.ClosedCarrierFinitePunctures
/-! Flux and nonuniform graph refinement commute at retained punctures.
If a puncture lies inside a coarse link instead, a single-link action
depending only on that link exists iff the inserted group element is
central. The necessity is pointwise in two fine holonomies, hence it
cannot be repaired by assuming the coarse connection has a smooth
representative. -/
namespace LQG.Kinematics.ClosedCarrier.CyclicWord
universe u
open Laws
variable {G:Type u} [One G] [Mul G] [Inv G] [Laws G]
theorem between_agree (A B:Int→G) (s:Int) (n:Nat)
    (agree:∀i,s≤i→i<s+(n:Int)→A i=B i):
    between A s (s+n)=between B s (s+n):=by
  induction n with
  | zero=>simp only [Int.natCast_zero,Int.add_zero,between_same]
  | succ n ih=>
    let t:=s+(n:Int)
    have sh:s+(n+1:Nat)=t+1:=by dsimp [t];omega
    rw [sh,←between_cut A s t (t+1),←between_cut B s t (t+1),one_link,one_link]
    have a:between A s t=between B s t:=ih (fun i l r=>agree i l (by omega))
    rw [a,agree t (by dsimp [t];omega) (by dsimp [t];omega)]
theorem equal_on_interval (A B:Int→G) {s t:Int} (h:s≤t) (agree:∀i,s≤i→i<t→A i=B i):
    between A s t=between B s t:=by
  let n:Nat:=(t-s).toNat
  have e:s+(n:Int)=t:=by dsimp [n];omega
  simpa only [e] using between_agree A B s n (fun i l r=>agree i l (by omega))
/-- Endpoint convention: an inserted k at vertex j changes link
j−1→j by right multiplication by k⁻¹. The functions may be periodic
with any positive integer period; multiple sites need not share k. -/
def flagged (A:Int→G) (tag:Int→Bool) (k:Int→G) (s:Int):G:=
  if tag (s+1) then A s*(k (s+1))⁻¹ else A s

theorem terminal_only (A:Int→G) (tag:Int→Bool) (k:Int→G) (s t:Int) (strict:s<t)
    (inside:∀i,s<i→i<t→tag i=false):
    between (flagged A tag k) s t=
      if tag t then between A s t*(k t)⁻¹ else between A s t:=by
  have previous:between (flagged A tag k) s (t-1)=between A s (t-1):=by
    apply equal_on_interval _ _ (by omega)
    intro i lo hi
    simp only [flagged,inside (i+1) (by omega) (by omega),Bool.false_eq_true,ite_false]
  have edgeA (B:Int→G):between B (t-1) t=B (t-1):=by
    simpa only [show t-1+1=t by omega] using one_link B (t-1)
  rw [←between_cut (flagged A tag k) s (t-1) t,previous,edgeA,←between_cut A s (t-1) t,edgeA]
  cases h:tag t <;> simp only [flagged,show t-1+1=t by omega,h,Bool.false_eq_true,ite_false,ite_true,assoc]

/-- All retained punctures and independent profile values at once.
q can contain arbitrarily many fine links in each coarse edge. -/
theorem project_flux (A:Int→G) (tag:Int→Bool) (k:Int→G) (q:Int→Int)
    (strict:∀s,q s<q (s+1))
    (retained:∀s i,q s<i→i<q (s+1)→tag i=false):
    project (flagged A tag k) q=flagged (project A q) (tag∘q) (k∘q):=by
  funext s;exact terminal_only _ _ _ _ _ (strict s) (retained s)
theorem path_project_flux (A:Int→G) (tag:Int→Bool) (k:Int→G) (q:Int→Int)
    (strict:∀s,q s<q (s+1)) (retained:∀s i,q s<i→i<q (s+1)→tag i=false)
    (s:Int) (w:Word):
    eval (flagged (project A q) (tag∘q) (k∘q)) s w=
      between (flagged A tag k) (q s) (q (s+disp w)):=by
  rw [←project_flux A tag k q strict retained,refined_read]

/-- Sharp obstruction at an unresolved interior puncture, valid for
every group. Two fine configurations with the same coarse product
would need to produce different updated values unless k is central. -/
theorem unresolved_iff_central (k:G):
    (∃f:G→G,∀a b,f (a*b)=a*k*b) ↔ ∀g:G,k*g=g*k:=by
  constructor
  · rintro ⟨f,h⟩ g
    have left:=h (1:G) g;have right:=h g (1:G)
    simp only [unitL,unitR] at left right
    exact left.symm.trans right
  · intro h
    refine ⟨fun x=>x*k,fun a b=>?_⟩
    change (a*b)*k=(a*k)*b
    rw [assoc,assoc,h b]
#print axioms project_flux
#print axioms path_project_flux
#print axioms unresolved_iff_central
end LQG.Kinematics.ClosedCarrier.CyclicWord
