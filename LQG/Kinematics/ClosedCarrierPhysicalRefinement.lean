import LQG.Kinematics.ClosedCarrierLatticeHolonomy
/-! Genuine nonuniform graph refinement on a circle: independently many
fine oriented links may lie between different pairs of coarse vertices.
Read each coarse label as the ordered product on its own fine subpath.
Composition of such projections, reversal, and all closed-loop readings
then commute *pointwise*; no probability or on-shell assumption enters. -/
namespace LQG.Kinematics.ClosedCarrier.CyclicWord
universe u
open Laws
variable {G : Type u} [One G] [Mul G] [Inv G] [Laws G]

def between (B : Int → G) (s t : Int) : G := eval B s (normal (t-s))
theorem eval_between (B : Int → G) (s : Int) (w : Word) :
    eval B s w=between B s (s+disp w) := by
  unfold between;rw [show s+disp w-s=disp w by omega]
  exact eval_deform B (normalized w) s
theorem between_same (B : Int→G) (s : Int) : between B s s=1 := by
  unfold between;rw [Int.sub_self];rfl
theorem between_cut (B : Int→G) (s r t : Int) : between B s r*between B r t=between B s t := by
  let l:=normal (r-s);let u:=normal (t-r)
  have d : disp (l++u)=t-s := by simp only [disp_append,l,u,disp_normal];omega
  have h:=eval_between B s (l++u)
  rw [eval_append,show disp l=r-s from disp_normal _,show s+(r-s)=r by omega,d,show s+(t-s)=t by omega] at h
  exact h
theorem between_reverse (B : Int→G) (s t : Int) : (between B s t)⁻¹=between B t s := by
  apply inverse_of_product_one;rw [between_cut,between_same]

/-- The lift q sends the coarse vertex s to its actual fine vertex q(s).
No global uniformity, preferred seam, or monotonicity is used in the
algebraic projection. Ordinary subdivisions are the increasing lifts. -/
def project (B : Int→G) (q : Int→Int) (s : Int) : G := between B (q s) (q (s+1))
theorem refined_read (B : Int→G) (q : Int→Int) (s : Int) (w : Word) :
    eval (project B q) s w=between B (q s) (q (s+disp w)) := by
  induction w generalizing s with
  | nil=>simp only [eval,disp,Int.add_zero,between_same]
  | cons b w ih=>
    rw [eval,ih,disp,←Int.add_assoc]
    apply Eq.trans _ (between_cut B (q s) (q (s+sign b)) (q ((s+sign b)+disp w)))
    congr 1
    cases b with
    | true=>rfl
    | false=>
      change (between B (q (s-1)) (q (s-1+1)))⁻¹=between B (q s) (q (s+(-1)))
      rw [show s-1+1=s by omega,show s+(-1)=s-1 by omega,between_reverse]
theorem projects_between (B : Int→G) (q : Int→Int) (s t : Int) :
    between (project B q) s t=between B (q s) (q t) := by
  rw [between,refined_read,disp_normal,show s+(t-s)=t by omega]
theorem successive_refinements (B : Int→G) (q r : Int→Int) :
    project (project B r) q=project B (r ∘ q) := by
  funext s;exact projects_between B r _ _

/-- A once-around circuit of the coarse lattice reads the full fine
monodromy, to the orientation sign, even for a very nonuniform subdivision.
All windings and all coarse backtracks are allowed. -/
theorem actual_refinement {N M : Nat} (pos : 0<M) (A : Fin M→G)
    (q : Int→Int) (degree : Int)
    (period : ∀ (s k : Int),q (s+k*N)=q s+(degree*k)*M)
    (s : Int) (w : Word) (closed : Closed N w) :
    eval (project (bank M pos A) q) s w =
      deckPower (circuit M pos A (q s) 1) (degree*winding N w) := by
  let k:=winding N w
  have d : disp w=k*N := (display closed).trans (Int.mul_comm ..)
  let t:=degree*k
  have hh:Closed M (normal (t*M)) := (realizes M pos t).1
  have hr:=actual_winding M pos A (q s) _ hh
  rw [(realizes M pos t).2] at hr
  rw [refined_read,d,period]
  change between (bank M pos A) (q s) (q s+t*M)=_
  rw [between,show q s+t*M-q s=t*M by omega]
  exact hr
#print axioms refined_read
#print axioms successive_refinements
#print axioms actual_refinement
end LQG.Kinematics.ClosedCarrier.CyclicWord
