import LQG.Canonical.VarNestedConeClass
/-! The all-depth chirality statement is not vacuous: every finite
choice of axes occurs, including arbitrarily many axis switches. Unit
lengths are formed from the positive square root in the Euclidean
metric chart. No independence/uniform-angle assumptions are made. -/
namespace LQG.Canonical.VarReadout.Cofactor
open Lean.Grind Std Reg
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
structure Roots (R:Type)[Field R][LE R] where
  f:R→R
  nonneg:∀a,0≤a→0≤f a
  sq:∀a,0≤a→(f a)^2=a

private theorem inv_pos {a:R}(p:0<a):0<a⁻¹:=by
  have u:=Field.mul_inv_cancel (Preorder.ne_of_gt p)
  apply Classical.byContradiction;intro h
  have j:=OrderedRing.mul_nonneg (Std.le_of_lt p) (show 0≤ -a⁻¹ by grind);grind
theorem choose_move (S:Roots R)(F:Frame R)(H:Geom F)(mp:0<F.m)(mk:F.m≤F.K)(i:Ray):
     ∃G:Frame R,Nonempty (Move F G i):=by
  let s:=F.m*(256*F.K)⁻¹
  have kp:0<256*F.K:=by grind
  have sid:256*F.K*s=F.m:=by
    have a:=congrArg (fun z:R=>z*F.m) (Field.mul_inv_cancel (Preorder.ne_of_gt kp))
    unfold s;grind
  have sp:=OrderedRing.mul_pos mp (inv_pos kp)
  have ss:s≤1:=by
    apply Classical.byContradiction;intro n
    have p:=OrderedRing.mul_pos kp (show 0<s-1 by grind);grind
  let c:=fun j=>dot (F.rays i) (F.rays j)
  let l:=fun j=>S.f (1+s^2*(1-(c j)^2))
  let t:=fun j=>(l j)⁻¹
  have v(j):0<1+s^2*(1-(c j)^2):=by
    have b:box (c j) 1:=dot_bounded _ _ (H.units i) (H.units j)
    unfold box at b
    have p:=OrderedRing.mul_nonneg (show 0≤1-c j by grind) (show 0≤1+c j by grind)
    have z:=OrderedRing.mul_nonneg (show 0≤s^2 from OrderedRing.sq_nonneg) (show 0≤1-(c j)^2 by grind)
    grind
  have root(j):(l j)^2=1+s^2*(1-(c j)^2):=S.sq _ (Std.le_of_lt (v j))
  have lp(j):0<l j:=by
    have nn:=S.nonneg _ (Std.le_of_lt (v j));have u:=root j;have p:=v j
    change 0≤l j at nn;apply Classical.byContradiction;intro n
    have z:l j=0:=by grind
    rw [z] at u;grind
  have hi:=congrArg (fun z:R=>z*F.m) (Field.mul_inv_cancel (show (2:R)≠0 by grind))
  let G:Frame R:=⟨child s i F.rays c t,weight s i F.coef c l,(2:R)⁻¹*F.m,8*F.K⟩
  exact ⟨G,⟨⟨s,c,l,t,sp,ss,by grind,fun _=>rfl,root,lp,
       fun j=>Field.mul_inv_cancel (Preorder.ne_of_gt (lp j)),rfl,rfl,by dsimp [G];grind,rfl⟩⟩⟩

inductive Trace (F:Frame R)(axes:Nat→Ray):Nat→Frame R→Prop
| zero {G:Frame R}(T:Move F G (axes 0)):Trace F axes 0 G
| succ {J G:Frame R}{n:Nat}(h:Trace F axes n J)(T:Move J G (axes (n+1))):Trace F axes (n+1) G
theorem forget {F G:Frame R}{axes:Nat→Ray}{n:Nat}(tr:Trace F axes n G):History (axes 0) F n G:=by
  induction tr with
  | zero T=>exact .start T
  | succ old T ih=>exact .push _ ih T

theorem realizable (S:Roots R)(F:Frame R)(H:Geom F)(mp:0<F.m)
     (seed:∀j,F.m≤F.coef j ∧ F.coef j≤F.K)(axes:Nat→Ray)(n:Nat):
     ∃G:Frame R,Trace F axes n G ∧ Geom G ∧
        (∃t:R,(t=1 ∨ t= -1) ∧ ∀j,orient (minor G.rays j)=signRead (axes 0) j t) ∧
        (four (fun j=>orient (minor G.rays j)))^2=4:=by
   have ex(k):∃J:Frame R,Trace F axes k J:=by
     induction k with
     | zero=>
        obtain ⟨G,⟨T⟩⟩:=choose_move S F H mp (Std.le_trans (seed .a).1 (seed .a).2) (axes 0)
        exact ⟨G,.zero T⟩
     | succ n ih=>
        obtain ⟨J,h⟩:=ih
        have v:=every_depth H mp seed (forget h)
        have sm:=v.2.sign (axes 0);have mx:=v.2.bounded (axes 0)
        simp only [signRead,ite_true] at sm
        have cap:J.m≤J.K:=by unfold box at mx;grind
        obtain ⟨G,⟨T⟩⟩:=choose_move S J v.1 v.2.margin cap (axes (n+1))
        exact ⟨G,.succ h T⟩
   obtain ⟨G,tr⟩:=ex n
   exact ⟨G,tr,(every_depth H mp seed (forget tr)).1,
            actual_chirality H mp seed (forget tr),effective_AL_squared H mp seed (forget tr)⟩
#print axioms choose_move
#print axioms realizable
end LQG.Canonical.VarReadout.Cofactor
