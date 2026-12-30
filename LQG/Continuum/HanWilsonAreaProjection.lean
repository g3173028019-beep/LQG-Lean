import Std
/-! Evaluate the projected boundary of an actual 4-dimensional
plaquette chain (with multiplicities), not a flat-sheet restriction.
A mixed plaquette has parallel projected edges in opposite sides
which cancel in Z₂. On a connected periodic observation plane two
solutions with the same boundary differ by the entire plane. -/
namespace LQG.Continuum.WilsonSurface
abbrev Site (W H:Nat):=Fin (W+1)×Fin (H+1)
inductive Dir | x | y | z | t deriving DecidableEq
structure Face (W H:Nat) where
 origin : Site W H
 first : Dir
 second : Dir
def bump {n:Nat}(x:Fin (n+1)):Fin (n+1):=⟨(x.val+1)%(n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
theorem bump_inj {n:Nat}(x y:Fin (n+1)):bump x=bump y ↔ x=y:=by
 constructor
 · intro E;apply Fin.ext;have h:=congrArg Fin.val E
   change (x.val+1)%(n+1)=(y.val+1)%(n+1) at h
   have xx:=x.isLt;have yy:=y.isLt
   by_cases a:x.val+1=n+1 <;> by_cases b:y.val+1=n+1
   · omega
   · rw [a,Nat.mod_self,Nat.mod_eq_of_lt (by omega)] at h;omega
   · rw [b,Nat.mod_self,Nat.mod_eq_of_lt (by omega)] at h;omega
   · rw [Nat.mod_eq_of_lt (show x.val+1<n+1 by omega),Nat.mod_eq_of_lt (show y.val+1<n+1 by omega)] at h;omega
 · rintro rfl;rfl
def right {W H}(s:Site W H):Site W H:=(bump s.1,s.2)
def up {W H}(s:Site W H):Site W H:=(s.1,bump s.2)
@[simp] theorem right_eq {W H}(s v:Site W H):right s=right v ↔ s=v:=by
 cases s;cases v;simp [right,Prod.mk.injEq,bump_inj]
@[simp] theorem up_eq {W H}(s v:Site W H):up s=up v ↔ s=v:=by
 cases s;cases v;simp [up,Prod.mk.injEq,bump_inj]
def step {W H}(s:Site W H):Dir→Site W H
 | .x=>right s | .y=>up s | _=>s
def parallel:Dir→Dir→Bool | .x,.y=>true | .y,.x=>true | _,_=>false
def marked {W H}(f:Face W H)(s:Site W H):Bool:=parallel f.first f.second && decide (f.origin=s)
def oneEdge {W H}(target:Site W H)(dir:Dir)(v:Site W H)(i:Dir):Bool:=decide (i=dir ∧ v=target)
def boundary {W H}(f:Face W H)(target:Site W H)(dir:Dir):Bool:=
 oneEdge target dir f.origin f.first ^^ oneEdge target dir (step f.origin f.first) f.second ^^
 oneEdge target dir (step f.origin f.second) f.first ^^ oneEdge target dir f.origin f.second
theorem edge_x {W H}(f:Face W H)(s:Site W H):
 boundary f (up s) .x=(marked f s ^^ marked f (up s)):=by
 rcases f with ⟨v,i,j⟩;cases i <;> cases j <;>
  simp [boundary,oneEdge,step,marked,parallel,Bool.xor_comm,Bool.xor_left_comm,Bool.xor_assoc]
theorem edge_y {W H}(f:Face W H)(s:Site W H):
 boundary f (right s) .y=(marked f s ^^ marked f (right s)):=by
 rcases f with ⟨v,i,j⟩;cases i <;> cases j <;>
  simp [boundary,oneEdge,step,marked,parallel,Bool.xor_comm,Bool.xor_left_comm,Bool.xor_assoc]
def cover {W H}:List (Face W H)→Site W H→Bool
 | [],_=>false | f::fs,s=>marked f s ^^ cover fs s
def test {W H}:List (Face W H)→Site W H→Dir→Bool
 | [],_,_=>false | f::fs,s,i=>boundary f s i ^^ test fs s i
theorem proj_x {W H}(L:List (Face W H))(s:Site W H):
 test L (up s) .x=(cover L s ^^ cover L (up s)):=by
 induction L with
 | nil=>rfl
 | cons f fs ih=>simp [test,cover,edge_x,ih,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]
theorem proj_y {W H}(L:List (Face W H))(s:Site W H):
 test L (right s) .y=(cover L s ^^ cover L (right s)):=by
 induction L with
 | nil=>rfl
 | cons f fs ih=>simp [test,cover,edge_y,ih,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]
private theorem axis_const {n:Nat}(F:Fin (n+1)→Bool)(periodic:∀i,F (bump i)=F i)(i:Fin (n+1)):
 F i=F 0:=by
 have A:(k:Nat)→(hk:k<n+1)→F ⟨k,hk⟩=F 0:=by
   intro k;induction k with
   | zero=>intro _;rfl
   | succ k ih=>
      intro hk;have h:k<n+1:=by omega
      have e:bump (⟨k,h⟩:Fin (n+1))=⟨k+1,hk⟩:=Fin.ext (Nat.mod_eq_of_lt hk)
      rw [←e,periodic];exact ih h
 exact A i.val i.isLt
private theorem xor_switch (a b c d:Bool)(h:(a ^^ b)=(c ^^ d)): (b ^^ d)=(a ^^ c):=by decide +revert
private theorem xor_flat (a b:Bool):((a ^^ b)=false ↔ a=b) ∧ ((a ^^ b)=true ↔ a= !b):=by decide +revert
/-- No assumption about a minimizing surface or transverse translation
symmetry: the input is merely its actual projected edge-flux tests. -/
theorem sheet_or_complement {W H}(L:List (Face W H))(reference:Site W H→Bool)
 (hb:∀s,test L (up s) .x=(reference s ^^ reference (up s)))
 (vb:∀s,test L (right s) .y=(reference s ^^ reference (right s))):
 (∀s,cover L s=reference s) ∨ (∀s,cover L s= !(reference s)):=by
 let D:=fun s=>cover L s ^^ reference s
 have X(s):D (right s)=D s:=xor_switch _ _ _ _ ((proj_y L s).symm.trans (vb s))
 have Y(s):D (up s)=D s:=xor_switch _ _ _ _ ((proj_x L s).symm.trans (hb s))
 have K(s:Site W H):D s=D (0,0):=
   ((axis_const (fun u=>D (u,s.2)) (fun j=>X (j,s.2)) s.1)).trans
   (axis_const (fun u=>D (0,u)) (fun j=>Y (0,j)) s.2)
 cases e:D (0,0)
 · left;intro s;exact (xor_flat ..).1.mp ((K s).trans e)
 · right;intro s;exact (xor_flat ..).2.mp ((K s).trans e)
#print axioms proj_x
#print axioms sheet_or_complement
end LQG.Continuum.WilsonSurface
