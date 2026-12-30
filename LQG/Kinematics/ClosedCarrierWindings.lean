import Std
/-! Edge paths on an oriented cyclic lattice are genuine paths along
clockwise or anticlockwise links. We quotient only elementary
backtracks. Derive the integer winding invariant from those words;
the fundamental group of the ring is not assumed in defining them. -/
namespace LQG.Kinematics.ClosedCarrier.CyclicWord
abbrev Word := List Bool
def sign : Bool → Int | true=>1 | false=> -1
def disp : Word → Int | []=>0 | b::w=>sign b + disp w
def normal : Int → Word
  | .ofNat n=>List.replicate n true
  | .negSucc n=>List.replicate (n+1) false
inductive Deform : Word → Word → Prop where
  | refl (w) : Deform w w
  | cons (b) {u v} : Deform u v → Deform (b::u) (b::v)
  | back (b) (w) : Deform (b::(!b)::w) w
  | symm {u v} : Deform u v → Deform v u
  | trans {u v w} : Deform u v → Deform v w → Deform u w

theorem disp_append (u v : Word) : disp (u++v)=disp u+disp v := by
  induction u with
  | nil=>simp [disp]
  | cons b u ih=>simp only [List.cons_append,disp,ih,Int.add_assoc]
theorem disp_rep (b : Bool) (n : Nat) : disp (List.replicate n b)=(n:Int)*sign b := by
  induction n with
  | zero=>simp [disp]
  | succ n ih=>simp only [List.replicate_succ,disp,ih,Int.natCast_succ,Int.add_mul,Int.one_mul];omega
theorem disp_normal (z : Int) : disp (normal z)=z := by
  cases z with
  | ofNat n=>simp [normal,disp_rep,sign]
  | negSucc n=>simp [normal,disp_rep,sign,Int.negSucc_eq]
theorem sound {u v : Word} (h : Deform u v) : disp u=disp v := by
  induction h with
  | refl=>rfl
  | cons b _ ih=>simp only [disp,ih]
  | back b w=>cases b <;> simp [disp,sign] <;> omega
  | symm _ ih=>exact ih.symm
  | trans _ _ ih jk=>exact ih.trans jk
theorem step_normal (b : Bool) (z : Int) :
    Deform (b::normal z) (normal (sign b+z)) := by
  cases b with
  | true=>
    cases z with
    | ofNat n=>
      have h : sign true+Int.ofNat n=Int.ofNat (n+1) := by change 1+(n:Int)=(n:Int)+1;omega
      rw [h];exact Deform.refl _
    | negSucc n=>
      cases n with
      | zero=>
        have h : sign true+Int.negSucc 0=0 := by decide
        rw [h];exact Deform.back true []
      | succ n=>
        have h : sign true+Int.negSucc (n+1)=Int.negSucc n := by change 1+Int.negSucc (n+1)=_;omega
        rw [h];exact Deform.back true _
  | false=>
    cases z with
    | ofNat n=>
      cases n with
      | zero=>
        have h : sign false+Int.ofNat 0=Int.negSucc 0 := by decide
        rw [h];exact Deform.refl _
      | succ n=>
        have h : sign false+Int.ofNat (n+1)=Int.ofNat n := by change -1+((n:Int)+1)=(n:Int);omega
        rw [h];exact Deform.back false _
    | negSucc n=>
      have h : sign false+Int.negSucc n=Int.negSucc (n+1) := by change -1+Int.negSucc n=_;omega
      rw [h];exact Deform.refl _
theorem normalized (w : Word) : Deform w (normal (disp w)) := by
  induction w with
  | nil=>exact .refl _
  | cons b w ih=>exact .trans (.cons b ih) (step_normal b (disp w))
theorem complete (u v : Word) : Deform u v ↔ disp u=disp v := by
  refine ⟨sound,fun h=>?_⟩
  exact (normalized u).trans (h ▸ (normalized v).symm)

/-- The endpoint relative to its starting vertex in a cyclic lattice of
positive size N. -/
def Closed (N : Nat) (w : Word) : Prop := disp w % (N:Int) = 0
def winding (N : Nat) (w : Word) : Int := disp w / (N:Int)
theorem display {N : Nat} {w : Word} (h : Closed N w) :
    disp w=(N:Int) * winding N w := by
  have d:=Int.emod_add_mul_ediv (disp w) (N:Int)
  rw [show disp w%(N:Int)=0 from h,Int.zero_add] at d;exact d.symm
theorem winding_complete {N : Nat} {u v : Word} (hu : Closed N u) (hv : Closed N v) :
    Deform u v ↔ winding N u=winding N v := by
  rw [complete];refine ⟨fun h=>congrArg (fun z:Int=>z/(N:Int)) h,fun h=>?_⟩
  exact (display hu).trans ((congrArg (fun k=>(N:Int)*k) h).trans (display hv).symm)
theorem realizes (N : Nat) (pos : 0<N) (k : Int) :
    Closed N (normal (k*N)) ∧ winding N (normal (k*N))=k := by
  have p : (N:Int)≠0 := by omega
  unfold Closed winding;rw [disp_normal];constructor
  · simp
  · exact Int.mul_ediv_cancel _ p
#print axioms complete
#print axioms winding_complete
#print axioms realizes
end LQG.Kinematics.ClosedCarrier.CyclicWord
