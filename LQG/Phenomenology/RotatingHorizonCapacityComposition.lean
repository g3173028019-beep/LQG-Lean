import LQG.Phenomenology.RotatingHorizonPolarizedBlocks

/-! # Physical microstates at the real-area spin-capacity front
Ordered positive compositions of c are encoded by cuts in c−1 gaps. We
prove this is an actual bijection, not an asymptotic replacement, and that
all resulting highest-channel paths satisfy both fusion walls. The finite
area threshold for a bounded extra puncture is exactly a quadratic rational
cutoff and includes equality. The large-c estimates are analytic. -/
namespace LQG.Phenomenology.RotatingCapacity
open LQG.Phenomenology.RotatingPolarizedBlocks

def decode : List Bool → Nat × List Nat
  | [] => (0,[])
  | true::bs => (0,(decode bs).1::(decode bs).2)
  | false::bs => ((decode bs).1+1,(decode bs).2)

def encode (h : Nat) : List Nat → List Bool
  | [] => List.replicate h false
  | v::xs => List.replicate h false ++ true::encode v xs

theorem encode_succ (h : Nat) (xs : List Nat) : encode (h+1) xs=false::encode h xs := by
  cases xs <;> simp [encode,List.replicate_succ]

theorem false_run (h : Nat) (bs : List Bool) :
    decode (List.replicate h false ++ bs)=((decode bs).1+h,(decode bs).2) := by
  induction h with
  | zero => simp
  | succ h ih => simp [List.replicate_succ,decode,ih,Nat.add_assoc]

theorem exact_parts (h : Nat) (xs : List Nat) : decode (encode h xs)=(h,xs) := by
  induction xs generalizing h with
  | nil => have t:=false_run h []; simpa [encode,decode] using t
  | cons v xs ih => simp [encode,false_run,decode,ih]

theorem exact_cuts (bs : List Bool) : encode (decode bs).1 (decode bs).2=bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [decode,encode_succ,encode,ih]

def size : List Nat → Nat
  | [] => 0
  | h::t => h+1+size t

def marked : List Bool → Nat
  | [] => 0
  | true::bs => marked bs+1
  | false::bs => marked bs

theorem dimensions (bs : List Bool) :
    size ((decode bs).1::(decode bs).2)=bs.length+1 ∧ (decode bs).2.length=marked bs := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;>
      simp only [decode,List.length_cons,size,marked] at ih ⊢ <;> omega

/-- Returned list records twice each actual spin minus one; make every
intermediate height, as well as the external charge, a legal fusion. -/
def word : List Nat → List Letter
  | [] => []
  | h::xs => upward ((h:Int)+1) (by omega) :: word xs

theorem physical (k h : Int) (xs : List Nat) (bot : 0≤h) (top : h+(size xs:Int)≤k) :
    legal k h (word xs) ∧ net (word xs)=(size xs:Int) := by
  induction xs generalizing h with
  | nil => simp [size,word,legal,net]
  | cons a xs ih =>
    simp only [size] at top ⊢; push_cast at top ⊢
    have t:=ih (h+((a:Int)+1)) (by omega) (by omega)
    simp only [word,legal,net,upward]; constructor
    · exact ⟨maximal_channel k h ((a:Int)+1) (by omega) bot (by omega),t.1⟩
    · omega

def labels (w : List Letter) := w.map (fun i=>(i.color-1).toNat)

theorem actual_labels (xs : List Nat) : labels (word xs)=xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [labels,word,upward] using ih

theorem physical_cut_injective {b e : List Bool}
    (same : word ((decode b).1::(decode b).2)=word ((decode e).1::(decode e).2)) : b=e := by
  have leq:=congrArg labels same
  simp only [actual_labels,List.cons.injEq] at leq
  rw [←exact_cuts b,←exact_cuts e,leq.1,leq.2]

section Area
open Lean.Grind Std
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- A single genuine small colour a fits in fractional remaining budget
z exactly on this side of the staircase, including endpoints. -/
theorem small_colour_cutoff (a e z : R) (pa : 0<a) (pe : 0≤e) (pz : 0≤z)
    (spectrum : e*e=a*(a+2)) : e-a≤z ↔ 2*(1-z)*a≤z*z := by
  have pos : 0<e+a+z := by grind
  have iden : (a+z-e)*(e+a+z)=z*z-2*(1-z)*a := by grind
  have monotone: 0*(e+a+z)≤(a+z-e)*(e+a+z) ↔ (0:R)≤a+z-e :=
    Field.IsOrdered.mul_le_mul_iff_of_pos_right pos
  grind

theorem approach_one (a e : R) (pa : 0≤a) (pe : 0≤e) (spectrum : e*e=a*(a+2)) :
    1-(e-a)=1/(a+1+e) := by
  have pos:0<a+1+e := by grind
  have inv:=Field.mul_inv_cancel (Preorder.ne_of_gt pos)
  have iden : (1-(e-a))*(a+1+e)=1 := by grind
  simp only [Field.div_eq_mul_inv]; grind
end Area
end LQG.Phenomenology.RotatingCapacity
#print axioms LQG.Phenomenology.RotatingCapacity.physical
#print axioms LQG.Phenomenology.RotatingCapacity.physical_cut_injective
#print axioms LQG.Phenomenology.RotatingCapacity.small_colour_cutoff
