import LQG.Geometry.AllHalfMatchingResolution
/-! Coordinate-free-of-Mathlib contraction of the valence-bond kernel.
The ring may be complex (or a polynomial ring); bra and ket are independent
so that the actual Hermitian specialization is not a hidden holomorphic
assumption. A site tensor has its four explicit magnetic matrix entries. -/
namespace LQG.Geometry.CoherentMatchingTensor
open Lean.Grind
open LQG.Geometry.AllHalfMagneticProjector
open LQG.Geometry.AllHalfMatchingResolution
variable {R:Type} [CommRing R]
abbrev Site (R:Type) := BitPair→R
abbrev Spinor (R:Type) := Bool→R
def tensor (u v:Spinor R) : Site R := fun c=>u c.1*v c.2
def bracket (u v:Spinor R) := u false*v true-u true*v false
def bond (x y:Site R) := x (false,false)*y (true,true)+x (true,true)*y (false,false)-
  x (true,false)*y (false,true)-x (false,true)*y (true,false)

theorem bond_tensor (u v U V:Spinor R) :
    bond (tensor u U) (tensor v V)=bracket u v*bracket U V := by
  unfold bond tensor bracket;grind

def holesG {A:Type} : List A→List (A×List A)
  | [] => []
  | a::t => (a,t)::(holesG t).map (fun h=>(h.1,a::h.2))

theorem holesG_map {A B:Type} (f:A→B) (v:List A) :
    holesG (v.map f)=(holesG v).map (fun h=>(f h.1,h.2.map f)) := by
  induction v with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons,holesG,ih,List.map_map,Function.comp_def]

theorem holesG_append {A:Type} (u v:List A) :
    holesG (u++v)=
      (holesG u).map (fun h=>(h.1,h.2++v))++
      (holesG v).map (fun h=>(h.1,u++h.2)) := by
  induction u with
  | nil => simp [holesG]
  | cons a t ih =>
    simp only [List.cons_append,holesG,ih,List.map_cons,List.map_append,List.map_map,Function.comp_def]

theorem magnetic_holes (v:Word) : holesG v=holes v := by
  induction v with
  | nil => rfl
  | cons a t ih => simp [holesG,holes,ih]

def haf {A:Type} (b:A→A→R) : Nat→List A→R
  | 0,[] => 1
  | 0,_::_ => 0
  | _+1,[] => 0
  | n+1,x::t => ((holesG t).map (fun h=>b x h.1*haf b n h.2)).sum

theorem haf_map {A B:Type} (f:A→B) (b:B→B→R) (n:Nat) (v:List A) :
    haf b n (v.map f)=haf (fun p q=>b (f p) (f q)) n v := by
  induction n generalizing v with
  | zero => cases v <;> rfl
  | succ n ih =>
    cases v with
    | nil => rfl
    | cons h t =>
      simp only [List.map_cons,haf,holesG_map,List.map_map,Function.comp_def,ih]

def basis (p:BitPair) : Site R := fun q=>if p=q then 1 else 0

theorem basis_bond (p q:BitPair) :
    bond (basis p:Site R) (basis q)=
      (if p.1=q.1 ∨ p.2=q.2 then 0 else if p.1=p.2 then 1 else -1) := by
  rcases p with ⟨a,b⟩;rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [bond,basis] <;> grind

attribute [local instance] Ring.intCast
theorem basis_bond_cast (p q:BitPair) :
    bond (basis p:Site R) (basis q) = ((eps p.1 q.1*eps p.2 q.2:Int):R) := by
  rw [basis_bond]
  rcases p with ⟨a,b⟩;rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [eps] <;> grind

theorem sum_int_cast (xs:List Int) : (xs.map (fun (x:Int)=>(x:R))).sum=(xs.sum:R) := by
  induction xs with
  | nil => simp;grind
  | cons a t ih => simp [ih];grind

/-- Magnetic entries of the multilinear matching tensor really are the
complete singlet numerator, including vanishing external-weight blocks. -/
theorem basis_value (n:Nat) (v:Word) :
    haf bond n (v.map (basis (R:=R)))=(matchKernel n v:R) := by
  induction n generalizing v with
  | zero => cases v <;> simp [haf,matchKernel] <;> grind
  | succ n ih =>
    cases v with
    | nil => simp [haf,matchKernel];grind
    | cons p t =>
      simp only [List.map_cons,haf,holesG_map,List.map_map,Function.comp_def,ih,
        magnetic_holes,matchKernel,basis_bond_cast]
      rw [←sum_int_cast]
      simp only [List.map_map,Function.comp_def]
      apply congrArg List.sum
      apply List.map_congr_left
      intro h _
      grind

#print axioms bond_tensor
#print axioms basis_value
end LQG.Geometry.CoherentMatchingTensor
