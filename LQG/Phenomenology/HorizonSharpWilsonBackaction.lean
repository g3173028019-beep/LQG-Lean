import Std
/-! Reread one true Wilson after a crossing charge measurement. A random
width-w bin origin cuts each adjacent edge once in w origins, exactly. -/
namespace LQG.Phenomenology.HorizonSharpWilsonBackaction
open Std Lean.Grind
variable {R : Type} [CommRing R]
def total : Nat → (Nat → R) → R
  | 0,_ => 0
  | n+1,f => total n f+f n
theorem add_total (n:Nat) (f g:Nat→R) :
    total n (fun i=>f i+g i)=total n f+total n g := by
  induction n with
  | zero => dsimp [total];grind
  | succ n ih => dsimp [total];grind
theorem zero_total (n:Nat):total (R:=R) n (fun _=>0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp [total];grind
theorem one_edge (n t:Nat) (z:R) :
    total n (fun i=>if i=t then z else 0)=(if t<n then z else 0) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total,ih]
    by_cases h:t=n
    · subst t;simp <;> grind
    · by_cases ht:t<n
      · have h':t<n+1:=by omega
        have hne:n≠t:=by omega
        simp [ht,h',hne] <;> grind
      · have h':¬t<n+1:=by omega
        have hne:n≠t:=by omega
        simp [ht,h',hne] <;> grind
def pass (w off:Nat) : List (Nat×R) → R
  | [] => 0
  | (n,z)::v => (if off=n%w then z else 0)+pass w off v
def edgeTotal : List (Nat×R) → R
  | [] => 0
  | (_,z)::v => z+edgeTotal v
theorem bin_origins (w:Nat) (hw:0<w) (v:List (Nat×R)) :
    total w (fun o=>pass w o v)=edgeTotal v := by
  induction v with
  | nil => exact zero_total w
  | cons h v ih =>
    obtain ⟨n,z⟩:=h
    change total w (fun o=>(if o=n%w then z else 0)+pass w o v)=z+edgeTotal v
    rw [add_total,one_edge,ih,if_pos (Nat.mod_lt _ hw)]
/-- The two genuine opposite smoothing equations fix the diagonal
away from the vacuum. The divided expression is not used at r=0. -/
theorem diagonal (a b c d x q y z:R)
    (h:q*y+x*z=b*c+a*d) (g:x*y+q*z=a*c+b*d) :
    (q^2-x^2)*y=q*(b*c+a*d)-x*(a*c+b*d) := by grind
end LQG.Phenomenology.HorizonSharpWilsonBackaction
#print axioms LQG.Phenomenology.HorizonSharpWilsonBackaction.bin_origins
