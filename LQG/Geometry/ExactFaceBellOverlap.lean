namespace LQG.Geometry.ExactFaceBellOverlap
def sm : Nat → (Nat → Int) → Int
 | 0,_ => 0
 | n+1,f => sm n f + f n
theorem pick (n i : Nat) (f : Nat → Int) :
 sm n (fun a => if a=i then f a else 0) = if i<n then f i else 0 := by
 induction n with
 | zero => simp [sm]
 | succ n ih =>
   by_cases h : n=i
   · subst i; simp [sm,ih]
   · have hh : i<n+1 ↔ i<n := by omega
     simp [sm,ih,h,hh]
abbrev Wave := Nat → Nat → Nat → Int
def p12 (n:Nat) (f:Wave) (x y z:Nat) : Int :=
 if x=y then sm n (fun a => f a a z) else 0
def p13 (n:Nat) (f:Wave) (x y z:Nat) : Int :=
 if x=z then sm n (fun a => f a y a) else 0
theorem middle (n:Nat) (f:Wave) (x y z:Nat) :
 p13 n (p12 n f) x y z =
 if x=z then (if y<n then sm n (fun a=>f a a y) else 0) else 0 := by
 simp only [p13,p12,pick]
/-- These are *unnormalized* Bell contractions; dividing each by n gives
P₁₂P₁₃P₁₂ = P₁₂/n² and overlap 1/n. Works at every finite n. -/
theorem contraction (n:Nat) (f:Wave) (x y z:Nat) (hz:z<n) :
 p12 n (p13 n (p12 n f)) x y z = p12 n f x y z := by
 change (if x=y then sm n (fun a => p13 n (p12 n f) a a z) else 0)=_
 simp only [middle,pick,hz,if_true,p12]
#print axioms pick
#print axioms contraction
end LQG.Geometry.ExactFaceBellOverlap
