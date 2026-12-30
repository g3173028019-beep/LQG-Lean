import Lean
namespace LQG.SpinFoam.PolarTubeRecoupling
def Polar (n w k : Nat) : Prop := k≤w ∨ n≤k+w
def Aligned (n w a b : Nat) : Prop := a+b≤2*w ∨ 2*n≤a+b+2*w
def PairMagnetic (n a b s : Nat) : Prop := n≤a+b+s ∧ a+b≤n+s
theorem gauss_has_aligned_pair (n w a b c d : Nat)
 (ha : a≤n) (hb : b≤n) (hc : c≤n) (hd : d≤n)
 (hs : a+b+c+d=2*n) (A : Polar n w a) (B : Polar n w b)
 (C : Polar n w c) (D : Polar n w d) :
 n≤4*w ∨ Aligned n w a b ∨ Aligned n w a c ∨ Aligned n w a d := by
 unfold Polar at A B C D
 unfold Aligned
 rcases A with A|A <;> rcases B with B|B <;> rcases C with C|C <;> rcases D with D|D <;> omega
theorem coupling_near_top (n w a b s : Nat)
 (H : Aligned n w a b) (M : PairMagnetic n a b s) : n≤s+2*w := by
 unfold Aligned at H
 unfold PairMagnetic at M
 rcases H with H|H <;> omega
def offset (n w : Nat) (s : Fin (n+1)) (H : n≤s.val+2*w) : Fin (2*w+1) :=
 ⟨n-s.val,by have h:=s.isLt; omega⟩
theorem offset_injective (n w : Nat) (s t : Fin (n+1))
 (hs : n≤s.val+2*w) (ht : n≤t.val+2*w) (h : offset n w s hs=offset n w t ht) : s=t := by
 have e:=congrArg (fun u : Fin (2*w+1) => u.val) h
 change n-s.val=n-t.val at e
 have a:=s.isLt
 have b:=t.isLt
 apply Fin.ext
 omega
theorem broad_band (n w : Nat) (h : n≤4*w) : n+1≤3*(2*w+1) := by omega
theorem opposite_occupations (n a b c d e f : Nat)
 (A : a+b+c=n) (B : a+d+e=n) (C : b+d+f=n) (D : c+e+f=n) :
 a=f ∧ b=e ∧ c=d := by omega
#print axioms gauss_has_aligned_pair
#print axioms offset_injective
#print axioms opposite_occupations
end LQG.SpinFoam.PolarTubeRecoupling
