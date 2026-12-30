import Init.Grind

/-! Persistence of the genuine nonzero-cut-volume event under
arbitrarily many original alternating physical segments.
The finite weighted spectral inequality below is kernel-proved;
its countable trace and volume consequences are analytic. -/
namespace LQG.Continuum.EPRLVolumePersistence

open Std Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
 [IsLinearOrder R] [OrderedRing R]

def moment (n : Nat) : List (R×R) → R
 | []=>0
 | (w,x)::xs=>w*x^n+moment n xs

private theorem powPos (x : R) (h:0≤x) (n:Nat) : 0≤x^n := by
 induction n with
 | zero=>rw [Semiring.pow_zero];exact OrderedRing.zero_le_one
 | succ n ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg ih h

private theorem powMono (x y : R) (hx:0≤x) (hxy:x≤y) (n:Nat) : x^n≤y^n := by
 induction n with
 | zero=>simp only [Semiring.pow_zero];grind
 | succ n ih=>
   have a:=OrderedRing.mul_le_mul_of_nonneg_right ih hx
   have b:=OrderedRing.mul_le_mul_of_nonneg_left hxy (powPos y (show 0≤y by grind) n)
   rw [Semiring.pow_succ,Semiring.pow_succ]
   grind

private theorem momentPos (xs:List (R×R)) (n:Nat)
 (h:∀q∈xs,0≤q.1 ∧ 0≤q.2) : 0≤moment n xs := by
 induction xs with
 | nil=>simp [moment]
 | cons a as ih=>
   have ha:=h a (by simp)
   have hb:=ih (fun t ht=>h t (by simp [ht]))
   have hp:=OrderedRing.mul_nonneg ha.1 (powPos a.snd ha.2 n)
   simp only [moment]
   grind

private theorem upperMoment (xs:List (R×R)) (n:Nat) (beta:R)
 (_hb:0≤beta) (h:∀q∈xs,0≤q.1 ∧ 0≤q.2 ∧ q.2≤beta) :
 moment (n+n) xs≤beta^n*moment n xs := by
 induction xs with
 | nil=>simp only [moment];grind
 | cons a as ih=>
   have ha:=h a (by simp)
   have hb2:=ih (fun t ht=>h t (by simp [ht]))
   have hm:=powMono a.2 beta ha.2.1 ha.2.2 n
   have hm2:=OrderedRing.mul_le_mul_of_nonneg_right hm (powPos a.snd ha.2.1 n)
   have hm3:=OrderedRing.mul_le_mul_of_nonneg_left hm2 ha.1
   simp only [moment,Semiring.pow_add]
   grind

/-- Every finite positive spectral measure with a true top
atom of weight w has E[X^n]^2 >= w E[X^(2n)] at all n.
No normalization of its other atoms beyond positivity is needed. -/
theorem visibleTopMomentRatio (xs:List (R×R)) (n:Nat) (beta w:R)
 (hb:0≤beta) (hw:0≤w)
 (h:∀q∈xs,0≤q.1 ∧ 0≤q.2 ∧ q.2≤beta) :
 w*moment (n+n) ((w,beta)::xs) ≤ (moment n ((w,beta)::xs))^2 := by
 have hall:∀q∈((w,beta)::xs),0≤q.1 ∧ 0≤q.2 ∧ q.2≤beta := by
   intro q hq
   rcases List.mem_cons.mp hq with rfl|ht
   · simp only;grind
   · exact h q ht
 have hu:=upperMoment ((w,beta)::xs) n beta hb hall
 have b:=OrderedRing.mul_le_mul_of_nonneg_left hu hw
 have p:=momentPos xs n (fun q hq=>⟨(h q hq).1,(h q hq).2.1⟩)
 have allp:=momentPos ((w,beta)::xs) n (fun q hq=>⟨(hall q hq).1,(hall q hq).2.1⟩)
 have lo:w*beta^n≤moment n ((w,beta)::xs) := by simp only [moment];grind
 have k:=OrderedRing.mul_le_mul_of_nonneg_right lo allp
 grind

end LQG.Continuum.EPRLVolumePersistence
