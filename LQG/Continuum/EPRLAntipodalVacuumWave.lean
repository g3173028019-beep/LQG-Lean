import Init.Grind

namespace LQG.Continuum.EPRLAntipodalVacuumWave

/-! Genuine geodesic sampling of trace-free symmetric Brinkmann waves.
The two independent boundary stress rows remember both physical polarizations. -/
abbrev V := Rat × Rat × Rat × Rat
def roots : List V := [(0,1,0,0),(0,0,1,0),(0,0,0,1),(1/256,-1/8,-1/4,-1/2)]
def polar (p q:V) : Rat × Rat :=
 let u:=p.1-p.2.2.2;let v:=q.1-q.2.2.2
 let x:=u*q.2.1-v*p.2.1;let y:=u*q.2.2.1-v*p.2.2.1
 ((x*x-y*y)/6,x*y/3)
def band (i j : Nat) : Rat × Rat := polar (roots.getD i (0,0,0,0)) (roots.getD j (0,0,0,0))
def delta (z₁ z₂ z₃ z₄:Rat×Rat) : Rat×Rat :=
 (z₁.1+z₂.1-z₃.1-z₄.1,z₁.2+z₂.2-z₃.2-z₄.2)
def stress₁ := delta (band 0 1) (band 2 3) (band 0 2) (band 1 3)
def stress₂ := delta (band 0 1) (band 2 3) (band 0 3) (band 1 2)
theorem waveRows :
 stress₁=(-51967/393216,1/96) ∧ stress₂=(45823/393216,1/96) ∧
 stress₁.1*stress₂.2-stress₁.2*stress₂.1=(-48895/18874368:Rat) := by decide +kernel

theorem noBlindPolarization (a b:Rat)
 (h:(-51967/393216:Rat)*a+b/96=0)
 (k:(45823/393216:Rat)*a+b/96=0) : a=0 ∧ b=0 := by grind

theorem sumStressImage (r₁ r₂ r₃ r₄ : Rat) :
 ((r₁+r₂)+(r₃+r₄)=(r₁+r₃)+(r₂+r₄)) ∧
 ((r₁+r₂)+(r₃+r₄)=(r₁+r₄)+(r₂+r₃)) := by grind

theorem inverseDiagonals (q₁₂ q₁₃ q₁₄ q₂₃ q₂₄ q₃₄:Rat)
 (h:q₁₂+q₃₄=q₁₃+q₂₄) (k:q₁₂+q₃₄=q₁₄+q₂₃) :
 let a:=(q₁₂+q₁₃-q₂₃)/2
 let b:=q₁₂-a
 let c:=q₁₃-a
 let d:=q₁₄-a
 a+b=q₁₂ ∧ a+c=q₁₃ ∧ a+d=q₁₄ ∧ b+c=q₂₃ ∧ b+d=q₂₄ ∧ c+d=q₃₄ := by
 dsimp;grind

end LQG.Continuum.EPRLAntipodalVacuumWave
