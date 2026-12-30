import Init.Grind

namespace LQG.Continuum.EPRLSignedVacuumReadout

abbrev Coord := Nat → Rat
abbrev Mtx := Nat → Nat → Rat
def B (m:Mtx) (x y:Coord) : List (Nat×Nat) → Rat
 | [] => 0
 | (i,j)::t => m i j * x i * y j + B m x y t

theorem polar (m:Mtx) (c p:Coord) (t:List (Nat×Nat)) :
 B m (fun i=>c i+p i) (fun i=>c i+p i) t -
 B m (fun i=>c i-p i) (fun i=>c i-p i) t =
 2*(B m p c t+B m c p t) := by
 induction t with
 | nil => change (0:Rat)-0=2*(0+0); decide +kernel
 | cons h t ih =>
    obtain ⟨i,j⟩:=h
    simp only [B]
    grind

theorem reciprocal (m:Mtx) (c p:Coord) (t:List (Nat×Nat))
 (sym:B m p c t=B m c p t) :
 B m (fun i=>c i+p i) (fun i=>c i+p i) t -
 B m (fun i=>c i-p i) (fun i=>c i-p i) t =
 4*(B m c p t) := by rw [polar,sym];grind

theorem actualBiasGain :
 (15040343/346112:Rat)/(4*(173/1976)^2)=5429563823/3830912 ∧
 1/64 < (1782/100000000:Rat)*(15040343/346112)*(5975731/6250000)/(6*(1/128)) :=
 by decide +kernel

theorem timeResolutionBudget :
 (1/5:Rat)-1/10=1/10 ∧ (1:Rat)-1/10>1/10 ∧ (1/10:Rat)>0 := by decide +kernel

end LQG.Continuum.EPRLSignedVacuumReadout
