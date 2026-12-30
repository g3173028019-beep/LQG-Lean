import LQG.Continuum.ClockSpectralCutoff
/-! For two spectra with a matched prefix, the first mismatched level
can be detected in a higher integer clock without measuring any mode
individually. The inequality is exact before taking a regulator limit. -/
namespace LQG.Continuum.ClockRankSeparation
open Lean.Grind Std SpectralTail
variable {R:Type}[CommRing R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R][DecidableLE R]
private theorem positive {a:R}(h:0≤a)(r:Nat):0≤a^r:=by
 induction r with
 | zero=>rw [Semiring.pow_zero];exact OrderedRing.zero_le_one
 | succ n ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg ih h
private theorem allpos (L:List R)(P:∀x∈L,0≤x)(n:Nat):0≤totalPower n L:=by
 induction L with
 | nil=>simp [totalPower]
 | cons x l ih=>have A:=ih (fun y e=>P y (by simp [e]));have M:=positive (P x (by simp)) n
                simp only [totalPower];grind
private theorem trace_contains (L:List R)(P:∀z∈L,0≤z)(x:R)(member:x∈L)(n:Nat):
 x^n≤totalPower n L:=by
 induction L with
 | nil=>simp at member
 | cons y ys ih=>rcases List.mem_cons.mp member with eq|e
                 · subst x;have p:=allpos ys (fun z e=>P z (by simp [e])) n;simp only [totalPower];grind
                 · have h:=ih (fun z e=>P z (by simp [e])) e;have p:=positive (P y (by simp)) n
                   simp only [totalPower];grind
private theorem empty_orbs (ys:List R)(b:R)(top:∀v∈ys,v≤b):resolved b ys=[]:=by
 induction ys with
 | nil=>rfl
 | cons y l ih=>simp only [resolved,if_pos (top y (by simp)),ih (fun v e=>top v (by simp [e]))]
theorem detecting_clock (xs ys:List R)(xp:∀z∈xs,0≤z)(yp:∀z∈ys,0≤z)
 (x y:R)(actual:x∈xs)(nz:0≤y)(ceiling:∀z∈ys,z≤y)(n:Nat):
 x^(n+1)-(totalPower 1 ys)*y^n ≤ totalPower (n+1) xs-totalPower (n+1) ys:=by
 have a:=trace_contains xs xp x actual (n+1)
 have b:=(cutoff ys y nz yp n).2.2
 rw [empty_orbs ys y ceiling,totalPower] at b
 grind
#print axioms detecting_clock
end LQG.Continuum.ClockRankSeparation
