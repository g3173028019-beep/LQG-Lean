import LQG.Continuum.HanChessboardGeometry
/-! A reflection-positive functional need NOT be an ordinary probability.
The one local square below uses its OS positivity; the REAL weight can
take either sign. Iteration along only the available directions gives
the exponential local defect readout of the signed Han ensemble once
its existing extensive signed estimate and actual face marks are used.
Logs are taken only for nonzero measurements in the real attachment.
There is no spatial independence, area-law claim, or change of fugacity.
-/
namespace LQG.Continuum.ChessPacking
open Lean.Grind Std
variable {R:Type}[CommRing R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
/-- Let a=⟨F⟩, b=⟨F θF⟩ for real bounded F supported in a half.
Substitute x=a into positivity of (F−x)Θ(F−x), using ⟨ΘF⟩=a.
This works even if a is negative. -/
theorem one_cut {a b:R}(OS:∀x:R,0≤b-2*x*a+x^2):a^2≤b:=by have H:=OS a;grind
private theorem positive_power {x:R}(xp:0≤x)(n:Nat):0≤x^n:=by
 induction n with
 | zero=>rw [Semiring.pow_zero];exact OrderedRing.zero_le_one
 | succ n ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg ih xp
/-- The chain records the normalized moduli, not total variation
of the microscopic signed measure. At i>0 the unmodulated new
reflection integral is already nonnegative. -/
theorem amplify (x:Nat→R)(h:Nat)(pos:∀i,0≤x i)
 (CS:∀i,i<h→(x i)^2≤x (i+1)):
 (x 0)^(2^h)≤x h:=by
 induction h with
 | zero=>simp only [Nat.pow_zero,Semiring.pow_one];grind
 | succ h ih=>
   have A:=ih (fun i hi=>CS i (by omega))
   have B:=CS h (by omega)
   have B0:=positive_power (pos 0) (2^h)
   have C:=OrderedRing.mul_le_mul_of_nonneg_left A B0
   have D:=OrderedRing.mul_le_mul_of_nonneg_right A (pos h)
   rw [show 2^(h+1)=2^h+2^h by rw [Nat.pow_succ];omega,Semiring.pow_add]
   grind
/-- Logarithmic extraction without volume-dependent root constants.
N is the actual count of disjoint replicated patches and V sites.
If J bad faces are forced in each patch, write mark=J log(face bound).
Z is the log of the true SIGNED vacuum after face normalization.
A is a fixed upper bound for the per-site absolute Haar majorant cost.
The conclusion is the local signed log upper bound, not an estimate on
the measure of the same cylinder under the full total variation. -/
theorem local_cost {N V K logx mark Z A err:R}
 (Np:0<N)(measure:N*logx≤N*mark+V*A-Z)
 (partition: -Z≤V*err)(pack:V≤K*N)(price:0≤A+err):
 logx≤mark+K*(A+err):=by
 have H:=OrderedRing.mul_le_mul_of_nonneg_right pack price
 by_cases h:logx≤mark+K*(A+err)
 · exact h
 · have P:=OrderedRing.mul_pos Np (show 0<logx-(mark+K*(A+err)) by grind)
   grind
#print axioms one_cut
#print axioms amplify
#print axioms local_cost
end LQG.Continuum.ChessPacking
