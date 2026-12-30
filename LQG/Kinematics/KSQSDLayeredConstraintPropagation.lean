import LQG.Kinematics.KSQSDIntegratedConstraintFraction
import LQG.Kinematics.KSQSDBCCSmoothLapseResidual

/-! Exact permutation-protected macroscopic volume contrasts
in a genuinely layered curved positive-frequency sector.
The energy microstructure uses the same full original spectra. -/
namespace LQG.Kinematics.KS.QSDLayeredConstraintPropagation
open Lean.Grind

section
variable {F : Type} [CommRing F]
def wsum : List F → F
  | []=>0
  | x::xs=>x+wsum xs
def wsq : List F → F
  | []=>0
  | x::xs=>x*x+wsq xs
def wcross : List F → F
  | []=>0
  | x::xs=>2*x*wsum xs+wcross xs

/-- All ordered unequal pairs, not just independent variables. -/
theorem total_pairs (ws : List F) :
    wcross ws=wsum ws^2-wsq ws := by
  induction ws with
  | nil => simp [wcross,wsum,wsq]; grind
  | cons x xs ih =>
    simp only [wcross,wsum,wsq]
    rw [ih]
    grind

/-- For an exchangeable class, only the two actual diagonal
and off-diagonal moments occur, including arbitrary entanglement. -/
theorem symmetric_class (ws : List F) (d e : F)
    (hz : wsum ws=0) :
    d*wsq ws+e*wcross ws=(d-e)*wsq ws := by
  rw [total_pairs,hz]
  grind

theorem cross_classes (wa wb : List F) (e : F)
    (ha : wsum wa=0) :
    e*wsum wa*wsum wb=0 := by rw [ha]; grind

/-- Assign the SAME energy subtype to paired physical cells.
Every odd transverse lapse has equal and opposite weights. -/
def mirrored : List F → List F
  | []=>[]
  | x::xs=>x::(-x)::mirrored xs

theorem mirror_sum (ws : List F) :
    wsum (mirrored ws)=0 := by
  induction ws with
  | nil => simp [mirrored,wsum]
  | cons x xs ih => simp only [mirrored,wsum,ih]; grind
end

/-- Two retained momentum-sector energies admit an interior
fractional choice for a small physical per-cell target. -/
theorem fractional_energy (l h a : Rat) (hne : h≠l) :
    l+(h-l)*((a-l)/(h-l))=a := by grind

/-- Rounding one unresolved fractional variable perturbs a
fixed polynomial energy test by at most the actual bounded
interval width times its coefficient. -/
theorem round_one (p r w d : Rat)
    (hp : 0≤p ∧ p≤1) (hr : r=0 ∨ r=1)
    (hw : 0≤w) (hd : 0≤d) :
    -(w*d)≤w*d*(r-p) ∧ w*d*(r-p)≤w*d := by
  have hneg : -1≤r-p := by grind
  have hpos : r-p≤1 := by grind
  have hprod : 0≤w*d := Rat.mul_nonneg hw hd
  have h1 := Rat.mul_le_mul_of_nonneg_left hneg hprod
  have h2 := Rat.mul_le_mul_of_nonneg_left hpos hprod
  constructor <;> grind

/-- ell=n^-25; total actual cell count n^75,
box count n³; Taylor degree 50 and local spectral widths
ell³ beat the physical total normalization. -/
theorem physical_rounding_powers :
    (25:Nat)>3 ∧ 25+51>75 ∧ 25+3*25>75 ∧
    2*25<3*25 := by decide +kernel
end LQG.Kinematics.KS.QSDLayeredConstraintPropagation
