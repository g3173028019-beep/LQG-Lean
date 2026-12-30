import LQG.Canonical.RoutedChildTensors
/-! Actual Haar probabilities of the three resolved six-valent
Lorentzian curvature bands immediately after one Euclidean loop is
created. Coherent orientation reversal gives the prefactor 4 κ₁(4)².
Old noncommuting pair sectors sum to 3I each on the entire parent
Gauss sector; no common angular eigenbasis for the six wedges is used. -/
namespace LQG.Canonical.ChildOpen
noncomputable section
open Matrix Finset MeasureTheory
open LQG.Canonical.SpecialLoop LQG.Canonical.HalfArray
open LQG.Geometry.HalfSpinActual (B)
open LQG.Geometry.ALFinite (gauss)
open LQG.Canonical.WedgeDynamics (sector exchange)
open LQG.Kinematics.Graph
def readout (k:Fin 3) (v w:B→ℂ):ℂ:=
  ∑q:Pair,∑p:Pair,∫g,star (grow 0 1 v g (bits p q))*closed g (chart (bands k (lift w)) q) p ∂LQG.Kinematics.Graph.H
theorem readout_sector (k:Fin 3) (v w:B→ℂ):
    readout k v w=star v ⬝ᵥ (sw k •sector (-1) 0 1 w+tw k •sector 1 0 1 w):=by
  have ss(p q:Pair):sector (-1) 0 1 w (bits p q)=oldSing (slice w q) p:=by
    rcases p with ⟨r,s⟩;rcases q with ⟨t,u⟩;simp [oldSing,slice,sector,WedgeDynamics.exchange,swap_bits,oldX] <;>ring
  have tt(p q:Pair):sector 1 0 1 w (bits p q)=oldTrip (slice w q) p:=by
    rcases p with ⟨r,s⟩;rcases q with ⟨t,u⟩;simp [oldTrip,slice,sector,WedgeDynamics.exchange,swap_bits,oldX] <;>ring
  unfold readout
  simp_rw [from_grow,in_chart,chart_lift,haar_branch]
  unfold dotProduct
  rw [←coords.sum_comp]
  have hh(z:Pair×Pair):coords z=bits z.2 z.1:=rfl
  simp only [Fintype.sum_prod_type,hh,Pi.star_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ss,tt,slice]
theorem each (k:Fin 3) (d:Fin 6) (x y:B→ℂ):
    readout k (perm (route d) x) (perm (route d) y)=
      star x ⬝ᵥ (sw k •sector (-1) (wi d) (wj d) y+tw k •sector 1 (wi d) (wj d) y):=by
  have h:=destination d
  rw [readout_sector,←h.1,←h.2,←sector_pull,←sector_pull]
  unfold dotProduct
  exact (pull (route d)).sum_comp (fun p=>star (x p)*(sw k*sector (-1) (wi d) (wj d) y p+tw k*sector 1 (wi d) (wj d) y p))
def bornReadout (k:Fin 3) (κ:ℝ) (v w:B→ℂ):ℂ:=
  (4*(κ:ℂ)^2)*(∑d:Fin 6,readout k (perm (route d) v) (perm (route d) w))
def mass:Fin 3→ℝ:=![15/4,3/2,27/4]
theorem weights (k:Fin 3) (κ:ℝ) (v w:B→ℂ) (hw:gauss leg w):
    bornReadout k κ v w=((mass k*κ^2:ℝ):ℂ)*(star v ⬝ᵥ w):=by
  unfold bornReadout;simp_rw [each]
  rw [←dotProduct_sum]
  simp only [sum_add_distrib,←Finset.smul_sum,one_sector _ w hw (Or.inl rfl),one_sector _ w hw (Or.inr rfl),smul_smul,
    ←add_smul,dotProduct_smul,smul_eq_mul]
  fin_cases k <;>norm_num [mass,sw,tw] <;>ring
theorem normalized (k:Fin 3) (κ:ℝ) (hκ:κ≠0) (w:B→ℂ) (hw:gauss leg w)
    (unit:star w ⬝ᵥw=1):
    bornReadout k κ w w / ((12*κ^2:ℝ):ℂ)=(![5/16,1/8,9/16]:Fin 3→ℂ) k:=by
  rw [weights _ _ _ _ hw,unit,mul_one]
  have hn:(κ:ℂ)≠0:=by exact_mod_cast hκ
  fin_cases k <;>push_cast <;>norm_num [mass] <;>field_simp <;>ring
#print axioms readout_sector
#print axioms weights
#print axioms normalized
end
end LQG.Canonical.ChildOpen
