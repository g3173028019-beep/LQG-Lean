import LQG.Phenomenology.CubicalChargeCharacteristic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! # Finite magnetic-charge weights before Gauss projection
The characteristic function is the one of an independent collection of
three-valued variables (−1,0,+1), one for each of 2j coherent powers per
edge. This gives a positive, normalized finite charge law, not merely
a leading moment. This is one axis at a time, not a joint measurement
of the three noncommuting generators. -/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics LQG.Kinematics.Graph LQG.SpinFoam
open LQG.SpinFoam.Edge (ray ray_unit)
open Finset Real
open scoped Topology BigOperators

noncomputable section
variable {E:Type*} [Fintype E] [DecidableEq E]

def qStep : Fin 3→ℤ:=![-1,0,1]
def stepWeight (v:ℝ): Fin 3→ℝ:=![(1-v^2)/4,(1+v^2)/2,(1-v^2)/4]

theorem weights_sum (v:ℝ):(∑m,stepWeight v m)=1:=by
  simp [Fin.sum_univ_three,stepWeight];ring

theorem transverse_population (F:SU2) (k:Fin 3): (boundaryAxis k (ray F))^2≤1:=by
  have h:=pauli_coordinate_norm (ray F);rw [ray_unit,one_pow] at h
  fin_cases k <;> dsimp <;> nlinarith [sq_nonneg (boundaryAxis 0 (ray F)),
    sq_nonneg (boundaryAxis 1 (ray F)),sq_nonneg (boundaryAxis 2 (ray F))]

theorem population_nonneg (F:SU2) (k m:Fin 3):0 ≤ stepWeight (boundaryAxis k (ray F)) m:=by
  have h:=transverse_population F k
  fin_cases m <;> simp [stepWeight] <;> nlinarith [sq_nonneg (boundaryAxis k (ray F))]

def fourierWave (t:ℝ) (q:ℤ):ℂ:=Complex.exp ((q:ℂ)*(t:ℂ)*Complex.I)

theorem step_fourier (v t:ℝ):
    ∑m,(stepWeight v m:ℂ)*fourierWave t (qStep m)=(magReturn v t:ℂ):=by
  have h:Real.cos t=1-2*(Real.sin (t/2))^2:=by
    convert Real.cos_two_mul_eq_one_sub (t/2) using 1 <;> ring_nf
  have hcos:Complex.exp ((t:ℂ)*Complex.I)+Complex.exp (-(t:ℂ)*Complex.I)=2*(Real.cos t:ℂ):=by
    rw [Complex.ofReal_cos,Complex.cos];ring
  rw [h] at hcos;push_cast at hcos
  rw [Fin.sum_univ_three]
  change (((1-v^2)/4:ℝ):ℂ)*fourierWave t (-1)+(((1+v^2)/2:ℝ):ℂ)*fourierWave t 0+
    (((1-v^2)/4:ℝ):ℂ)*fourierWave t 1=_
  simp only [fourierWave,Int.cast_neg,Int.cast_one,Int.cast_zero,one_mul,zero_mul,neg_one_mul,
    Complex.exp_zero,mul_one,magReturn];push_cast
  simp only [neg_mul] at hcos ⊢
  linear_combination ((1-(v:ℂ)^2)/4)*hcos

abbrev Site (n:E→ℕ):=Sigma fun e=>Fin (n e)
abbrev Steps (n:E→ℕ):= Site n→Fin 3
def chargeOf {n:E→ℕ} (ω:Steps n):ℤ:=∑s,qStep (ω s)
def chargeProb {n:E→ℕ} (F:E→SU2) (k:Fin 3) (ω:Steps n):ℝ:=
  ∏s,stepWeight (boundaryAxis k (ray (F s.1))) (ω s)

theorem chargeProb_nonneg {n:E→ℕ} (F:E→SU2) (k:Fin 3) (ω:Steps n):0≤chargeProb F k ω:=
  Finset.prod_nonneg (fun s _=>population_nonneg (F s.1) k (ω s))

theorem chargeProb_sum (n:E→ℕ) (F:E→SU2) (k:Fin 3):(∑ω:Steps n,chargeProb F k ω)=1:=by
  classical
  unfold chargeProb;rw [←Fintype.prod_sum];simp [weights_sum]

theorem wave_sum {n:E→ℕ} (ω:Steps n) (t:ℝ):
    fourierWave t (chargeOf ω)=∏s,fourierWave t (qStep (ω s)):=by
  simp only [fourierWave,chargeOf,Int.cast_sum,Finset.sum_mul,Complex.exp_sum]

theorem product_law (n:E→ℕ) (F:E→SU2) (k:Fin 3) (t:ℝ):
    ∑ω:Steps n,(chargeProb F k ω:ℂ)*fourierWave t (chargeOf ω)=
      ((∏e,magReturn (boundaryAxis k (ray (F e))) t ^ n e:ℝ):ℂ):=by
  classical
  simp only [chargeProb,Complex.ofReal_prod,wave_sum,←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (s:Site n) (m:Fin 3)=>(stepWeight (boundaryAxis k (ray (F s.1))) m:ℂ)*fourierWave t (qStep m))];simp_rw [step_fourier]
  rw [Fintype.prod_sigma];simp

theorem charge_law_on_graph (n:E→ℕ) (F:E→SU2) (k:Fin 3) (t:ℝ):
    inner ℂ (embed (magneticProduct n F))
       ((bouquet E).gaugeL2 (fun _=>about k t) (embed (magneticProduct n F))) =
      (haarMass n:ℂ)*∑ω:Steps n,(chargeProb F k ω:ℂ)*fourierWave t (chargeOf ω):=by
  rw [product_law,magnetic_characteristic]

end
end LQG.Phenomenology.CubicalReduction
#print axioms LQG.Phenomenology.CubicalReduction.charge_law_on_graph
#print axioms LQG.Phenomenology.CubicalReduction.chargeProb_sum
