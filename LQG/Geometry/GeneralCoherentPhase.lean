import LQG.Geometry.GeneralCoherentEnvelope
import LQG.Geometry.ClosedProductPhaseEstimate
import LQG.Geometry.CoherentSaddlePhase

namespace LQG.Geometry.GeneralCoherentPhase
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph
open LQG.Geometry.GeneralCoherentEnvelope
open LQG.Geometry.CoherentSaddleEnvelope (loss loss_nonneg)
open LQG.Geometry.CoherentSaddlePhase (radius radius_sq radius_nonneg coordinates_bound)
open LQG.Continuum.MatrixClass (su2HalfTr)
open LQG.Geometry.ClosedProductPhaseEstimate (z poly product_norm product_estimates)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem loss_le_one (g:SU2) : loss g≤1 := by unfold loss;nlinarith [sq_nonneg (su2HalfTr g)]

theorem radius_le_one (g:SU2) : radius g≤1 := by unfold radius;simpa using Real.sqrt_le_sqrt (loss_le_one g)

theorem base_poly (u:ι→SU2) (g:SU2) : base u g=poly univ (su2HalfTr g) (coord u g) := by
  unfold base poly;apply prod_congr rfl;intro i _;exact overlap_formula u g i

theorem each_norm (u:ι→SU2) (g:SU2) (i:ι) : ‖z (su2HalfTr g) (coord u g i)‖≤1 := by
  change ‖(su2HalfTr g:ℂ)+Complex.I*(coord u g i:ℂ)‖≤1
  rw [←overlap_formula u g i]
  have h:=weight_le_one u g i
  unfold weight at h
  rw [normSq_eq_norm_sq] at h
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by simpa using h)

theorem base_norm (u:ι→SU2) (g:SU2) : ‖base u g‖≤1 := by
  rw [base_poly]
  exact product_norm _ _ _ (fun i _=>each_norm u g i)

theorem estimates (u:ι→SU2) (g:SU2) :
    |(base u g).re-(su2HalfTr g)^(Fintype.card ι)|≤(Fintype.card ι:ℝ)^2*radius g^2 ∧
    |(base u g).im-(su2HalfTr g)^(Fintype.card ι-1)*(∑i,coord u g i)|≤(Fintype.card ι:ℝ)^3*radius g^3 := by
  have ht(i:ι):|coord u g i|≤radius g := Real.abs_le_sqrt (coord_bound u g i)
  have h:=product_estimates (univ:Finset ι) (su2HalfTr g) (radius g) (coord u g) (coordinates_bound g).1 (radius_nonneg g) (fun i _=>ht i) (fun i _=>each_norm u g i)
  simpa only [←base_poly,Finset.card_univ] using h.2

theorem imag_closed (u:ι→SU2) (h:Closed u) (g:SU2) : |(base u g).im|≤(Fintype.card ι:ℝ)^3*radius g^3 := by
  have hh:=(estimates u g).2
  rw [closed_coord u h g,mul_zero,sub_zero] at hh
  exact hh

def realConstant (ι:Type) [Fintype ι] : ℝ := (Fintype.card ι:ℝ)^2+(Fintype.card ι:ℝ)

theorem even_base_real_lower (u:ι→SU2) (heven:Even (Fintype.card ι)) (g:SU2) : 1-realConstant ι*loss g≤(base u g).re := by
  obtain ⟨m,hm⟩:=heven
  have hPow:(su2HalfTr g)^(Fintype.card ι)=(1-loss g)^m := by
    rw [hm,←two_mul,pow_mul]
    have he:(su2HalfTr g)^2=1-loss g := by unfold loss;ring
    rw [he]
  have hb:=one_add_mul_le_pow (show -2≤ -loss g by linarith only [loss_le_one g]) m
  have hb':1-(m:ℝ)*loss g≤(1-loss g)^m := by simpa only [sub_eq_add_neg,mul_neg] using hb
  have hmN:m≤Fintype.card ι := by omega
  have hmR:(m:ℝ)≤Fintype.card ι := by exact_mod_cast hmN
  have hml:=mul_le_mul_of_nonneg_right hmR (loss_nonneg g)
  have hR:=(estimates u g).1
  rw [hPow,radius_sq] at hR
  have hR':= (abs_le.mp hR).1
  unfold realConstant
  nlinarith only [hb',hml,hR']

#print axioms imag_closed
#print axioms even_base_real_lower
end
end LQG.Geometry.GeneralCoherentPhase
