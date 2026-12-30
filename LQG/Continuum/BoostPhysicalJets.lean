import LQG.Continuum.BoostJetTransfer
import LQG.SpinFoam.CompressedCartan
/-! Han 2612.40411 §V (12),(13). One actual Cartan boost of physical
rapidity R, hence symmetric frames ±R/2. Use the shifted label
ρ=γ(n+2), and n>0 as in the strand sum (2). These are derivatives of
the unexpanded noncompact compressed principal-series integrals. -/
noncomputable section
open Real Complex
namespace LQG.Continuum.BoostJet
open LQG.SpinFoam.Magnetic
def rhoHan (g:ℝ) (n:ℕ):ℝ:=g*((n:ℝ)+2)
def transfer (g R:ℝ) (n k:ℕ):ℂ:=magneticTransfer (rhoHan g n/n) (R/2) n k
def velocity (g R:ℝ) (n k:ℕ):ℂ:=V n k (K1 n (rhoHan g n) (R/2))/2
def accel (g R:ℝ) (n k:ℕ):ℂ:=V n k (K2 n (rhoHan g n) (R/2))/4
theorem actual {n:ℕ} (hn:0<n) (g R:ℝ) (k:ℕ):
    transfer g R n k=V n k (K n (rhoHan g n) (R/2)):=by
  rw [transfer,magnetic_exact,div_mul_cancel₀ _ (show (n:ℝ)≠0 by exact_mod_cast hn.ne')]
theorem true_jets {n k:ℕ} (hn:0<n) (hk:k≤n) (g R:ℝ):
    HasDerivAt (fun a=>transfer g a n k) (velocity g R n k) R ∧
    HasDerivAt (fun a=>velocity g a n k) (accel g R n k) R:=by
  obtain ⟨h,j⟩:=jet_diff hk (rhoHan g n) (R/2)
  have d:HasDerivAt (fun s:ℝ=>s/2) (1/2) R:=((hasDerivAt_id R).div_const 2)
  have h1:=h.scomp R d;have h2:=(j.scomp R d).div_const (2:ℂ)
  constructor
  · simp_rw [actual hn];convert h1 using 1 <;> first | rfl | (unfold velocity;simp [Complex.real_smul];ring)
  · convert h2 using 1 <;> first | rfl | (unfold accel;simp [Complex.real_smul];ring)
theorem at_identity {n k:ℕ}(hn:0<n) (hk:k≤n) (g:ℝ):transfer g 0 n k=1:=by
  rw [transfer,zero_div];exact magnetic_identity _ hk
theorem slope {n k:ℕ} (hk:k≤n) (g:ℝ):
    velocity g 0 n k=(g:ℂ)*I*((n:ℂ)/2-k):=by
  rw [velocity,zero_div,integrated_first hk];unfold rhoHan;push_cast
  have hn:(n:ℂ)+2≠0:=by exact_mod_cast (show (n:ℝ)+2≠0 by positivity)
  field_simp [hn] <;> ring
def leakage (n k:ℕ) (g:ℝ):ℝ:=((k:ℝ)+1)*((n:ℝ)-k+1)/((n:ℝ)+3)*(1+g^2)
theorem quadratic_loss {n k:ℕ} (hk:k≤n) (g:ℝ):
    accel g 0 n k-(velocity g 0 n k)^2= -(leakage n k g:ℂ):=by
  rw [slope hk,accel,zero_div,integrated_second hk];unfold rhoHan leakage;push_cast
  have h2:(n:ℂ)+2≠0:=by exact_mod_cast (show (n:ℝ)+2≠0 by positivity)
  have h3:(n:ℂ)+3≠0:=by exact_mod_cast (show (n:ℝ)+3≠0 by positivity)
  field_simp [h2,h3];ring_nf;simp [Complex.I_sq] <;> ring
theorem projection_leaks {n k:ℕ} (hk:k≤n) (g:ℝ):0<leakage n k g:=by
  have h:(k:ℝ)≤n:=by exact_mod_cast hk
  unfold leakage;have hp:0<(n:ℝ)-k+1:=by linarith
  positivity
theorem spin_half (k:ℕ) (hk:k≤1) (g:ℝ):
    accel g 0 1 k-(velocity g 0 1 k)^2= -(1+(g:ℂ)^2)/2:=by
  rw [quadratic_loss hk];interval_cases k <;> simp [leakage] <;> push_cast <;> ring
#print axioms true_jets
#print axioms slope
#print axioms quadratic_loss
#print axioms spin_half
end LQG.Continuum.BoostJet
