import LQG.Phenomenology.HorizonMacroscopicHalfSpin
import LQG.Phenomenology.HorizonAllSpinBlocks

/-! # A rotating SU(2) isolated horizon: fixed-angular-momentum multiplicity
Use the real integer-level, one-colour model of Ben Achour–Noui–Perez,
arXiv:1607.02380 (2.4), §III; see Frodden et al., arXiv:1212.5166.
A marked *extra* puncture of doubled charge j=2J encodes rotation.
There are n physical area-carrying spin-half punctures. Count invariant
intertwiners, NOT every magnetic orientation (no spurious factor 2J+1).
No complex level, extremality prescription or choice of Immirzi parameter. -/
namespace LQG.Phenomenology.Horizon.Rotation
open LQG.Phenomenology.Horizon LQG.Phenomenology.Horizon.AllSpin
open Finset Real Filter
open scoped Topology
noncomputable section

def states (k n j:ℕ):ℕ:=blocks k (j::List.replicate n 1) 0

theorem extra_puncture (k n j:ℕ):states k n j=blocks k (List.replicate n 1) j:=by
  simp [states,blocks,width,output,low]

theorem half_character {k d:ℕ}(hd:d≤k):character k d 1=eig k d:=by
  unfold character;rw [←mode_bottom];change (eig k d*Real.sin ((0+1)*phase k (d+1)))/_=_
  rw [zero_add,one_mul,mul_div_cancel_right₀ _ (mode_sine_pos hd).ne']

theorem exact_channels {k j:ℕ}(hk:1≤k)(hj:j≤k)(n:ℕ):states k n j=channels k n j:=by
  apply Nat.cast_injective (R:=ℝ)
  rw [extra_puncture,arbitrary_charge k (List.replicate n 1) j (fun a ha=>by simpa [List.eq_of_mem_replicate ha] using hk) hj,
    channels_are_amplitudes (by omega : j≤k+1)]
  unfold spectral amplitude weight;congr 1
  apply sum_congr rfl;intro d hd
  have hd':d≤k:=by have:=mem_range.mp hd;omega
  simp only [List.map_replicate,List.prod_replicate,half_character hd'];ring

theorem ballot_factor (m j:ℕ):
    (ordinary (2*m+j) j:ℝ)=((2*m+j).choose m:ℝ)*(j+1)/(m+j+1):=by
  cases m with
  | zero=>simp [max_spin_channel,div_self (show (j:ℝ)+1≠0 by positivity)]
  | succ m=>
    let n:=2*(m+1)+j
    have h:=ordinary_ballot n (m+1) j rfl
    change ordinary n j+n.choose m=n.choose (m+1) at h
    have hb:(ordinary n j:ℝ)+(n.choose m:ℝ)=n.choose (m+1):=by exact_mod_cast h
    have hr:=Nat.choose_succ_right_eq n m
    rw [show n-m=m+j+2 by dsimp [n];omega] at hr
    have hn:(n.choose (m+1):ℝ)*((m:ℝ)+1)=(n.choose m:ℝ)*((m:ℝ)+j+2):=by exact_mod_cast hr
    change (ordinary n j:ℝ)=(n.choose (m+1):ℝ)*(j+1)/((↑(m+1:ℕ):ℝ)+j+1)
    push_cast;apply (eq_div_iff (by positivity)).mpr
    linear_combination ((m:ℝ)+j+2)*hb+hn

/-- k≥m+j already suffices for the ordinary formula; k≥n is not required. -/
theorem finite_level_count {k m j:ℕ}(hk:1≤k)(hwall:m+j≤k):
    (states k (2*m+j) j:ℝ)=((2*m+j).choose m:ℝ)*(j+1)/(m+j+1):=by
  rw [exact_channels hk (by omega),cutoff_invisible (by omega),ballot_factor]

theorem first_clipping {k m j:ℕ}(hk:1≤k)(hj:j≤k)(hwall:m+j=k+1):
    (states k (2*m+j) j:ℝ)+1=((2*m+j).choose m:ℝ)*(j+1)/(m+j+1):=by
  rw [exact_channels hk hj,←ballot_factor]
  exact_mod_cast (first_missing_channel (k:=k) (n:=2*m+j) (j:=j) (by omega) (by omega)).symm

theorem full_polarization {k n:ℕ}(hk:1≤k)(hn:n≤k):states k n n=1:=by
  rw [exact_channels hk hn,cutoff_invisible (by omega),max_spin_channel]

end
end LQG.Phenomenology.Horizon.Rotation
#print axioms LQG.Phenomenology.Horizon.Rotation.finite_level_count
#print axioms LQG.Phenomenology.Horizon.Rotation.first_clipping
