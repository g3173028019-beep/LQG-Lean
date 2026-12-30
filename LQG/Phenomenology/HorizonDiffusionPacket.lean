import LQG.Phenomenology.HorizonEntropySlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Exact half-spectrum packet at finite Chern–Simons level
The two spectral edges of the SU(2) fusion walk both contribute to a
closed, even-length history. The middle eigenvalue, when present,
vanishes for positive length. This exact reduction is the starting
point for the simultaneous diffusive level/puncture-number limit.
-/
namespace LQG.Phenomenology.Horizon.Diffusion
open LQG.Phenomenology.Horizon Real Set Filter Finset
open scoped BigOperators Topology
noncomputable section

def size (k:ℕ) : ℝ:=(k:ℝ)+2
def alpha (j:ℕ) : ℝ:=((j:ℝ)+1)*π
def coreMode (k n j:ℕ):ℝ:=sin (phase k (j+1))^2*cos (phase k (j+1))^(2*n)
def leftMode (k n j:ℕ):ℝ:=if 2*(j+1)<k+2 then coreMode k n j else 0
def diffMode (k n j:ℕ):ℝ:=size k^2*leftMode k n j

theorem phase_rep (k j:ℕ) : phase k (j+1)=alpha j/size k:=by simp [phase,alpha,size]
theorem size_pos (k:ℕ) : 0<size k:=by unfold size;positivity
theorem alpha_pos (j:ℕ) : 0<alpha j:=by unfold alpha;positivity [pi_pos]

theorem reflected_angle {k j:ℕ} (hj:j≤k) :
    phase k (k-j+1)=π-phase k (j+1) := by
  simp only [phase,Nat.cast_add,Nat.cast_sub hj,Nat.cast_one]
  field_simp [show (k:ℝ)+2≠0 by positivity];ring

theorem core_reflect {k j:ℕ} (hj:j≤k) (n:ℕ) : coreMode k n (k-j)=coreMode k n j:=by
  unfold coreMode;rw [reflected_angle hj,sin_pi_sub,cos_pi_sub]
  simp [pow_mul]

theorem paired {k j n:ℕ} (hj:j≤k) (hn:0<n) :
    coreMode k n j=leftMode k n j+leftMode k n (k-j):=by
  unfold leftMode
  by_cases hL:2*(j+1)<k+2
  · rw [ite_eq_left hL,ite_eq_right (by omega),add_zero]
  · rw [ite_eq_right hL,zero_add]
    by_cases hR:2*(k-j+1)<k+2
    · rw [ite_eq_left hR,core_reflect hj]
    · rw [ite_eq_right hR]
      have h : 2*(j+1)=k+2:=by omega
      have hv : phase k (j+1)=π/2:=by
        have hh:(2:ℝ)*((j:ℝ)+1)=(k:ℝ)+2:=by exact_mod_cast h
        rw [phase_rep,alpha,size]
        rw [←hh]
        field_simp [show (j:ℝ)+1≠0 by positivity]
      simp [coreMode,hv,show 2*n≠0 by omega]

theorem reflected_sum (k n:ℕ) (hn:0<n):
    ∑j ∈range (k+1),coreMode k n j=2*∑j ∈range (k+1),leftMode k n j :=by
  have hR:=sum_range_reflect (leftMode k n) (k+1)
  simp only [Nat.add_sub_cancel] at hR
  calc
    _=∑j ∈range (k+1),(leftMode k n j+leftMode k n (k-j)):=by
      apply sum_congr rfl;intro j hj;exact paired (by have := mem_range.mp hj;omega) hn
    _=_:=by rw [sum_add_distrib,hR];ring

theorem exact_packet (k n:ℕ) (hn:0<n):
    size k^3*((channels k (2*n) 0:ℝ)/4^n)=4*∑'j:ℕ,diffMode k n j:=by
  have htail (j) (hj:j∉range (k+1)) : diffMode k n j=0 :=by
    have h: k+1≤j:=by simpa using hj
    simp [diffMode,leftMode,show ¬2*(j+1)<k+2 by omega]
  rw [tsum_eq_sum htail]
  have hx (j:ℕ) : sin (phase k (j+1))^2*(2*cos (phase k (j+1)))^(2*n)=4^n*coreMode k n j:=by
    rw [mul_pow,show (2:ℝ)^(2*n)=4^n by rw [pow_mul];norm_num];unfold coreMode;ring
  rw [verlinde_half]
  simp_rw [hx]
  rw [←Finset.mul_sum,reflected_sum _ _ hn]
  unfold diffMode
  rw [←Finset.mul_sum]
  unfold size
  field_simp [show (4:ℝ)^n≠0 by positivity,show (k:ℝ)+2≠0 by positivity]
  <;> ring

end
end LQG.Phenomenology.Horizon.Diffusion

#print axioms LQG.Phenomenology.Horizon.Diffusion.exact_packet
