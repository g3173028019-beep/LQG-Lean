import LQG.Phenomenology.HorizonVerlinde

/-! # SU(2)_k fusion with arbitrary puncture spins
The doubled-label SU(2)_k fusion tensor is the physical input. Rather than
positing a modular S matrix diagonalization, explicitly solve one fusion
step by a finite sine telescope and upper-wall reflection. This is the
finite integer level of one topological sector, not a continuous level
of a rotating macroscopic horizon. See Engle et al., arXiv:1103.2723,
§1.1, Eqs. (8)–(14).
-/
namespace LQG.Phenomenology.Horizon.AllSpin

open LQG.Phenomenology.Horizon
open scoped BigOperators
noncomputable section

/-- Lower weight |a-b| and the number of ascending steps. For a,b≤k the
last output is min(a+b,2k-a-b), with steps of two (doubled spin). -/
def low (a b : ℕ) := max a b-min a b
def width (k a b : ℕ) := min (min a b) (k-max a b)
def output (a b j : ℕ) := low a b+2*j

theorem walls {k a b : ℕ} (ha : a≤k) (hb : b≤k) :
    output a b (width k a b)=min (a+b) (2*k-a-b) := by
  unfold output low width
  omega

theorem output_valid {k a b j : ℕ} (ha : a≤k) (hb : b≤k) (hj : j≤width k a b) :
    output a b j≤k := by
  have hh := walls ha hb
  unfold output at hh ⊢
  omega

theorem input_swap (k a b : ℕ) :
    width k a b=width k b a ∧ ∀j,output a b j=output b a j := by
  simp only [width,low,output,min_comm a b,max_comm a b,and_self,implies_true]

theorem mode_sine_pos {k d : ℕ} (hd : d≤k) : 0<Real.sin (phase k (d+1)) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold phase;positivity
  · unfold phase
    rw [div_lt_iff₀ (by positivity : 0<(k:ℝ)+2)]
    have h : ((d+1:ℕ):ℝ)<(k:ℝ)+2 := by exact_mod_cast (show d+1<k+2 by omega)
    nlinarith [mul_lt_mul_of_pos_right h Real.pi_pos]

def character (k d a : ℕ) := mode k d a/Real.sin (phase k (d+1))

private theorem sine_telescope (v : ℝ) (l : ℕ) (n : ℕ) :
    2*Real.sin v*(∑ j ∈ Finset.range n,Real.sin (((l:ℝ)+2*(j:ℝ)+1)*v)) =
      Real.cos ((l:ℝ)*v)-Real.cos (((l:ℝ)+2*(n:ℝ))*v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,Nat.cast_succ]
    let u:=((l:ℝ)+2*(n:ℝ)+1)*v
    have h : 2*Real.sin v*Real.sin u=Real.cos (u-v)-Real.cos (u+v) := by
      rw [Real.cos_sub,Real.cos_add];ring
    rw [show ((l:ℝ)+2*(n:ℝ)+1)*v=u by rfl]
    rw [h, show u-v=((l:ℝ)+2*(n:ℝ))*v by dsimp [u];ring,
      show u+v=((l:ℝ)+2*((n:ℝ)+1))*v by dsimp [u];ring]
    ring

theorem reflected_cosine {k a b : ℕ} (ha : a≤k) (hb : b≤k) (d : ℕ) :
    let θ:=phase k (d+1)
    Real.cos (((low a b:ℕ):ℝ)+2*((width k a b:ℕ)+1:ℝ) |> (· * θ)) =
      Real.cos (((a:ℝ)+(b:ℝ)+2)*θ) := by
  dsimp only
  let θ:=phase k (d+1)
  have hh := walls ha hb
  by_cases hs : a+b≤k
  · have hc : low a b+2*width k a b=a+b := by unfold output at hh;omega
    have hr : (low a b:ℝ)+2*(width k a b:ℝ)=(a:ℝ)+(b:ℝ) := by exact_mod_cast hc
    congr 2;linarith
  · have hc : low a b+2*width k a b=2*k-a-b := by unfold output at hh;omega
    have hc' : low a b+2*width k a b+a+b=2*k := by omega
    have hr : (low a b:ℝ)+2*(width k a b:ℝ)+(a:ℝ)+(b:ℝ)=2*(k:ℝ) := by exact_mod_cast hc'
    have hθ : ((k:ℝ)+2)*phase k (d+1) = ((d+1:ℕ):ℝ)*Real.pi := by
      unfold phase;field_simp [show (k:ℝ)+2≠0 by positivity]
    rw [show ((low a b:ℝ)+2*((width k a b:ℝ)+1))*phase k (d+1) =
        ((d+1:ℕ):ℝ)*(2*Real.pi)-((a:ℝ)+(b:ℝ)+2)*phase k (d+1) by
      linear_combination 2*hθ+phase k (d+1)*hr, Real.cos_nat_mul_two_pi_sub]

private theorem fusion_sine_sorted {k a b d : ℕ} (ha : a≤k) (hb : b≤k) (hab : a≤b) :
    2*Real.sin (phase k (d+1)) * (∑j ∈ Finset.range (width k a b+1),mode k d (output a b j)) =
    2*mode k d a*mode k d b := by
  let θ:=phase k (d+1)
  have h0 : ((low a b):ℝ)=(b:ℝ)-(a:ℝ) := by
    unfold low;rw [max_eq_right hab,min_eq_left hab,Nat.cast_sub hab]
  have hs := sine_telescope θ (low a b) (width k a b+1)
  have hh (j : ℕ) : mode k d (output a b j)=Real.sin (((low a b:ℕ):ℝ)+2*(j:ℝ)+1 |> (· * θ)) := by
    unfold mode output;push_cast;rfl
  simp_rw [hh]
  rw [hs,Nat.cast_succ,reflected_cosine ha hb d,h0]
  unfold mode
  change Real.cos (((b:ℝ)-a)*θ)-Real.cos (((a:ℝ)+b+2)*θ)=2*Real.sin (((a:ℝ)+1)*θ)*Real.sin (((b:ℝ)+1)*θ)
  rw [show ((b:ℝ)-a)*θ=((b:ℝ)+1)*θ-((a:ℝ)+1)*θ by ring,
      show ((a:ℝ)+b+2)*θ=((b:ℝ)+1)*θ+((a:ℝ)+1)*θ by ring,
      Real.cos_sub,Real.cos_add]
  ring

/-- Each column of the physical multispin fusion rule is diagonalized
without taking k to infinity or discarding the upper reflection. -/
theorem character_fusion {k a b d : ℕ} (ha : a≤k) (hb : b≤k) (hd : d≤k) :
    ∑j ∈ Finset.range (width k a b+1),mode k d (output a b j)=character k d a*mode k d b := by
  have hs : 2*Real.sin (phase k (d+1))*(∑j ∈ Finset.range (width k a b+1),mode k d (output a b j)) =
      2*mode k d a*mode k d b := by
    rcases le_total a b with hab|hba
    · exact fusion_sine_sorted ha hb hab
    · obtain ⟨hw,hout⟩:=input_swap k a b
      simp_rw [hw,hout]
      simpa only [mul_right_comm] using fusion_sine_sorted (d:=d) hb ha hba
  unfold character
  field_simp [(mode_sine_pos hd).ne']
  linarith

end
end LQG.Phenomenology.Horizon.AllSpin

#print axioms LQG.Phenomenology.Horizon.AllSpin.character_fusion
