import LQG.Continuum.ComparisonOccupation
/-! Exact identity at D=3m: the true capped physical face (vacuum restored
once) equals a normalized geometric product expectation with an explicit
energy truncation and its finite condensate-strand remainder. -/
noncomputable section
open scoped BigOperators
namespace LQG.Continuum.CenterResidue
open HanFace

def stripped (b:Bool) (t:ℝ) (m H:ℕ) :=
  if H≤3*m+1 then probe b t (residue H)*
    (1-((sgn b*t^3)⁻¹)^(m-rounded H+1)) else 0

def adjusted (b:Bool) (t:ℝ) (m:ℕ) :=
  (1-(sgn b*t^3)⁻¹)*measureFactor (fug t (3*m))*
    (signedFace (t^3/4) (3*m+1) b /(sgn b*t^3)^m)

theorem fibres_as_tsum (b:Bool) (t:ℝ) (m:ℕ) :
    (signedFace (t^3/4) (3*m+1) b+1)/(sgn b*t^3)^m =
      ∑' n:Fin (3*m)→ℕ, fibreNorm b (t^3/4) (totalEnergy (grades (3*m)) n)
        (productWeight (micro t (3*m)) n) m := by
  let S := Fintype.piFinset (fun _:Fin (3*m)=>Finset.range (3*m+2))
  let Φ := fun n:Fin (3*m)→ℕ => fibreNorm b (t^3/4) (totalEnergy (grades (3*m)) n)
    (productWeight (micro t (3*m)) n) m
  have he {n:Fin (3*m)→ℕ} (h:n∉S) : 3*m+1<totalEnergy (grades (3*m)) n := by
    by_contra! hn
    apply h;apply Fintype.mem_piFinset.mpr;intro i
    have hi : 1≤grades (3*m) i := by dsimp [grades,cas]; nlinarith
    have h1 : n i≤grades (3*m) i*(n i) := by simpa using Nat.mul_le_mul_right (n i) hi
    have h2 := Finset.single_le_sum (s:=Finset.univ) (f:=fun i=>grades (3*m) i*(n i)) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    exact Finset.mem_range.mpr (by change n i<3*m+2; unfold totalEnergy at hn;omega)
  change _=∑' n,Φ n
  rw [tsum_eq_sum (s:=S) (fun n hn=>by simp [Φ,fibreNorm,(he hn).not_ge]),
    finite_center_fibres, Finset.sum_div]
  apply Finset.sum_bij (fun h _ i => (h i).val)
  · intro h _;apply Fintype.mem_piFinset.mpr;intro i;exact Finset.mem_range.mpr (h i).isLt
  · intro h _ h' _ hEq
    funext i;apply Fin.ext;exact congrFun hEq i
  · intro n hn; refine ⟨fun i=>⟨n i,Finset.mem_range.mp ((Fintype.mem_piFinset.mp hn) i)⟩,Finset.mem_univ _,rfl⟩
  · intro n _
    have hE : totalEnergy (grades (3*m)) (fun i=>(n i).val)=highE n := by
      simp [totalEnergy,highE,grades,Nat.mul_comm]
    have hw : productWeight (micro t (3*m)) (fun i=>(n i).val)=highW (t^3/4) n := rfl
    simp only [Φ,fibreNorm,hE,hw,show 4*(t^3/4)=t^3 by ring]
    split_ifs <;> simp_all

theorem micro_relative_packet {t:ℝ} (ht:0<t) {D:ℕ} (n:Fin D→ℕ) :
    productWeight (micro t D) n /t^(totalEnergy (grades D) n)=productWeight (fug t D) n := by
  simpa only [physical_relative ht] using recouple (grades D) (fug t D) ht n

/-- The prefactor appears on both sides; it is <=1 and positive, uniformly in
D. Cancelling it prematurely in the signed/unsigned comparison loses control. -/
theorem normalized_identity (b:Bool) {t:ℝ} (ht:1<t) (m:ℕ) :
    adjusted b t m + (1-(sgn b*t^3)⁻¹)*measureFactor (fug t (3*m))/(sgn b*t^3)^m =
      measureFactor (fug t (3*m))* ∑' n:Fin (3*m)→ℕ,
       productWeight (fug t (3*m)) n * stripped b t m (totalEnergy (grades (3*m)) n) := by
  let y := sgn b*t^3
  let P := measureFactor (fug t (3*m))
  have hr : 0<1-y⁻¹ := by
    have ht0 : 0<t := by linarith
    have ha : |y⁻¹|<1 := by
      dsimp [y];rw [abs_inv,abs_mul,show |sgn b|=1 by cases b <;> norm_num [sgn],one_mul,
        abs_of_pos (pow_pos ht0 3),inv_lt_one₀ (pow_pos ht0 3)]
      exact one_lt_pow₀ ht (by decide)
    exact sub_pos.mpr ((le_abs_self _).trans_lt ha)
  calc _ = (1-y⁻¹)*P*((signedFace (t^3/4) (3*m+1) b+1)/y^m) := by unfold adjusted;dsimp [P,y];ring
       _ = P*((1-y⁻¹)* ∑' n:Fin (3*m)→ℕ, fibreNorm b (t^3/4) (totalEnergy (grades (3*m)) n)
           (productWeight (micro t (3*m)) n) m) := by rw [show y=sgn b*t^3 by rfl,fibres_as_tsum];ring
       _ = _ := by
          rw [←tsum_mul_left];congr 1;apply tsum_congr;intro n
          by_cases h : totalEnergy (grades (3*m)) n≤3*m+1
          · rw [finite_fibre_formula b ht h,micro_relative_packet (by linarith:0<t),stripped,if_pos h]
            change (1-y⁻¹)*(_/(1-y⁻¹))=_
            field_simp [hr.ne'] <;> ring
          · simp [fibreNorm,stripped,h]
#print axioms fibres_as_tsum
#print axioms normalized_identity
end LQG.Continuum.CenterResidue
