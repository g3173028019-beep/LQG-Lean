import LQG.Continuum.PositiveThermalMoments
import LQG.Continuum.HanFiniteExceptionalFugacities
/-! A signed noncompact spin-foam box at positive fugacity, not an
independent-face surrogate. In all coupling regions and for any
bulk subtraction, the even-time physical samples form a Stieltjes
power-moment sequence. Its Gram inequalities survive taking joint
large-area / growing-spatial-slice limits, even when a one-step
negative spectrum exists and the microscopic Hilbert rank diverges.
The existence of those continuum limits is not asserted. -/
noncomputable section
open Filter Finset Real
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect ClockMoments

def subtracted (a b c n m:ℕ)(t g:ℝ)(h:ℝ≥0)(p:ℝ):ℝ:=
 compensated p (vbox a b c n)
 (rawBox (generators a b c n) (3*m+1) (t^3/4) g h)

theorem true_clock_moments (a b c:ℕ){m:ℕ}(hm:1 ≤ m){t:ℝ}(tp:0<t)(g:ℝ)
 (h:ℝ≥0)(p:ℝ):
 ∃d:ℕ,∃w:Fin d→ℝ,(∀i,0 ≤ w i) ∧
 ∀n:ℕ,subtracted a b c n m t g h p=powerSum w (n+1):=by
  obtain ⟨L,_⟩:=universal_levels a b c hm tp g
  let V:=sliceCells a b c
  let K:=siteFactor h (t^3/4) (3*m+1)
  let C:=exp (-p*(V:ℝ))*K^V
  let w:=fun i=>(C*|L.value i|)^2
  refine ⟨L.dim,w,fun i=>sq_nonneg _,?_⟩
  intro n
  have sz:vbox a b c n=V*period n:=rfl
  have ex:exp (-p*((V*period n:ℕ):ℝ))=exp (-p*(V:ℝ))^(period n):=by
    rw [←Real.exp_natCast_mul];push_cast;congr 1;ring
  rw [subtracted,raw_normalized_box a b c n hm tp g h,compensated,sz,ex,
      cylinder_moment L,←mul_assoc,pow_mul,←mul_pow,mul_sum]
  apply sum_congr rfl;intro i _
  change C^(period n)*|L.value i|^(period n)=((C*|L.value i|)^2)^(n+1)
  rw [←mul_pow,←pow_mul];rfl

theorem signed_hankel (a b c:ℕ){m:ℕ}(hm:1 ≤ m){t:ℝ}(tp:0<t)(g:ℝ)
 (h:ℝ≥0)(p:ℝ){κ:Type*}[Fintype κ](x:κ→ℝ)(l:κ→ℕ)(k:ℕ):
 0 ≤ ∑i,∑j,x i*x j*subtracted a b c (k+l i+l j) m t g h p:=by
  obtain ⟨_,w,pos,E⟩:=true_clock_moments a b c hm tp g h p
  have idx(i j:κ):k+l i+l j+1=k+1+l i+l j:=by omega
  simp_rw [E,idx]
  exact thermal_gram_pos w pos x l (k+1)

/-- If actual finite cutoff boxes converge along a fixed-physical-size
scaling sequence, every limiting additive-clock moment matrix is PSD.
Counts n are half-period minus one: the physical time is 2(n+1)a.
k_m,l_im may all grow; no zero-temperature or finite-rank assumption. -/
theorem continuum_hankel (a b c k:ℕ→ℕ){t:ℝ}(tp:0<t)(g:ℝ)(h:ℝ≥0)(p:ℕ→ℝ)
 {κ:Type*}[Fintype κ](l:ℕ→κ→ℕ)(G:κ→κ→ℝ)
 (limits:∀i j,Tendsto (fun m=>
 subtracted (a m) (b m) (c m) (k m+l m i+l m j) m t g h (p m)) atTop (𝓝 (G i j)))
 (x:κ→ℝ):0 ≤ ∑i,∑j,x i*x j*G i j:=by
  apply limiting_gram _ G _ limits x
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  intro v
  exact signed_hankel (a m) (b m) (c m) hm tp g h (p m) v (l m) (k m)

theorem signed_two_clock (a b c:ℕ){m:ℕ}(hm:1 ≤ m){t:ℝ}(tp:0<t)(g:ℝ)
 (h:ℝ≥0)(p:ℝ)(k u v:ℕ):
 (subtracted a b c (k+u+v) m t g h p)^2 ≤
 subtracted a b c (k+u+u) m t g h p*subtracted a b c (k+v+v) m t g h p:=by
  obtain ⟨_,w,pos,E⟩:=true_clock_moments a b c hm tp g h p
  rw [E,E,E]
  simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using two_clock_minor w pos (k+1) u v
#print axioms true_clock_moments
#print axioms continuum_hankel
end LQG.Continuum.HanBulk
