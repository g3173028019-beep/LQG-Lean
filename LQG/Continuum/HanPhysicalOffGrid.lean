import LQG.Continuum.HanOffGridClockTests
import LQG.Continuum.HanThreeClockRigidity
/-! Actual Han Eq.(29) clock continuation on a single physical spatial
box. Under convergence of its integer multiples T,2T,..., the very
same signed partition integrals at ANY sequence of allowed even lattice
periods tending to τT, τ>1, converge. No extra matching of Hilbert
spaces, transfer eigenvectors, or limits for noninteger times assumed.
The additive counterpressure can move arbitrarily with cutoff, but is
the SAME for the clocks in a given regulator. -/
noncomputable section
open Filter Real
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open ClockTest SpectralTail OffGridClock
private theorem take_anchor (L:List ℝ)(N k:ℕ):
 totalPower k (L.map (fun x=>x^N))=totalPower (N*k) L:=by
 induction L with
 | nil=>rfl
 | cons x xs ih=>simp only [List.map_cons,totalPower,ih,pow_mul]
private theorem integer_unwrap (L:List ℝ)(P:∀x∈L,0≤x)(n j:ℕ):
 let N:=n+1
 let J:=j+1
 let q:=(J:ℝ)/(N:ℝ)
 weighted 0 (fun x=>x^(q-1)) (L.map (fun w=>w^N))=totalPower J L:=by
 intro N J q
 have np:0<(N:ℝ):=by dsimp [N];positivity
 have jp:0<(J:ℝ):=by dsimp [J];positivity
 have qp:0<q:=div_pos jp np
 have eq:(N:ℝ)*q=(J:ℝ):=by dsimp [q];field_simp
 have e1:1+(q-1)=q:=by ring
 induction L with
 | nil=>rfl
 | cons w ys ih=>
   have wp:=P w (by simp)
   have wnp:=pow_nonneg wp N
   have e:w^N*(w^N)^(q-1)=w^J:=by
     rw [←Real.rpow_one_add' wnp (by linarith : 1+(q-1)≠0),e1,
         ←Real.rpow_natCast_mul wp N q,eq,Real.rpow_natCast]
   simp only [weighted,List.map_cons,pow_one,Nat.zero_add,totalPower,e,ih (fun y hy=>P y (by simp [hy]))]

/-- The target uses the actual physical count j_m (subtracted), never
an external analytic interpolation definition. The anchor counts n_m
may increase; no divisibility or rounding convention is imposed. -/
theorem later_time_for_every_rounding (a b c n:ℕ→ℕ){t:ℝ}(tp:0<t)(g:ℝ)(h:ℝ≥0)(pc:ℕ→ℝ)
 (Z:ℕ→ℝ)(integers:∀r,Tendsto
   (fun m=>boxClock (a m) (b m) (c m) (n m) (m+1) t g h (pc m) r) atTop (𝓝 (Z r)))
 (τ:ℝ)(late:1<τ):
 ∃v:ℝ,∀j:ℕ→ℕ,Tendsto (fun m=>((j m+1:ℕ):ℝ)/((n m+1:ℕ):ℝ)) atTop (𝓝 τ)→
 Tendsto (fun m=>subtracted (a m) (b m) (c m) (j m) (m+1) t g h (pc m)) atTop (𝓝 v):=by
 classical
 choose W positive measures using (fun m:ℕ=>actual_modes (a m) (b m) (c m) 0 (m+1) (by omega) tp g h (pc m))
 have raw(m r):subtracted (a m) (b m) (c m) r (m+1) t g h (pc m)=totalPower (r+1) (W m):=by
   simpa [boxClock] using measures m r
 let X:=fun m=>(W m).map (fun w=>w^(n m+1))
 have pos(m):∀x∈X m,0≤x:=by
   intro x hx;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx;exact pow_nonneg (positive m w hw) _
 have anchor(m r):boxClock (a m) (b m) (c m) (n m) (m+1) t g h (pc m) r=totalPower (r+1) (X m):=by
   have nonempty:1≤(n m+1)*(r+1):=Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
   rw [boxClock,raw,Nat.sub_add_cancel nonempty];exact (take_anchor ..).symm
 have moments(r):Tendsto (fun m=>totalPower (r+1) (X m)) atTop (𝓝 (Z r)):=by
   simpa only [anchor] using integers r
 let B:=|Z 0|+1
 have bp:0<B:=by dsimp [B];positivity
 have cap:∀ᶠm in atTop,totalPower 1 (X m)≤B:=
   ((moments 0).eventually_lt_const (show Z 0<B by dsimp [B];linarith [le_abs_self (Z 0)])).mono fun _ h=>h.le
 obtain ⟨v,V⟩:=rounded_tests X pos B bp cap Z moments (τ-1) (sub_pos.mpr late)
 refine ⟨v,?_⟩;intro j clock
 have H:=V (fun m=>((j m+1:ℕ):ℝ)/((n m+1:ℕ):ℝ)-1) (clock.sub_const 1)
 have id(m):weighted 0 (fun x=>x^(((j m+1:ℕ):ℝ)/((n m+1:ℕ):ℝ)-1)) (X m)=
   subtracted (a m) (b m) (c m) (j m) (m+1) t g h (pc m):=by
   rw [raw];exact integer_unwrap (W m) (positive m) (n m) (j m)
 simpa only [id] using H
#print axioms integer_unwrap
#print axioms later_time_for_every_rounding
end LQG.Continuum.HanBulk
