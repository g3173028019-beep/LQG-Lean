import LQG.Continuum.HanOriginalShapeRatios
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
/-! One common modulus in ALL four geometric directions. The chosen
interior chart expresses a side length as (2+u/N) times the reference
cube length, N=k+1, u a nonnegative lattice offset. The factor two
means one full reference length of room to smooth the transfer trace;
this chart is unbounded above. -/
noncomputable section
open Real Filter Finset
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
def interiorSide (k u:ℕ):ℕ:=k+(k+1+u)
def shapeSample (k m:ℕ)(t g:ℝ)(h:ℝ≥0)(u:Fin 4→ℕ):ℝ:=
 shapeRatio k (interiorSide k (u 0)) (interiorSide k (u 1))
   (interiorSide k (u 2)) (interiorSide k (u 3)) m t g h
private theorem from_ordered (F:ℕ→ℝ)(n:ℕ)
 (modu:∀i j:ℕ,0≤F i-F (i+j) ∧ ((n+i:ℕ)+1:ℝ)*(F i-F (i+j))≤j):
 ∀u v:ℕ,dist (F u) (F v)≤dist (u:ℝ) (v:ℝ)/(n+1):=by
 have forward(u v:ℕ)(uv:u≤v):dist (F u) (F v)≤dist (u:ℝ) (v:ℝ)/(n+1):=by
   have A:=modu u (v-u)
   have e:u+(v-u)=v:=by omega
   rw [e,Nat.cast_sub uv] at A
   rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg A.1,abs_of_nonpos (by exact_mod_cast (sub_nonpos.mpr (show (u:ℝ)≤(v:ℝ) by exact_mod_cast uv)))]
   apply (le_div_iff₀ (by positivity)).mpr
   push_cast at A
   nlinarith only [A.2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) u) A.1]
 intro u v;rcases le_total u v with g|g
 · exact forward u v g
 · simpa only [dist_comm] using forward v u g

/-- Exact lattice inequality; the metric on the right is the sum of
the four ACTUAL edge-length changes in reference units. -/
theorem four_dimension_modulus {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀k:ℕ,∀u v:Fin 4→ℕ,
 dist (shapeSample k m t g h u) (shapeSample k m t g h v)≤
 ∑i:Fin 4,dist (u i:ℝ) (v i:ℝ)/((k:ℝ)+1):=by
 filter_upwards [true_shape_modulus ht nt g hp,eventually_ge_atTop (1:ℕ)] with m cert hm
 intro k u v
 have tp:0<t:=lt_of_lt_of_le (by norm_num [lowerT]:0<lowerT) ht.1
 let f:=fun a b c d=>shapeRatio k (interiorSide k a) (interiorSide k b)
    (interiorSide k c) (interiorSide k d) m t g h
 let D:=fun u v:ℕ=>dist (u:ℝ) (v:ℝ)/((k:ℝ)+1)
 have cyc(a b c d):f a b c d=f b c d a:=ratio_cycle .. hm tp
 have line(a b c u v):dist (f a b c u) (f a b c v)≤D u v:=by
   let F:=fun i=>f a b c i
   have G(i j:ℕ):0≤F i-F (i+j) ∧ ((((k+1)+i:ℕ):ℝ)+1)*(F i-F (i+j))≤j:=by
     have e:=cert k (interiorSide k a) (interiorSide k b) (interiorSide k c)
       (by dsimp [interiorSide];omega) (by dsimp [interiorSide];omega)
       (by dsimp [interiorSide];omega) (k+1+i) j
     simpa only [F,f,interiorSide,Nat.add_assoc] using e
   have bound:=from_ordered F (k+1) G u v
   have d0:0≤dist (u:ℝ) (v:ℝ):=dist_nonneg
   exact bound.trans (div_le_div_of_nonneg_left d0 (by positivity) (by push_cast;linarith))
 have one(a b c d x):dist (f a b c d) (f x b c d)≤D a x:=by
   rw [cyc a b c d,cyc x b c d];exact line b c d a x
 have two(a b c d x):dist (f a b c d) (f a x c d)≤D b x:=by
   rw [cyc a b c d,cyc a x c d];exact one b c d a x
 have three(a b c d x):dist (f a b c d) (f a b x d)≤D c x:=by
   rw [cyc a b c d,cyc a b x d];exact two b c d a x
 let A:=f (u 0) (u 1) (u 2) (u 3)
 let B:=f (v 0) (u 1) (u 2) (u 3)
 let C:=f (v 0) (v 1) (u 2) (u 3)
 let E:=f (v 0) (v 1) (v 2) (u 3)
 let F:=f (v 0) (v 1) (v 2) (v 3)
 have ab:dist A B≤D (u 0) (v 0):=one ..;have bc:dist B C≤D (u 1) (v 1):=two ..
 have ce:dist C E≤D (u 2) (v 2):=three ..;have ef:dist E F≤D (u 3) (v 3):=line ..
 change dist A F≤∑i:Fin 4,D (u i) (v i)
 rw [Fin.sum_univ_four]
 linarith only [dist_triangle A B F,dist_triangle B C F,dist_triangle C E F,ab,bc,ce,ef]

/-- Independent simultaneous rounding of the four periods changes the
observable by o(1) if each physical side moves by o(1). No assumption
that even a single absolute partition converges. -/
theorem same_physical_rectangle {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h)
 (k:ℕ→ℕ)(u v:ℕ→Fin 4→ℕ)
 (close:∀i,Tendsto (fun m=>dist (u m i:ℝ) (v m i:ℝ)/((k m:ℝ)+1)) atTop (𝓝 0)):
 Tendsto (fun m=>dist (shapeSample (k m) m t g h (u m)) (shapeSample (k m) m t g h (v m)))
 atTop (𝓝 0):=by
 have upper:Tendsto (fun m=>∑i:Fin 4,dist (u m i:ℝ) (v m i:ℝ)/((k m:ℝ)+1)) atTop (𝓝 0):=by
   simpa using tendsto_finsetSum Finset.univ (fun i _=>close i)
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
 · exact Eventually.of_forall (fun _=>dist_nonneg)
 · filter_upwards [four_dimension_modulus ht nt g hp] with m M
   exact M (k m) (u m) (v m)
#print axioms four_dimension_modulus
#print axioms same_physical_rectangle
end LQG.Continuum.HanBulk
