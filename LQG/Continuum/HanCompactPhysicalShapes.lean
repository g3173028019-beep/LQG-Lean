import LQG.Continuum.HanFourShapeModulus
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
/-! Genuine four-shape compactness, with no assumed convergence of
even a reference partition. One cutoff subsequence works for every
interior real shape and ANY lattice rounding of its four sides. Only
the common density measured on the isotropic reference cube has been
removed; neither a nonzero limiting ratio nor uniqueness between
different subsequences follows from this theorem. -/
noncomputable section
open Filter Finset Real
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
def gridOffset (k:ℕ)(x:ℝ):ℕ:=⌊((k:ℝ)+1)*x⌋₊
def gridUnit (k a:ℕ):ℝ:=(a:ℝ)/((k:ℝ)+1)
theorem grid_tends (k:ℕ→ℕ)(grow:Tendsto k atTop atTop)(x:ℝ)(xp:0≤x):
 Tendsto (fun m=>gridUnit (k m) (gridOffset (k m) x)) atTop (𝓝 x):=by
 have sm:Tendsto (fun m=>1/((k m:ℝ)+1)) atTop (𝓝 0):=
   tendsto_one_div_add_atTop_nhds_zero_nat.comp grow
 have lo:Tendsto (fun m=>x-1/((k m:ℝ)+1)) atTop (𝓝 x):=by simpa using tendsto_const_nhds.sub sm
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
 · filter_upwards with m
   have A:=Nat.lt_floor_add_one (((k m:ℝ)+1)*x)
   change _≤(gridOffset (k m) x:ℝ)/_
   apply (le_div_iff₀ (by positivity)).mpr
   dsimp [gridOffset]
   rw [sub_mul,div_mul_cancel₀ _ (by positivity : (k m:ℝ)+1≠0)]
   linarith only [A]
 · filter_upwards with m
   apply (div_le_iff₀ (by positivity)).mpr
   simpa [gridOffset,mul_comm] using Nat.floor_le (show 0≤((k m:ℝ)+1)*x by positivity)
private theorem grid_distance (k a b:ℕ):
 dist (a:ℝ) (b:ℝ)/((k:ℝ)+1)=dist (gridUnit k a) (gridUnit k b):=by
 simp only [gridUnit,Real.dist_eq,←sub_div,abs_div,abs_of_pos (show 0<(k:ℝ)+1 by positivity)]

/-- Along one growing reference-box scale k_m, k_m→∞, there is a
common entire four-shape subsequential profile on side ratios
(2+x₁,…,2+x₄), 0≤x_i<∞, with no upper-aspect cutoff required.
All measurements in the conclusion are the original signed finite
integrals with their common reference-volume normalization. -/
theorem compact_shape_along_cutoff {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h)
 (k cut:ℕ→ℕ)(grow:Tendsto k atTop atTop)(cofinal:Tendsto cut atTop atTop):
 ∃φ:ℕ→ℕ,StrictMono φ ∧ ∀x:Fin 4→ℝ,(∀i,0≤x i)→
 ∃z∈Set.Icc (0:ℝ) 1,∀u:ℕ→Fin 4→ℕ,
 (∀i,Tendsto (fun m=>gridUnit (k (φ m)) (u m i)) atTop (𝓝 (x i)))→
 Tendsto (fun m=>shapeSample (k (φ m)) (cut (φ m)) t g h (u m)) atTop (𝓝 z):=by
 classical
 let F:=fun m=>shapeSample (k m) (cut m) t g h
 have bbox:∀ᶠm in atTop,∀u:Fin 4→ℕ,F m u∈Set.Icc (0:ℝ) 1:=by
   filter_upwards [cofinal.eventually (reference_range ht nt g hp)] with m H;intro u
   have a:=H (k m) (interiorSide (k m) (u 0)) (interiorSide (k m) (u 1))
     (interiorSide (k m) (u 2)) (interiorSide (k m) (u 3))
     (by dsimp [interiorSide];omega) (by dsimp [interiorSide];omega)
     (by dsimp [interiorSide];omega) (by dsimp [interiorSide];omega)
   exact ⟨a.1.le,a.2⟩
 let mesh:=fun m (q:Fin 4→ℝ) i=>gridOffset (k m) (q i)
 let S:=fun m (q:Fin 4→ℚ)=>F m (mesh m (fun i=>(q i:ℝ)))
 let A:=fun m (q:Fin 4→ℚ)=>(⟨min 1 (max 0 (S m q)),le_min zero_le_one (le_max_left ..),min_le_left ..⟩:Set.Icc (0:ℝ) 1)
 obtain ⟨y,φ,hφ,H⟩:=CompactSpace.tendsto_subseq A
 have bound:=hφ.tendsto_atTop.eventually bbox
 have shape:=hφ.tendsto_atTop.eventually (cofinal.eventually (four_dimension_modulus ht nt g hp))
 have Q(q:Fin 4→ℚ):Tendsto (fun m=>S (φ m) q) atTop (𝓝 (y q:ℝ)):=by
   have T:=continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp H) q)
   apply T.congr';filter_upwards [bound] with m hb
   have P:=hb (mesh (φ m) (fun i=>(q i:ℝ)))
   change min 1 (max 0 (S (φ m) q))=S (φ m) q
   exact (congrArg (min 1) (max_eq_right P.1)).trans (min_eq_right P.2)
 have difference (u v:ℕ→Fin 4→ℕ)(a b:Fin 4→ℝ)
   (U:∀i,Tendsto (fun m=>gridUnit (k (φ m)) (u m i)) atTop (𝓝 (a i)))
   (V:∀i,Tendsto (fun m=>gridUnit (k (φ m)) (v m i)) atTop (𝓝 (b i)))
   {e:ℝ}(room:∑i:Fin 4,dist (a i) (b i)<e):
   ∀ᶠm in atTop,dist (F (φ m) (u m)) (F (φ m) (v m))<e:=by
   have D:=tendsto_finsetSum Finset.univ (fun i _=>(U i).dist (V i))
   filter_upwards [shape,D.eventually_lt_const room] with m B close
   have w:=B (k (φ m)) (u m) (v m)
   simp only [grid_distance] at w
   exact w.trans_lt close
 refine ⟨φ,hφ,?_⟩;intro x xp
 let X:=fun m=>mesh (φ m) x
 have Xlim(i):Tendsto (fun m=>gridUnit (k (φ m)) (X m i)) atTop (𝓝 (x i)):=
   grid_tends (k∘φ) (grow.comp hφ.tendsto_atTop) _ (xp i)
 have cauchy:CauchySeq (fun m=>F (φ m) (X m)):=by
   apply Metric.cauchySeq_iff.mpr;intro ε ep
   choose q l r using fun i:Fin 4=>exists_rat_btwn (show x i<x i+ε/16 by linarith)
   let Y:=fun m=>mesh (φ m) (fun i=>(q i:ℝ))
   have Ylim(i):Tendsto (fun m=>gridUnit (k (φ m)) (Y m i)) atTop (𝓝 (q i:ℝ)):=
     grid_tends (k∘φ) (grow.comp hφ.tendsto_atTop) _ ((xp i).trans (l i).le)
   have small(i):dist (x i) (q i:ℝ)<ε/16:=by
     rw [Real.dist_eq,abs_of_neg (sub_neg.mpr (l i))];linarith only [r i]
   have close:=difference X Y x _ Xlim Ylim (e:=ε/3) (by
     rw [Fin.sum_univ_four];linarith only [small 0,small 1,small 2,small 3,ep])
   obtain ⟨N,pN⟩:=eventually_atTop.mp close
   obtain ⟨K,pK⟩:=Metric.cauchySeq_iff.mp (Q q).cauchySeq (ε/3) (by positivity)
   refine ⟨max K N,?_⟩;intro m hm n hn
   have m1:=pN m ((le_max_right ..).trans hm)
   have n1:=pN n ((le_max_right ..).trans hn)
   have q1:dist (F (φ m) (Y m)) (F (φ n) (Y n))<ε/3:=pK m ((le_max_left ..).trans hm) n ((le_max_left ..).trans hn)
   calc
    _ ≤ dist (F (φ m) (X m)) (F (φ m) (Y m))+dist (F (φ m) (Y m)) (F (φ n) (X n)):=dist_triangle ..
    _ ≤ _ := add_le_add_left (dist_triangle (F (φ m) (Y m)) (F (φ n) (Y n)) (F (φ n) (X n))) _
    _ < ε:=by rw [dist_comm (F (φ n) (Y n)) (F (φ n) (X n))];linarith
 obtain ⟨z,Z⟩:=cauchySeq_tendsto_of_complete cauchy
 have zr:z∈Set.Icc (0:ℝ) 1:=isClosed_Icc.mem_of_tendsto Z (bound.mono (fun m b=>b (X m)))
 refine ⟨z,zr,?_⟩;intro u U
 apply Metric.tendsto_atTop.mpr;intro ε ep
 have small:=difference u X x x U Xlim (e:=ε/2) (by simpa using half_pos ep)
 obtain ⟨N,pN⟩:=eventually_atTop.mp small
 obtain ⟨K,pK⟩:=Metric.tendsto_atTop.mp Z (ε/2) (half_pos ep)
 refine ⟨max K N,?_⟩;intro m hm
 exact lt_of_le_of_lt (dist_triangle _ (F (φ m) (X m)) z)
   (by linarith only [pN m ((le_max_right ..).trans hm),pK m ((le_max_left ..).trans hm)])
theorem original_compact_shape_family {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h)
 (k:ℕ→ℕ)(grow:Tendsto k atTop atTop):
 ∃φ:ℕ→ℕ,StrictMono φ ∧ ∀x:Fin 4→ℝ,(∀i,0≤x i)→
 ∃z∈Set.Icc (0:ℝ) 1,∀u:ℕ→Fin 4→ℕ,
 (∀i,Tendsto (fun m=>gridUnit (k (φ m)) (u m i)) atTop (𝓝 (x i)))→
 Tendsto (fun m=>shapeSample (k (φ m)) (φ m) t g h (u m)) atTop (𝓝 z):=
 compact_shape_along_cutoff ht nt g hp k id grow tendsto_id
#print axioms original_compact_shape_family
end LQG.Continuum.HanBulk
