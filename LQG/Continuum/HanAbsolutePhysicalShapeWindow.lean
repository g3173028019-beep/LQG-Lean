import LQG.Continuum.HanCompactPhysicalShapes
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
/-! Restoring the absolute thermodynamic pressure rather than removing
a shape-dependent edge: a SINGLE frequently bounded physical reference
cube is sufficient for one common, positive, finite subsequential
continuum function of ALL interior rectangular box sides. Which
part is still missing is explicit: this theorem does not bound even
the one reference cube in the SL2 model or prove subsequence uniqueness. -/
noncomputable section
open Real Filter Finset
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
def absoluteSample (k m:ℕ)(t g:ℝ)(h:ℝ≥0)(u:Fin 4→ℕ):ℝ:=
 renBox (interiorSide k (u 0)) (interiorSide k (u 1))
  (interiorSide k (u 2)) (interiorSide k (u 3)) m t g h
def boxFactor (x:Fin 4→ℝ):ℝ:=∏i:Fin 4,(2+x i)
private theorem count_ratio (k:ℕ)(u:Fin 4→ℕ):
 ((vbox (interiorSide k (u 0)) (interiorSide k (u 1))
 (interiorSide k (u 2)) (interiorSide k (u 3)):ℕ):ℝ)/(vbox k k k k:ℝ)=
 boxFactor (fun i=>gridUnit k (u i)):=by
 have nz:0<(k:ℝ)+1:=by positivity
 simp only [vbox,period,interiorSide,boxFactor,Fin.prod_univ_four,gridUnit]
 push_cast
 field_simp <;> ring
theorem undo_reference (k m:ℕ)(t g:ℝ)(h:ℝ≥0)(u:Fin 4→ℕ)
 (c:0<renBox k k k k m t g h):
 absoluteSample k m t g h u=shapeSample k m t g h u*
 (renBox k k k k m t g h)^(boxFactor (fun i=>gridUnit k (u i))):=by
 rw [shapeSample,split_reference,count_ratio,Real.rpow_def_of_pos c]
 unfold absoluteSample
 rw [mul_right_comm,←exp_add]
 conv_rhs=>arg 1;congr;ring
 simp

theorem absolute_from_one_cube {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h)
 (k:ℕ→ℕ)(grow:Tendsto k atTop atTop)(M:ℝ)
 (bounded:∃ᶠm in atTop,renBox (k m) (k m) (k m) (k m) m t g h≤M):
 ∃φ:ℕ→ℕ,StrictMono φ ∧ ∃c∈Set.Icc (1:ℝ) M,
 Tendsto (fun s=>renBox (k (φ s)) (k (φ s)) (k (φ s)) (k (φ s)) (φ s) t g h) atTop (𝓝 c) ∧
 ∀x:Fin 4→ℝ,(∀i,0≤x i)→∃v∈Set.Icc (1:ℝ) (c^boxFactor x),∀u:ℕ→Fin 4→ℕ,
 (∀i,Tendsto (fun s=>gridUnit (k (φ s)) (u s i)) atTop (𝓝 (x i)))→
 Tendsto (fun s=>absoluteSample (k (φ s)) (φ s) t g h (u s)) atTop (𝓝 v):=by
 classical
 let C:=fun m=>renBox (k m) (k m) (k m) (k m) m t g h
 have floor:=compensated_even_floor ht nt g hp
 have low:∀ᶠm in atTop,1≤C m:=floor.mono (fun m H=>H ..)
 have freq:∃ᶠm in atTop,C m∈Set.Icc (1:ℝ) M:=
   (bounded.and_eventually low).mono (fun m v=>⟨v.2,v.1⟩)
 obtain ⟨c,cr,ψ,hψ,Cl⟩:=isCompact_Icc.tendsto_subseq' freq
 obtain ⟨ρ,hρ,F⟩:=compact_shape_along_cutoff ht nt g hp (k∘ψ) ψ
   (grow.comp hψ.tendsto_atTop) hψ.tendsto_atTop
 let φ:=ψ∘ρ
 have hg:StrictMono φ:=hψ.comp hρ
 have Cc:Tendsto (fun s=>C (φ s)) atTop (𝓝 c):=Cl.comp hρ.tendsto_atTop
 have cp:0<c:=zero_lt_one.trans_le cr.1
 refine ⟨φ,hg,c,cr,Cc,?_⟩;intro x xp
 obtain ⟨r,rr,R⟩:=F x xp
 have actual(u:ℕ→Fin 4→ℕ)(U:∀i,Tendsto (fun s=>gridUnit (k (φ s)) (u s i)) atTop (𝓝 (x i))):
   Tendsto (fun s=>absoluteSample (k (φ s)) (φ s) t g h (u s)) atTop (𝓝 (r*c^(boxFactor x))):=by
   have V:Tendsto (fun s=>boxFactor (fun i=>gridUnit (k (φ s)) (u s i))) atTop (𝓝 (boxFactor x)):=
     tendsto_finsetProd univ (fun i _=>tendsto_const_nhds.add (U i))
   have A:Tendsto (fun s=>shapeSample (k (φ s)) (φ s) t g h (u s)*
    (C (φ s))^(boxFactor (fun i=>gridUnit (k (φ s)) (u s i)))) atTop (𝓝 (r*c^(boxFactor x))):=
       (R u U).mul (Cc.rpow V (.inl cp.ne'))
   apply A.congr'
   filter_upwards [hg.tendsto_atTop.eventually low] with s l
   exact (undo_reference _ _ _ _ _ _ (zero_lt_one.trans_le l)).symm
 let grid:=fun s i=>gridOffset (k (φ s)) (x i)
 have G(i):Tendsto (fun s=>gridUnit (k (φ s)) (grid s i)) atTop (𝓝 (x i)):=
   grid_tends (k∘φ) (grow.comp hg.tendsto_atTop) _ (xp i)
 have lo:1≤r*c^(boxFactor x):=by
   apply ge_of_tendsto (actual grid G)
   filter_upwards [hg.tendsto_atTop.eventually floor] with s base
   exact base .. 
 exact ⟨_,⟨lo,by simpa only [one_mul] using mul_le_mul_of_nonneg_right rr.2 (Real.rpow_nonneg cp.le (boxFactor x))⟩,actual⟩
#print axioms undo_reference
#print axioms absolute_from_one_cube
end LQG.Continuum.HanBulk
