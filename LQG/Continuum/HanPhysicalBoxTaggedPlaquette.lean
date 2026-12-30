import LQG.Continuum.HanPhysicalBoxDefectDensity
import LQG.Continuum.HanTranslationTag
import LQG.Continuum.HanUniformTaggedCounting
/-! Local version on the original noncompact ABSOLUTE source. Even at a
physically growing cubic period L≈ℒ_m, a chosen fundamental compressed
plaquette lies near either center in trace magnitude with probability
tending to one. This selects neither sign nor a continuum gauge field. -/
noncomputable section
open Finset Set MeasureTheory Filter
open scoped Topology
universe u
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue
variable {V:Type*}[AddCommGroup V][Fintype V]
theorem one_face_count {t:ℝ}(ht:t∈band)(δ:Axis→V)(g c:ℝ){m:ℕ}(hm:1 ≤ m)(v:V)(d:Plane){k:ℕ}(kp:0<k):
 absProbability δ t g m (offPeak δ g (v,d) c)≤1/(k:ℝ)+absProbability δ t g m (populated δ g c k):=by
  classical
  let μ:=ensemble δ t g m
  letI : IsProbabilityMeasure μ:=ensemble_probability ht δ g hm
  let E:=fun w:V=>offPeak δ g (w,d) c
  have eq(w:V):μ.real (E w)=absProbability δ t g m (offPeak δ g (v,d) c):=by
    rw [ensemble_real δ t g m (off_meas ..)]
    have H:=tagged_equal δ t g m v (w-v) d c
    rw [show v+(w-v)=w by abel] at H;exact H.symm
  have cover(X:CubeStar.Field V)(h:Fintype.card V≤k*(hits E X).card):X∈populated δ g c k:=by
    let addPlane:V↪V×Plane:=⟨fun w=>(w,d),fun _ _ q=>congrArg Prod.fst q⟩
    let M:Finset (V×Plane):=(hits E X).map addPlane
    have mc:M.card=(hits E X).card:=Finset.card_map _
    refine Set.mem_iUnion.mpr ⟨⟨M,by rwa [mc]⟩,Set.mem_iInter.mpr (fun p=>?_)⟩
    obtain ⟨w,hw,hw'⟩:=Finset.mem_map.mp p.property
    have don:X∈E w:=(Finset.mem_filter.mp hw).2
    rw [←hw'];exact don
  have result:=equal_tag_bound μ E (fun w=>off_meas ..) (populated_meas δ g c k) eq kp cover
  change _≤1/(k:ℝ)+(ensemble δ t g m).real (populated δ g c k) at result
  rwa [ensemble_real δ t g m (populated_meas ..)] at result
theorem tagged_uniform {t:ℝ}(ht:t∈band)(g:ℝ){c:ℝ}(c1:c<1){ε:ℝ}(ep:0<ε):
 ∀ᶠm:ℕ in atTop,∀(V:Type u)[Fintype V][AddCommGroup V](δ:Axis→V)(v:V)(d:Plane),
 absProbability δ t g m (offPeak δ g (v,d) c)<ε:=by
  obtain ⟨k,ki⟩:=exists_nat_one_div_lt (show 0<ε/2 by linarith)
  obtain ⟨ρ,rp,r1,T⟩:=uniform_extensive_defects.{u} ht g c1 (k+1)
  have near:∀ᶠm:ℕ in atTop,ρ^m<ε/2:=(tendsto_pow_atTop_nhds_zero_of_lt_one rp.le r1).eventually_lt_const (by linarith)
  filter_upwards [T,near,eventually_ge_atTop (1:ℕ)] with m b e hm;intro V _ _ δ v d
  have n:Fintype.card V≥1:=Fintype.card_pos
  have w:ρ^(m*Fintype.card V)≤ρ^m:=pow_le_pow_of_le_one rp.le r1.le (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left m n)
  have q:=one_face_count ht δ g c hm v d (Nat.succ_pos k)
  have p:absProbability δ t g m (populated δ g c (k+1))<ε/2:=(b V δ).trans_lt (w.trans_lt e)
  push_cast at q;linarith
#print axioms tagged_uniform
end LQG.Continuum.HanBulk
