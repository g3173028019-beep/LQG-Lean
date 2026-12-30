import LQG.Canonical.ADMShiftGreen
namespace LQG.Canonical.ADMVariation.Shifts
noncomputable section
open Set Filter Topology MeasureTheory Matrix Vendor.Lightlike Finset
set_option backward.isDefEq.respectTransparency false
theorem sym_lie {q:TF}(h:symmetric q)(X:VF):symmetric (lie X q):=by
 intro i j;unfold lie;rw [h i j];congr 1
 apply Finset.sum_congr rfl;intro a _;rw [h a j,h i a];ring
theorem sym_path {q b:TF}(hq:symmetric q)(hb:symmetric b)(s:ℝ):symmetric (path q b s):=by
 intro i j;simp only [path,hq i j,hb i j]
theorem test_bracket {X Y:VF}(hx:test X)(hy:test Y):test (bracket X Y):=by
 intro a;have A:small (adv X (Y a)):=sm_sum (fun i=>sm_mul (hx i))
 have B:small (adv Y (X a)):=sm_sum (fun i=>sm_mul (hy i))
 exact A.sub B
theorem regular_path {X:VF}(hx:test X)(q b:TF)(hn:∀x,(matAt q x).det≠0):
 ∀ᶠ s in 𝓝 (0:ℝ),regularFor X (path q b s):=by
 let S:Set V3:=⋃i:Coord,tsupport (X i).1
 have hc:IsCompact S:=isCompact_iUnion (fun i=>hx i)
 have c (i j:Coord):Continuous (fun z:ℝ×V3=>matAt (path q b z.1) z.2 i j):=
   ((smooth (q i j)).continuous.comp continuous_snd).add
    (continuous_fst.mul ((smooth (b i j)).continuous.comp continuous_snd))
 have d:Continuous (fun z:ℝ×V3=>(matAt (path q b z.1) z.2).det):=by
   simp only [Matrix.det_fin_three];fun_prop
 have m(x:V3):matAt (path q b 0) x=matAt q x:=by ext i j;simp [matAt,path]
 have h:∀ᶠ s in 𝓝 (0:ℝ),∀x∈S,(matAt (path q b s) x).det≠0:=
  hc.eventually_forall_of_forall_eventually (P:=fun s x=>(matAt (path q b s) x).det≠0)
   (fun x _=>d.continuousAt.eventually_ne (by change (matAt (path q b 0) x).det≠0;rw [m];exact hn x))
 filter_upwards [h] with s hs x hxe
 obtain ⟨i,hi⟩:=hxe
 exact hs x (mem_iUnion.mpr ⟨i,subset_tsupport (X i).1 hi⟩)
theorem raw_q_variation (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {X:VF}(hx:test X)
 (q p b:TF)(hq:symmetric q)(hp:symmetric p)(hb:symmetric b)(hn:∀x,(matAt q x).det≠0):
 HasDerivAt (fun s=>rawIntegral μ X (path q b s) p) (momentumMap μ X b p) 0:=by
 apply (q_variation μ hx q p b).congr_of_eventuallyEq
 filter_upwards [regular_path hx q b hn] with s hs
 exact raw_charge μ hx _ p (sym_path hq hb s) hp hs
theorem raw_p_variation (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {X:VF}(hx:test X)
 (q p z:TF)(hq:symmetric q)(hp:symmetric p)(hz:symmetric z)(hn:∀x,(matAt q x).det≠0):
 HasDerivAt (fun s=>rawIntegral μ X q (path p z s)) (momentumMap μ X q z) 0:=by
 apply (p_variation μ hx q p z).congr_of_eventuallyEq
 exact Filter.Eventually.of_forall (fun s=>raw_charge μ hx q _ hq (sym_path hp hz s) (fun x _=>hn x))
theorem ADM_diffeo_bracket (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {X Y:VF}(hx:test X)(hy:test Y)
 (q p:TF)(hq:symmetric q)(hp:symmetric p)(hn:∀x,(matAt q x).det≠0):
 deriv (fun s=>rawIntegral μ X (path q (lie Y q) s) p) 0-
 deriv (fun s=>rawIntegral μ Y (path q (lie X q) s) p) 0=rawIntegral μ (bracket X Y) q p:=by
 rw [(raw_q_variation μ hx q p _ hq hp (sym_lie hq Y) hn).deriv,
     (raw_q_variation μ hy q p _ hq hp (sym_lie hq X) hn).deriv,
     raw_charge μ (test_bracket hx hy) q p hq hp (fun x _=>hn x)]
 have E:=shift_shift μ hx hy q p
 rw [poisson,(q_variation μ hx q p _).deriv,(q_variation μ hy q p _).deriv] at E;exact E
#print axioms raw_p_variation
#print axioms ADM_diffeo_bracket
end
end LQG.Canonical.ADMVariation.Shifts
