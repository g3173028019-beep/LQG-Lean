import LQG.Continuum.EPRLNativeGroupRetraction
import LQG.Continuum.EPRLNativeRelativeGramSmooth

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open Complex Matrix Filter
open scoped Matrix Topology
set_option maxHeartbeats 450000

theorem raw_curve_entries {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {x:E} {q:E→Triple} (hq:ContDiffAt ℝ 2 q x):
    ∀ i j,ContDiffAt ℝ 2 (fun t=>coordinateRaw (q t) i j) x:=by
  have z:=hq.fst
  have b:=hq.snd.fst
  have c:=hq.snd.snd
  have hp:=z.cexp
  have hn:=z.neg.cexp
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [coordinateRaw,raw,readTriple,h,hi] using hp.add ((b.mul hn).mul c)
  · simpa [coordinateRaw,raw,readTriple,h,hi] using b.mul hn
  · simpa [coordinateRaw,raw,readTriple,h,hi] using hn.mul c
  · simpa [coordinateRaw,raw,readTriple,h,hi] using hn

def probeRaw (V:Mat2) (s:ℝ):Triple:=(s • V 0 0,s • V 0 1,s • V 1 0)
theorem probeRaw_eq (V:Mat2) (s:ℝ):coordinateRaw (probeRaw V s)=raw 1 (readJet V) s:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [coordinateRaw,probeRaw,raw,readTriple,readJet,h,hi,Complex.real_smul]

theorem native_recenter_smooth {x:ℝ→Triple} {G:ℝ→Mat2}
    (hx:ContDiffAt ℝ 2 x 0) (hG:∀ i j,ContDiffAt ℝ 2 (fun t=>G t i j) 0) (hx0:x 0=0):
    ContDiffAt ℝ 2 (fun p:ℝ×ℝ=>nativeRecenter (x p.1) (G p.1) p.2) 0 ∧
    ∀ᶠ p:ℝ×ℝ in 𝓝 0,(coordinateRaw (x p.1)*raw 1 (readJet (G p.1)) p.2) 1 1≠0 := by
  let q:=fun p:ℝ×ℝ=>x p.1
  let z:=fun p:ℝ×ℝ=>probeRaw (G p.1) p.2
  let K:=fun p:ℝ×ℝ=>coordinateRaw (q p)*coordinateRaw (z p)
  have hf:ContDiffAt ℝ 2 (Prod.fst : ℝ×ℝ→ℝ) 0:=contDiffAt_fst
  have hx':ContDiffAt ℝ 2 x ((Prod.fst : ℝ×ℝ→ℝ) 0):=hx
  have hq:ContDiffAt ℝ 2 q 0:=hx'.comp 0 hf
  have hgi (a b:Fin 2):ContDiffAt ℝ 2 (fun p:ℝ×ℝ=>G p.1 a b) 0:=by
    have hh:ContDiffAt ℝ 2 (fun t:ℝ=>G t a b) ((Prod.fst : ℝ×ℝ→ℝ) 0):=hG a b
    exact hh.comp 0 hf
  have hz:ContDiffAt ℝ 2 z 0:=(contDiffAt_snd.smul (hgi 0 0)).prodMk
    ((contDiffAt_snd.smul (hgi 0 1)).prodMk (contDiffAt_snd.smul (hgi 1 0)))
  have hA:=raw_curve_entries hq
  have hZ:=raw_curve_entries hz
  have hK:∀ i j,ContDiffAt ℝ 2 (fun p=>K p i j) 0:=by
    intro i j;unfold K
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    exact ((hA i 0).mul (hZ 0 j)).add ((hA i 1).mul (hZ 1 j))
  have hq0:q 0=0:=hx0
  have hz0:z 0=0:=by simp [z,probeRaw]
  have hraw:coordinateRaw 0=1:=by ext i j;fin_cases i <;>fin_cases j <;>simp [coordinateRaw,raw,readTriple,h,hi,Matrix.one_apply]
  have hK0:K 0=1:=by rw [show K 0=coordinateRaw (q 0)*coordinateRaw (z 0) from rfl,hq0,hz0,hraw,mul_one]
  have hn:K 0 1 1≠0:=by rw [hK0];simp
  have hD:(coordinateRaw (q 0)) 1 1≠0:=coordinateRaw_bottom_ne _
  have hQ0:K 0 1 1/(coordinateRaw (q 0)) 1 1∈slitPlane:=by
    rw [hK0,hq0,hraw];simp [one_mem_slitPlane]
  have hD2:ContDiffAt ℝ 2 (fun p:ℝ×ℝ=>K p 1 1/(coordinateRaw (q p)) 1 1) 0:=by
    simp only [div_eq_mul_inv]
    exact (hK 1 1).mul ((hA 1 1).inv hD)
  have hlog:ContDiffAt ℝ 2 Complex.log (K 0 1 1/(coordinateRaw (q 0)) 1 1):=(Complex.contDiffAt_log (n:=2) hQ0).restrict_scalars ℝ
  have hL:ContDiffAt ℝ 2 (fun p:ℝ×ℝ=>Complex.log (K p 1 1/(coordinateRaw (q p)) 1 1)) 0:=by
    change ContDiffAt ℝ 2 (Complex.log ∘ (fun p:ℝ×ℝ=>K p 1 1/(coordinateRaw (q p)) 1 1)) 0
    exact hlog.comp 0 hD2
  have hRes:ContDiffAt ℝ 2 (fun p=>retractRaw (q p) (K p)) 0:=by
    unfold retractRaw
    simp only [div_eq_mul_inv]
    exact (hq.fst.sub (by simpa only [div_eq_mul_inv] using hL)).prodMk (((hK 0 1).mul ((hK 1 1).inv hn)).prodMk ((hK 1 0).mul ((hK 1 1).inv hn)))
  have he:(fun p:ℝ×ℝ=>nativeRecenter (x p.1) (G p.1) p.2)=(fun p=>retractRaw (q p) (K p)):=by
    funext p
    simp [nativeRecenter,K,q,z,probeRaw_eq]
  constructor
  · rw [he];exact hRes
  · simpa only [K,q,z,probeRaw_eq] using (hK 1 1).continuousAt.eventually_ne hn

#print axioms native_recenter_smooth
end
end LQG.Continuum.EPRLNativeFullChart
