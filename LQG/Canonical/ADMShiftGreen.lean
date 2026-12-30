import LQG.Canonical.ADMShiftDivergence
namespace LQG.Canonical.ADMVariation.Shifts
noncomputable section
open MeasureTheory Finset Vendor.Lightlike
set_option backward.isDefEq.respectTransparency false
def symmetric (q:TF):Prop:=∀i j,q i j=q j i
def flux (X:VF)(q p:TF)(k:Coord):R:=∑a,∑i,X a*q a i*p i k
theorem total_derivative (X:VF)(q p:TF)(hq:symmetric q)(hp:symmetric p):
 pair p (lie X q)=reduced X q p+2*∑k,D k (flux X q p k):=by
 simp only [pair,lie,adv,reduced,firstKind,flux,Fin.sum_univ_three,D_add,D_mul,
   hq 1 0,hq 2 0,hq 2 1,hp 1 0,hp 2 0,hp 2 1]
 ring
theorem sm_flux {X:VF}(hx:test X)(q p:TF)(k:Coord): small (flux X q p k):=
 sm_sum (fun a=>sm_sum (fun i=>sm_mul (sm_mul (hx a))))
theorem sm_reduced {X:VF}(hx:test X)(q p:TF):small (reduced X q p):=sm_sum (fun a=>sm_mul (hx a))
theorem integral_derivative (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {f:R}(hf:small f)(i:Coord):
 integr μ (D i f)=0:=by
 have h:=one_parts μ i (f:=f.1) (g:=fun _:V3=>(1:ℝ)) ((smooth f).of_le (by simp)) contDiff_const hf
 simpa [integr,ev,D,pd_const] using h.symm
theorem integrated_green (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {X:VF}(hx:test X)(q p:TF)
 (hq:symmetric q)(hp:symmetric p):momentumMap μ X q p=integr μ (reduced X q p):=by
 let F:=fun k=>D k (flux X q p k)
 have fc(k):small (F k):=sm_D (sm_flux hx q p k) k
 have di(k):integr μ (F k)=0:=integral_derivative μ (sm_flux hx q p k) k
 have ci:integr μ (∑k,F k)=0:=by
   unfold integr;simp only [ev_sum];rw [integral_finsetSum _ (fun i _=>ok μ (fc i))]
   change (∑i,integr μ (F i))=0;simp only [di,Finset.sum_const_zero]
 have c2:K 2=(2:R):=rfl
 rw [momentumMap,total_derivative X q p hq hp,←c2,int_path μ (sm_reduced hx q p) (sm_sum fc),ci];ring
def regularFor (X:VF)(q:TF):Prop:=∀x,(∃a,ev (X a) x≠0)→(matAt q x).det≠0
def rawIntegral (μ:Measure V3)(X:VF)(q p:TF):ℝ:=∫x,rawD X q p x ∂μ
theorem raw_charge (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {X:VF}(hx:test X)(q p:TF)
 (hq:symmetric q)(hp:symmetric p)(hn:regularFor X q):rawIntegral μ X q p=momentumMap μ X q p:=by
 rw [integrated_green μ hx q p hq hp];unfold rawIntegral integr
 apply integral_congr_ae;filter_upwards with x
 by_cases h:∃a,ev (X a) x≠0
 · exact source_reduced X q p x (hn x h)
 · have z(a):ev (X a) x=0:=by by_contra nz;exact h ⟨a,nz⟩
   simp only [rawD,reduced,ev_sum,ev_mul,z,zero_mul,Finset.sum_const_zero,mul_zero]
#print axioms total_derivative
#print axioms raw_charge
end
end LQG.Canonical.ADMVariation.Shifts
