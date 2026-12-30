import LQG.Geometry.UnequalMagneticVolumeGap
/-! All two arbitrary spins plus a half, in any resulting total-spin
sector: the true independently measured quartet link collapses to a
single triangle factor. All single-channel endpoints are included. -/
namespace LQG.Geometry.OneHalfHeronReadout
open Lean.Grind Std
open LQG.Geometry.FourSpinLabelGap LQG.Geometry.UnequalShapeEnvelope LQG.Geometry.UnequalCutIdentification
open LQG.Geometry.HeronReducedFlux (triangle)
open LQG.Geometry.UnequalMagneticVolumeGap (upv dnv)
open LQG.Geometry.SchwingerShapeReduction LQG.Geometry.UnequalShapeWitness
open LQG.Geometry.FourFaceVolumeTrace (divide)
def labels (a b t:Nat):Spins| .a=>a | .b=>b | .c=>1 | .d=>t
theorem cases_of_half (a b t:Nat) (h:Admissible a b 1 t):
 (width a b 1 t=0 ∧ (a+b+1=t ∨ dif a b=t+1)) ∨
 (width a b 1 t=1 ∧ 1≤t ∧ lo a b 1 t+1=t):=by
 have E:=exact_width a b 1 t h
 have P:=h.1
 have PD:=parity a b
 cases t with
 | zero=>
   have difone:dif 1 0=1:=by decide
   have top:hi a b 1 0≤1:=by unfold hi;omega
   have l1:1≤lo a b 1 0 ∧ dif a b≤lo a b 1 0:=by rw [lo,difone];omega
   left;omega
 | succ t=>
   have ds:dif 1 (t+1)=t:=by unfold dif;split <;> omega
   have R:lo a b 1 (t+1)=max (dif a b) t:=by rw [lo,ds]
   have T:hi a b 1 (t+1)=min (a+b) (t+2):=by unfold hi;omega
   have a0:(a+b)%2=t%2:=by omega
   have a1:(dif a b)%2=t%2:=by omega
   have Cx:(lo a b 1 (t+1)=t ∧ dif a b≤t) ∨ (lo a b 1 (t+1)=dif a b ∧ t<dif a b):=by
     rw [R];omega
   have Cy:(hi a b 1 (t+1)=t+2 ∧ t+2≤a+b) ∨ (hi a b 1 (t+1)=a+b ∧ a+b<t+2):=by
     rw [T];omega
   rcases Cx with ⟨x,hx⟩|⟨x,hx⟩ <;> rcases Cy with ⟨y,hy⟩|⟨y,hy⟩ <;> rw [x,y] at E <;> rw [x] <;> omega
theorem cast_add (a b:Nat):half (a+b)=half a+half b:=by
 have e:=half_id (a+b);rw [Semiring.natCast_add] at e;have g:=half_id a;have k:=half_id b;grind
theorem one:half 1=1/2:=by have e:=half_id 1;simp only [Semiring.natCast_one] at e;grind
theorem tri_half (t k:Rat) (h:2*k=2*t+1):triangle (1/2) t k=4*k^2-1:=by unfold triangle;grind
def T (a b t:Nat):Rat:=triangle (half a) (half b) (half t+1/2)
theorem vanishing (a b t:Nat) (h:a+b+1=t ∨ dif a b=t+1):T a b t=0:=by
 have u:=half_id a;have v:=half_id b;have w:=half_id t
 rcases h with e|e
 · have q:=congrArg (fun k:Nat=>(k:Rat)) e
   simp only [Semiring.natCast_add,Semiring.natCast_one] at q;unfold T triangle;grind
 · unfold dif at e;split at e
   · rename_i hab
     have n:b=a+(t+1):=by omega
     have z:=congrArg (fun k:Nat=>(k:Rat)) n;simp only [Semiring.natCast_add,Semiring.natCast_one] at z
     unfold T triangle;grind
   · have n:a=b+(t+1):=by omega
     have z:=congrArg (fun k:Nat=>(k:Rat)) n;simp only [Semiring.natCast_add,Semiring.natCast_one] at z
     unfold T triangle;grind
theorem actual_link (a b t n:Nat) (adm:admissible (labels a b t) n):
 (rankDegree (labels a b t)=0 ∧ T a b t=0) ∨
 (rankDegree (labels a b t)=1 ∧ upv (labels a b t) 0*dnv (labels a b t) 0=T a b t):=by
 let m:=labels a b t
 have cut:=physical_cut m n adm
 change Admissible a b 1 t ∧ width a b 1 t=rankDegree m at cut
 rcases cases_of_half a b t cut.1 with ⟨zero,z⟩|⟨width1,tpos,kpos⟩
 · left;exact ⟨cut.2.symm.trans zero,vanishing a b t z⟩
 · right;refine ⟨cut.2.symm.trans width1,?_⟩
   have h:=LQG.Geometry.UnequalMagneticVolumeGap.link m n adm 0
   let k:=half t+1/2;have ec:=half_id (lo a b 1 t);have et:=half_id t
   have en:=congrArg (fun x:Nat=>(x:Rat)) kpos;simp only [Semiring.natCast_add,Semiring.natCast_one] at en
   have K:half (lo a b 1 t)+1=k:=by dsimp [k];grind
   have pos:1≤k:=by have z:=Rat.natCast_le_natCast.mpr tpos;dsimp [k];grind
   have nz:=LQG.Geometry.PairedGapFactors.phi_denom k pos
   change upv m 0*dnv m 0=(triangle (half a) (half b) (half (lo a b 1 t)+1)*triangle (half 1) (half t) (half (lo a b 1 t)+1))/(4*(half (lo a b 1 t)+1)^2-1) at h
   rw [K,one,tri_half (half t) k (by dsimp [k];grind)] at h
   have E:=divide (triangle (half a) (half b) k*(4*k^2-1)) (4*k^2-1) (by grind)
   change upv m 0*dnv m 0=triangle (half a) (half b) k
   apply LQG.Geometry.LegendreSchwingerChart.cancel _ _ (4*k^2-1) (by grind);rw [h,E];grind
#print axioms actual_link
end LQG.Geometry.OneHalfHeronReadout
