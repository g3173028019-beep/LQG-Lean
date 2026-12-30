import LQG.Continuum.HanCasimirShellParity
import LQG.Continuum.HanCapSevenFugacityReflection
/-! The universal shell selection is made on Han's ACTUAL per-site
finite occupation array, not only on a list of abstract spins.
Apply a staggered compact-link change of variables to the original
signed coefficient at any boost configuration. This kills the
wrong-Casimir shell before integrating the seven noncompact frames. -/
noncomputable section
open MeasureTheory Finset
namespace LQG.Continuum.HanCasimirSelection
open CubeStar HanPolar HanFace HanCapSeven
open HanStaggered (par)
private theorem sum_parity {I:Type*}(s:Finset I)(A B:I→ℕ)
 (h:∀i∈s,par (A i)=par (B i)):par (∑i∈s,A i)=par (∑i∈s,B i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>rfl
 | insert x t hx ih=>
  rw [sum_insert hx,sum_insert hx,WilsonSurface.par_add,WilsonSurface.par_add,
   h x (mem_insert_self ..),ih (fun i hi=>h i (mem_insert_of_mem hi))]
variable {V:Type*}[Fintype V][AddCommGroup V]
def shell {A:ℕ}(N:Occupied V A):ℕ:=∑p,HanFace.energy (N p)
theorem physical_flux {A:ℕ}(δ:Axis→V)(q:V×Axis→Bool)(hq:∀v d,Odd (hits δ q v d))(N:Occupied V A):
 par (fullFlow δ q N)=par (shell N):=by
 apply sum_parity;intro p _
 unfold faceFlow HanFace.energy;apply sum_parity;intro i _
 have b:par (hits δ q p.1 p.2)=true:=decide_eq_true (Nat.odd_iff.mp (hq p.1 p.2))
 have C:par (HanFace.cas (i.val+1))=par (i.val+1):=HanCasimirArea.cas_parity i.val
 simp only [HanStaggered.product_parity,b,C,Bool.and_true,Bool.and_comm]
theorem rejected_microscopic_term {A:ℕ}(δ:Axis→V)(q:V×Axis→Bool)
 (hq:∀v d,Odd (hits δ q v d))(N:Occupied V A)(P:List (SourceEdge V))(j:ℕ)(g l:ℝ)(X:Fld V)
 (wrong:par (j*crossings P q)≠par (shell N)):
 (∫U,sourceChar P j U*monoLattice δ g l N X U ∂linkRotations V)=0:=by
 apply source_odd δ g l N X P j q
 apply Nat.odd_iff.mpr;apply of_decide_eq_true
 rw [WilsonSurface.par_add,physical_flux δ q hq]
 generalize pa:par (j*crossings P q)=a at *;generalize pb:par (shell N)=b at *
 cases a <;> cases b <;> simp_all
def sectorSum (δ:Axis→V)(A E:ℕ)(P:List (SourceEdge V))(j:ℕ)(g l:ℝ)(X:Fld V):ℂ:=
 ∑N∈(assignments V A).filter (fun N=>shell N=E),
 ∫U,sourceChar P j U*monoLattice δ g l N X U ∂linkRotations V
theorem rejected_sector (δ:Axis→V)(χ:Fin 3→V→+ZMod 2)(h:Detects δ χ)(A E:ℕ)
 (P:List (SourceEdge V))(j:ℕ)(g l:ℝ)(X:Fld V)
 (wrong:par (j*crossings P (stagger χ))≠par E):
 sectorSum δ A E P j g l X=0:=by
 apply sum_eq_zero;intro N hN
 exact rejected_microscopic_term δ _ (all_negative δ χ h) N P j g l X
   (by simpa [(mem_filter.mp hN).2] using wrong)
theorem vacuum_no_odd_shell {l:ℕ}(he:2∣l+1){T:Type*}[AddCommGroup T][Fintype T](a:T)
 (A E:ℕ)(odd:Odd E)(g w:ℝ)(X:Fld (RectFlux.Space l×T)):
 sectorSum (HanReflect.directions (@RectFlux.spatialGenerator l) a) A E [] 0 g w X=0:=by
 apply rejected_sector _ _ (real_mesh_detects he a)
 have O:par E=true:=decide_eq_true (Nat.odd_iff.mp odd)
 simp [O,HanStaggered.par]
#print axioms physical_flux
#print axioms rejected_sector
#print axioms vacuum_no_odd_shell
end LQG.Continuum.HanCasimirSelection
