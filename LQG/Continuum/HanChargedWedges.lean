import LQG.Continuum.HanOneFormSymmetry
/-! A center insertion on arbitrary *actual links*, which need not form a
flat seam. For each physical Lorentzian spin trace the scalar acquired
counts doubled spin with the plaquette's true oriented-link incidences
(with multiplicities for short periodic lattices). -/
noncomputable section
open Matrix Finset
namespace LQG.Continuum.HanPolar
open CubeStar LQG.Kinematics.Graph
variable {V:Type*}[AddCommGroup V]
def edgeOf (δ:Axis→V)(v:V)(d:Plane):Fin 4→V×Axis:=
 let i:=firstAxis d;let j:=secondAxis d
 ![(v,i),(v+δ i,j),(v+δ j,i),(v,j)]
def tagged (q:V×Axis→Bool)(U:Links V):Links V:=fun e=>centerTag (q e)*U e
def bitN (b:Bool):ℕ:=if b then 1 else 0
def hits (δ:Axis→V)(q:V×Axis→Bool)(v:V)(d:Plane):ℕ:=
 let a:=fun k=>bitN (q (edgeOf δ v d k));a 0+a 1+a 2+a 3
theorem power_parity (n:ℕ)(b:Bool):parity n b=(-1:ℂ)^(n*bitN b):=by cases b <;> simp [parity,bitN]
theorem tagged_brot (δ:Axis→V)(q:V×Axis→Bool)(v:V)(d:Plane)(n:ℕ)(U:Links V)(k:Fin 4):
 Spin.D n (brot δ v d k (tagged q U))=(-1:ℂ)^(n*bitN (q (edgeOf δ v d k))) •Spin.D n (brot δ v d k U):=by
  fin_cases k <;> simp [brot,edgeOf,tagged,center_inv,Spin.Dmul,D_tag,Matrix.smul_mul,Matrix.mul_smul,power_parity]
theorem charged_word (δ:Axis→V)(q:V×Axis→Bool)(v:V)(d:Plane)(n:ℕ)(g:ℝ)(X:Fld V)(U:Links V):
 ringWord (spinFactor δ g n v d X (tagged q U))=(-1:ℂ)^(n*hits δ q v d) •ringWord (spinFactor δ g n v d X U):=by
  let c(k:Fin 4):=n*bitN (q (edgeOf δ v d k))
  have E(k:Fin 4):spinFactor δ g n v d X (tagged q U) k=(-1:ℂ)^c k •spinFactor δ g n v d X U k:=by
    simp only [spinFactor,tagged_brot,Matrix.mul_smul,c]
  simp only [ringWord,E,Matrix.smul_mul,Matrix.mul_smul,smul_smul,←pow_add]
  congr 2;dsimp [c,hits];ring
def readSpin (δ:Axis→V)(v:V)(d:Plane)(n:ℕ)(g:ℝ)(X:Fld V)(U:Links V):ℂ:=
 (ringWord (spinFactor δ g n v d X U)).trace/((n:ℂ)+1)
theorem charged_read (δ:Axis→V)(q:V×Axis→Bool)(v:V)(d:Plane)(n:ℕ)(g:ℝ)(X:Fld V)(U:Links V):
 readSpin δ v d n g X (tagged q U)=(-1:ℂ)^(n*hits δ q v d)*readSpin δ v d n g X U:=by
  unfold readSpin;rw [charged_word,trace_smul,smul_eq_mul,mul_div_assoc]
#print axioms charged_word
#print axioms charged_read
end LQG.Continuum.HanPolar
