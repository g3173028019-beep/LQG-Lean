import LQG.Canonical.HolstKinetic
import LQG.Canonical.SpatialSlice

/-! Actual spacetime variation of the connection's six time components.
The curvature variation is linear, with no quadratic contact term: a
one-form supported only in dt wedges with itself to zero. -/
namespace LQG.Canonical.Cartan4
open Matrix
noncomputable section

def timeW (W : Conn) (Z : V→End) (s : ℝ) : Conn := fun a=>
   if a=0 then (fun y=>W a y+s • Z y) else W a

def timeRate (W : Conn) (Z : V→End) (x : V) (a : Idx) : End :=
  -pD a Z x+((Z x).comp (W a x)-(W a x).comp (Z x))

theorem pd_scale (Z : V→End) (x : V) (hZ : DifferentiableAt ℝ Z x) (s : ℝ) (a : Idx) :
    pD a (fun y=>s • Z y) x=s • pD a Z x := by
  unfold pD; rw [fderiv_fun_const_smul hZ s]; rfl

theorem timeW_spatial (W : Conn) (Z : V→End) (s : ℝ) (x : V) (a b : Idx) (ha : a≠0) (hb : b≠0) :
    curv (timeW W Z s) a b x=curv W a b x := by simp [curv,timeW,ha,hb]

theorem timeW_temporal (W : Conn) (Z : V→End) (s : ℝ) (x : V) (a : Idx) (ha : a≠0)
    (hw : DifferentiableAt ℝ (W 0) x) (hZ : DifferentiableAt ℝ Z x) :
    curv (timeW W Z s) 0 a x=curv W 0 a x+s • timeRate W Z x a := by
  have hpd : pD a (fun y=>W 0 y+s • Z y) x=pD a (W 0) x+s • pD a Z x := by
    exact (pd_add hw (hZ.const_smul s) a).trans (congrArg (fun Q : End=>pD a (W 0) x+Q) (pd_scale Z x hZ s a))
  simp only [curv,timeW,if_neg ha,ite_true,hpd]
  apply ContinuousLinearMap.ext
  intro v
  change pD 0 (W a) x v-(pD a (W 0) x v+s • pD a Z x v)+
    (W 0 x (W a x v)+s • Z x (W a x v))-W a x (W 0 x v+s • Z x v) =
    pD 0 (W a) x v-pD a (W 0) x v+W 0 x (W a x v)-W a x (W 0 x v)+
      s • (-(pD a Z x v)+(Z x (W a x v)-W a x (Z x v)))
  rw [map_add,map_smul,smul_add,smul_sub,smul_neg]
  abel

def testB (Z : V→End) (t : ℝ) := fieldSlice boostCLM (fun _=>Z) t (0:Coord)
def testR (Z : V→End) (t : ℝ) := fieldSlice spinCLM (fun _=>Z) t (0:Coord)

theorem projected_rate (W : Conn) (Z : V→End) (t : ℝ) (x : V3) (a : Coord)
    (hs : MetricConnectionAt W (slice t x)) (hz : isLorentz (Z (slice t x)))
    (hZ : DifferentiableAt ℝ Z (slice t x)) :
    let K:=extrinsicSlice W t
    let Γ:=intrinsicSlice W t
    let ξ:=testB Z t
    let θ:=testR Z t
    pack (timeRate W Z (slice t x) a.succ) =
      (-covDerivative Γ ξ x a - K a x ⨯₃ θ x,
       -covDerivative Γ θ x a + K a x ⨯₃ ξ x) := by
  let y:=slice t x
  have c:=pack_comm (pack (Z y)) (pack (W a.succ y))
  rw [pack_faithful_lorentz _ hz,pack_faithful_lorentz _ (hs a.succ)] at c
  have db:=slice_partial boostCLM (fun _=>Z) t x a 0 (fun _=>hZ)
  have dr:=slice_partial spinCLM (fun _=>Z) t x a 0 (fun _=>hZ)
  dsimp only
  rw [timeRate,pack_add,show pack (-pD a.succ Z y)= -pack (pD a.succ Z y) from packCLM.map_neg _,c]
  apply Prod.ext
  · change -(boostCLM (pD a.succ Z y))+(spinCLM (Z y) ⨯₃ boostCLM (W a.succ y)+boostCLM (Z y) ⨯₃ spinCLM (W a.succ y))=_
    simp only [covDerivative,testB,db,extrinsicSlice,intrinsicSlice,testR,fieldSlice]
    change _= -(boostCLM (pD a.succ Z y)+spinCLM (W a.succ y) ⨯₃ boostCLM (Z y))-boostCLM (W a.succ y) ⨯₃ spinCLM (Z y)
    rw [show spinCLM (Z y) ⨯₃ boostCLM (W a.succ y)= -(boostCLM (W a.succ y) ⨯₃ spinCLM (Z y)) from (cross_anticomm _ _).symm,
        show boostCLM (Z y) ⨯₃ spinCLM (W a.succ y)= -(spinCLM (W a.succ y) ⨯₃ boostCLM (Z y)) from (cross_anticomm _ _).symm]; abel
  · change -(spinCLM (pD a.succ Z y))+(spinCLM (Z y) ⨯₃ spinCLM (W a.succ y)-boostCLM (Z y) ⨯₃ boostCLM (W a.succ y))=_
    simp only [covDerivative,testR,dr,extrinsicSlice,intrinsicSlice,testB,fieldSlice]
    change _= -(spinCLM (pD a.succ Z y)+spinCLM (W a.succ y) ⨯₃ spinCLM (Z y))+boostCLM (W a.succ y) ⨯₃ boostCLM (Z y)
    rw [show spinCLM (Z y) ⨯₃ spinCLM (W a.succ y)= -(spinCLM (W a.succ y) ⨯₃ spinCLM (Z y)) from (cross_anticomm _ _).symm,
        show boostCLM (Z y) ⨯₃ boostCLM (W a.succ y)= -(boostCLM (W a.succ y) ⨯₃ boostCLM (Z y)) from (cross_anticomm _ _).symm]; abel

#print axioms projected_rate
end
end LQG.Canonical.Cartan4
