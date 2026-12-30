import LQG.Kinematics.WilsonPetalWordReduction
/-! On an arbitrary bank of SU(2) loop holonomies, the positive ordered
Wilson measurements of lengths one, two and three give all signed words.
The third level is necessary: a pair of actual three-petal configurations
with identical first and second levels differs by a factor -1 at the
level of the ordered triple trace. This is not an assumption of the
central character identity or an averaged equality. -/
namespace LQG.Kinematics.PetalOrientation
universe u v
variable {R:Type u} [Lean.Grind.CommRing R] {E:Type v}
structure Small (A B:E→Q R):Prop where
  one : ∀i,(A i).tr=(B i).tr
  two : ∀i j,((A i).prod (A j)).tr=((B i).prod (B j)).tr
  three : ∀i j k,(((A i).prod (A j)).prod (A k)).tr=(((B i).prod (B j)).prod (B k)).tr

theorem recover_frame (double_inj:∀a b:R,2*a=2*b→a=b) (A B:E→Q R) (h:Small A B):
    dataOf A=dataOf B := by
  have s (i:E):(A i).s=(B i).s := double_inj _ _ (h.one i)
  have g (i j:E):(A i).v.dot (A j).v=(B i).v.dot (B j).v := by
    have e:=h.two i j
    rw [Q.pair,Q.pair,s i,s j] at e
    have k:=double_inj _ _ e
    grind
  have t (i j k:E):V.vol (A i).v (A j).v (A k).v=V.vol (B i).v (B j).v (B k).v := by
    have e:=h.three i j k
    rw [Q.three,Q.three,s i,s j,s k,g i j,g j k,g i k] at e
    have l:=double_inj _ _ e
    grind
  unfold dataOf
  rw [funext s,funext (fun i=>funext (g i)),funext (fun i=>funext (fun j=>funext (t i j)))]
theorem all_signed_iff (double_inj:∀a b:R,2*a=2*b→a=b) (A B:E→Q R):
    (∀w:List (E×Bool),(hol A w).tr=(hol B w).tr) ↔ Small A B := by
  constructor
  · intro h
    constructor
    · intro i;simpa only [hol,List.foldl_cons,List.foldl_nil,post,positive,Q.eyeL] using h [(i,true)]
    · intro i j;simpa only [hol,List.foldl_cons,List.foldl_nil,post,positive,Q.eyeL] using h [(i,true),(j,true)]
    · intro i j k;simpa only [hol,List.foldl_cons,List.foldl_nil,post,positive,Q.eyeL] using h [(i,true),(j,true),(k,true)]
  · intro h w;rw [reconstruction,reconstruction,recover_frame double_inj _ _ h]

/-- Two pairs of left-handed/right-handed frames in the unit quaternions.
The scalar counterexample is defined over integers and has unit norm,
so also evaluates as ordinary SU(2) matrices over the complex numbers. -/
inductive Petal where | i | j | k deriving DecidableEq
def tripod (side:Bool):Petal→Q R
  | .i=>⟨0,⟨1,0,0⟩⟩
  | .j=>⟨0,⟨0,1,0⟩⟩
  | .k=>⟨0,⟨0,0,if side then 1 else -1⟩⟩
theorem all_unit (side:Bool) (i:Petal):(tripod (R:=R) side i).norm=1:=by
  cases side <;> cases i <;> dsimp [tripod,Q.norm,V.dot] <;> grind
theorem one_blind (i:Petal):(tripod (R:=R) true i).tr=(tripod false i).tr:=by cases i <;> rfl
theorem two_blind (i j:Petal): ((tripod (R:=R) true i).prod (tripod true j)).tr=((tripod false i).prod (tripod false j)).tr:=by
  cases i <;> cases j <;> dsimp [tripod,Q.prod,Q.tr,V.dot] <;> grind
theorem three_right: (hol (tripod (R:=R) true) [(.i,true),(.j,true),(.k,true)]).tr= -2 := by
  simp only [hol,List.foldl_cons,List.foldl_nil,post,positive,Q.eyeL]
  dsimp [tripod,Q.tr,Q.prod,V.dot,V.cross,V.plus,V.scale];grind
theorem three_left: (hol (tripod (R:=R) false) [(.i,true),(.j,true),(.k,true)]).tr=2 := by
  simp only [hol,List.foldl_cons,List.foldl_nil,post,positive,Q.eyeL]
  dsimp [tripod,Q.tr,Q.prod,V.dot,V.cross,V.plus,V.scale];grind
#print axioms all_signed_iff
#print axioms two_blind
#print axioms three_right
#print axioms three_left
end LQG.Kinematics.PetalOrientation
