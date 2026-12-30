import LQG.Canonical.OppositeHarmonicReader
/-! Actual old/one/two-loop off-diagonal matrix, with the two-loop
space restricted to disjoint old wedges, both loop traces projected
on three traceless fundamental Haar modes. Both birth orders are
summed in the SAME unmarked output coordinate. -/
namespace LQG.Canonical.ChildOpen.TwoLoop
noncomputable section
open Matrix Finset LQG.Canonical.SpecialLoop LQG.Canonical.SpecialLoop.Opposite
open LQG.Geometry.HalfSpinActual (B)
abbrev Duo:=Fin 3×Fin 3×Fin 3×B
def firstW:Fin 3→Fin 6:=![0,1,2]
def secondW:Fin 3→Fin 6:=![5,4,3]
theorem wedges(m:Fin 3):wi (firstW m)=0 ∧ wj (firstW m)=jn m ∧ wi (secondW m)=kn m ∧ wj (secondW m)=ln m:=by
  fin_cases m <;>decide
def readL(d:Fin 6)(q:Fin 3):(Rows→ℂ)→ₗ[ℂ](B→ℂ) where
  toFun:=decode d q
  map_add' x y:=by
    funext z;simp [decode,raw,element,Finset.sum_add_distrib,mul_add,add_div]
  map_smul' c v:=by
    funext z
    change (Real.sqrt 2:ℂ)*raw q (c •(fun k=>v (d,k))) (z∘(route d).symm)=c*decode d q v z
    rw [raw_smul,decode];ring
def secondAction(b:ℝ)(v:Rows→ℂ)(d:Duo):ℂ:=
  let m:=d.1;let i:=d.2.1;let j:=d.2.2.1;let q:=d.2.2.2
  2*(b:ℂ)*((hands (kn m) (ln m) j*ᵥreadL (firstW m) i v) q+
    (hands 0 (jn m) i*ᵥreadL (secondW m) j v) q)
def secondL(b:ℝ):(Rows→ℂ)→ₗ[ℂ](Duo→ℂ) where
  toFun:=secondAction b
  map_add' v w:=by
    funext d;simp only [secondAction,map_add,Matrix.mulVec_add,Pi.add_apply];ring
  map_smul' c v:=by
    funext d;simp only [secondAction,map_smul,mulVec_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring
def J(b:ℝ):Matrix Duo Rows ℂ:=(secondL b).toMatrix'
theorem second_move(b:ℝ)(v:Rows→ℂ):J b*ᵥv=secondAction b v:=LinearMap.toMatrix'_mulVec _ _
def amplitude2(a b:ℝ)(w:B→ℂ)(m i j:Fin 3):B→ℂ:=
  ((8*a*b:ℝ):ℂ) •(hands (kn m) (ln m) j*ᵥ(hands 0 (jn m) i*ᵥw))
theorem second_column(a b:ℝ)(w:B→ℂ)(m i j:Fin 3)(q:B):
    (J b*ᵥbornVec a w) (m,i,j,q)=amplitude2 a b w m i j q:=by
  let A:=hands 0 (jn m) i;let C:=hands (kn m) (ln m) j
  have e1:readL (firstW m) i (bornVec a w)=(2*(a:ℂ)) •(A*ᵥw):=by
    funext z;change decode _ _ _ z=_
    rw [decode_born,(wedges m).1,(wedges m).2.1];rfl
  have e2:readL (secondW m) j (bornVec a w)=(2*(a:ℂ)) •(C*ᵥw):=by
    funext z;change decode _ _ _ z=_
    rw [decode_born,(wedges m).2.2.1,(wedges m).2.2.2];rfl
  have mix:A*ᵥ(C*ᵥw)=C*ᵥ(A*ᵥw):=by
    simp only [mulVec_mulVec];rw [(hands_comm (opposed m) i j).eq]
  rw [second_move]
  change 2*(b:ℂ)*((C*ᵥreadL (firstW m) i (bornVec a w)) q+(A*ᵥreadL (secondW m) j (bornVec a w)) q)=_
  rw [e1,e2,mulVec_smul,mulVec_smul,mix];change _=((8*a*b:ℝ):ℂ)*(C*ᵥ(A*ᵥw)) q
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_ofNat];ring
#print axioms second_column
end
end LQG.Canonical.ChildOpen.TwoLoop
