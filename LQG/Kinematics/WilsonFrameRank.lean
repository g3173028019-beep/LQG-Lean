import LQG.Kinematics.WilsonFrameAlignment
/-! Coordinate reconstruction without dividing by a vanishing Gram
determinant. Noncollinear anchors determine a vector by two Gram
pairings and one oriented volume. If the bank has rank one, one
pairing suffices once the two self-pairings match. -/
namespace LQG.Kinematics.PetalOrientation.V
universe u
variable {R:Type u} [Lean.Grind.CommRing R] [Euclidean R]
theorem norm_null (p:V R) (h:p.dot p=0):p=zero:=by
  apply Classical.byContradiction
  intro hp;obtain ⟨r,k⟩:=Euclidean.normalize p hp
  rw [h] at k
  have e:(1:R)=0:=by grind
  exact Euclidean.nontrivial e
theorem norm_cancel {p:V R} (hp:p≠zero) {a:R} (h:p.dot p*a=0):a=0:=by
  obtain ⟨r,e⟩:=Euclidean.normalize p hp;grind
theorem cross_equal_norm (p a b:V R) (dotEq:a.dot p=b.dot p) (len:a.dot a=b.dot b):
    (p.cross a).dot (p.cross a)=(p.cross b).dot (p.cross b):=by
  rw [cross_gram,cross_gram,dot_comm p a,dot_comm p b,dotEq,len]
theorem cross_minus (p a b:V R):p.cross (a.minus b)=(p.cross a).minus (p.cross b):=by
  apply ext <;> dsimp [cross,minus] <;> grind
theorem rank_one {p:V R} (np:p≠zero) (a b:V R) (axis:p.cross a=zero)
    (along:a.dot p=b.dot p) (len:a.dot a=b.dot b):a=b := by
  have n:=cross_equal_norm p a b along len
  have second:p.cross b=zero:=by
    apply norm_null;rw [←n,axis,dot_zero]
  let d:=a.minus b
  have c:p.cross d=zero:=by rw [cross_minus,axis,second];exact (minus_zero_iff _ _).2 rfl
  have orth:d.dot p=0:=by rw [dot_minus,along];grind
  have ident:=cross_gram p d p d
  rw [c,dot_zero,dot_comm p d,orth] at ident
  exact (minus_zero_iff a b).mp (norm_null d (norm_cancel np (by grind)))
theorem rank_three {p q:V R} (non:p.cross q≠zero) (a b:V R)
    (h:a.dot p=b.dot p) (j:a.dot q=b.dot q) (k:vol a p q=vol b p q):a=b:=by
  let d:=a.minus b
  have dp:d.dot p=0:=by rw [dot_minus,h];grind
  have dq:d.dot q=0:=by rw [dot_minus,j];grind
  have v:vol d p q=0:=by change (a.minus b).dot (p.cross q)=0;rw [dot_minus];change vol a p q-vol b p q=0;rw [k];grind
  have det:=square_volume d p q
  rw [v,dp,dq] at det
  have c:=cross_gram p q p q
  rw [dot_comm q p] at c
  have h0:(p.cross q).dot (p.cross q)*d.dot d=0 := by dsimp [gramDet] at det;grind
  exact (minus_zero_iff a b).mp (norm_null d (norm_cancel non h0))
#print axioms rank_one
#print axioms rank_three
end LQG.Kinematics.PetalOrientation.V
