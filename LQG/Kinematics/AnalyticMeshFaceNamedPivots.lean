import LQG.Kinematics.AnalyticMeshFaceTreeCoordinates
/-! Inject the actual requested labels into the surviving Haar coordinate
slots. This lets the continuum probability law concern an arbitrary
finite set of named faces, not an unnamed array of transformed links. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.FaceElimination
variable {E F:Type}
theorem ShellOK.unique_pivot {p:List (Cut E F)}(ok:ShellOK p)
 (a b:Cut E F)(ha:a∈p)(hb:b∈p)(eq:a.pivot=b.pivot):a=b:=by
 induction p with
 | nil=>simp at ha
 | cons c cs ih=>
   rcases List.mem_cons.mp ha with pa|ta <;> rcases List.mem_cons.mp hb with pb|tb
   · exact pa.trans pb.symm
   · subst a;exact False.elim (ok.2.1 b tb (eq ▸ b.has_pivot))
   · subst b;exact False.elim (ok.2.1 a ta (eq.symm ▸ a.has_pivot))
   · exact ih ok.2.2 ta tb
theorem Valid.lookup {g:Sheet E F}{xs:List F}{p:List (Cut E F)}(v:Valid g xs p)(f:{f:F//f∈xs}):
 ∃c∈p,c.face=f.val:=List.mem_map.mp (v.perm.mem_iff.mpr f.property)
def Valid.named {g:Sheet E F}{xs:List F}{p:List (Cut E F)}(v:Valid g xs p)(f:{f:F//f∈xs}):Cut E F:=Classical.choose (v.lookup f)
theorem Valid.named_spec {g:Sheet E F}{xs:List F}{p:List (Cut E F)}(v:Valid g xs p)(f:{f:F//f∈xs}):
 v.named f∈p ∧ (v.named f).face=f.val:=Classical.choose_spec (v.lookup f)
theorem Valid.named_slots {g:Sheet E F}{xs:List F}{p:List (Cut E F)}(v:Valid g xs p){f h:{f:F//f∈xs}}
 (eq:(v.named f).pivot=(v.named h).pivot):f=h:=by
 have A:=v.named_spec f;have B:=v.named_spec h
 have e:=v.shell.unique_pivot _ _ A.1 B.1 eq
 exact Subtype.ext (A.2.symm.trans ((congrArg Cut.face e).trans B.2))
#print axioms Valid.named_slots
end LQG.Kinematics.AnalyticMesh.FaceElimination
