import LQG.SpinFoam.AnchoredAngularSolutions

/-! Resolve the two possible roots of the anchored triangle quartics and
rule out independently changing the orientation at neighbouring nodes.
The face comparison uses true two-component spinor entries and the
diagonal stabilizer, never a numerical eigenvalue comparison. -/
namespace LQG.SpinFoam.AngularTriangle
open Matrix
noncomputable section
def Signed(X Y:Frame):Prop:=X=Y ∨ X= -Y
def RayCoset(X Y:Frame):Prop:=∃s:ℂˣ,Y=X*diag s
theorem coset_refl(X:Frame):RayCoset X X:=⟨1,by simp [diag_one]⟩
theorem coset_symm{X Y:Frame}(h:RayCoset X Y):RayCoset Y X:=by
  obtain ⟨s,rfl⟩:=h;exact ⟨s⁻¹,by rw [←diag_inv];group⟩
theorem coset_trans{X Y Z:Frame}(h:RayCoset X Y)(k:RayCoset Y Z):RayCoset X Z:=by
  obtain ⟨s,rfl⟩:=h;obtain ⟨t,rfl⟩:=k;exact ⟨s*t,by rw [←diag_mul,mul_assoc]⟩
theorem diag_neg(s:ℂˣ):diag (-s)= -diag s:=by
  apply Subtype.ext;ext i j;fin_cases i <;>fin_cases j <;>simp [diag,Laplace.diagonal]
theorem coset_of_signed{X Y:Frame}(h:Signed X Y)(B:Frame):RayCoset (X*B) (Y*B):=by
  rcases h with rfl|rfl
  · exact coset_refl _
  · exact ⟨-1,by rw [diag_neg,diag_one];simp⟩
theorem signed_star{A B X Y:Frame}{s t:ℂˣ}(x:X*B=A*diag s)(y:Y*B=A*diag t)
    (r:(s:ℂ)^2=(t:ℂ)^2):Signed X Y:=by
  have su:s=t ∨ s= -t:=by rcases sq_eq_sq_iff_eq_or_eq_neg.mp r with p|p;exact Or.inl (Units.ext p);exact Or.inr (Units.ext p)
  rcases su with rfl|rfl
  · exact Or.inl (mul_right_cancel (x.trans y.symm))
  · right;apply mul_right_cancel (b:=B);rw [x,diag_neg,mul_neg,neg_mul,y]
theorem two_squares{a b c x r t:ℂ}(an:a≠0)(dt:r^2≠t^2)
    (H:∀s∈({x,r,t}:Set ℂ),a*s^4+b*s^2+c=0):x^2=r^2 ∨ x^2=t^2:=by
  have hx:=H x (by simp);have hr:=H r (by simp);have ht:=H t (by simp)
  have G:(r^2-t^2)*(a*(r^2+t^2)+b)=0:=by linear_combination hr-ht
  have B: a*(r^2+t^2)+b=0:=(mul_eq_zero.mp G).resolve_left (sub_ne_zero.mpr dt)
  have L:a*((x^2-r^2)*(x^2-t^2))=0:=by linear_combination hx-hr-(x^2-r^2)*B
  simpa only [mul_eq_zero,sub_eq_zero] using (mul_eq_zero.mp L).resolve_left an
theorem star_orientation{R:Corners}(i j:Fin 4)(ne:i≠j)(hp:plus (ca R i j) (cb R i j)≠0)
    {X Y Z:Tet→Frame}(hx:X∈realization R)(hy:Y∈realization R)(hz:Z∈realization R){s t v:ℂˣ}
    (x:X i.succ*R i.succ 0=R 0 i.succ*diag s)(y:Y i.succ*R i.succ 0=R 0 i.succ*diag t)
    (z:Z i.succ*R i.succ 0=R 0 i.succ*diag v)(ne':(t:ℂ)^2≠(v:ℂ)^2):
    Signed (X i.succ) (Y i.succ) ∨ Signed (X i.succ) (Z i.succ):=by
  have H(r:ℂ)(hr:r∈({(s:ℂ),(t:ℂ),(v:ℂ)}:Set ℂ)):eqn (ca R i j) (cb R i j) (cj R i j) r=0:=by
    rcases hr with rfl|rfl|hv
    · exact anchored_triangle hx.1 hx.2 ne x
    · exact anchored_triangle hy.1 hy.2 ne y
    · rcases Set.mem_singleton_iff.mp hv with rfl;exact anchored_triangle hz.1 hz.2 ne z
  exact (two_squares hp ne' H).imp (signed_star x y) (signed_star x z)
theorem distinct_directions{A B U V W:Frame}{s t:ℂˣ}(u:U*B=A*diag s)(v:V*B=A*diag t)
    (h0:(B⁻¹*W).val 0 0≠0)(h1:(B⁻¹*W).val 0 1≠0)(st:(s:ℂ)^2≠(t:ℂ)^2):
    ¬RayCoset (U*W) (V*W):=by
  rintro ⟨k,eq⟩
  let L:=B⁻¹*W
  have u':U=A*diag s*B⁻¹:=by rw [←u];group
  have v':V=A*diag t*B⁻¹:=by rw [←v];group
  have e:diag t*L=diag s*L*diag k:=by
    calc _=A⁻¹*(V*W):=by dsimp [L];rw [v'];group
         _= _:=by dsimp [L];rw [eq,u'];group
  have el(i j:Fin 2):((diag t).val*L.val) i j=(((diag s).val*L.val)*(diag k).val) i j:=congrArg (fun G:Frame=>G.val i j) e
  have p:=el 0 0;have q:=el 0 1
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at p q
  simp [diag,Laplace.diagonal] at p q
  have pk:(t:ℂ)=(s:ℂ)*(k:ℂ):=mul_right_cancel₀ h0 (by simpa only [L,mul_assoc,mul_left_comm,mul_comm] using p)
  have qk:(t:ℂ)=(s:ℂ)*(k:ℂ)⁻¹:=mul_right_cancel₀ h1 (by simpa only [L,mul_assoc,mul_left_comm,mul_comm] using q)
  apply st;calc (s:ℂ)^2=((s:ℂ)*k)*((s:ℂ)*(k:ℂ)⁻¹):=by field_simp <;>ring
                _=(t:ℂ)^2:=by rw [←pk,←qk,pow_two]
#print axioms star_orientation
#print axioms distinct_directions
end
end LQG.SpinFoam.AngularTriangle
