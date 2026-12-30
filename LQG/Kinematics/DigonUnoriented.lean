import LQG.Kinematics.DigonOverlapLaw
import LQG.SpinFoam.EdgeCharacterFusion
/-! A nontrivial two-carrier Wilson ket is insensitive to edge order,
base vertex and orientation, with no artificial oriented-label degeneracy.
The proof uses reality and cyclicity of the actual SU(2) character. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Digon
open PL MeasureTheory
open scoped Matrix
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
theorem char_inv (n:ℕ) (g:SU2):Spin.character n g⁻¹=Spin.character n g:=by
  calc Spin.character n g⁻¹=star (Spin.character n g):=by simp only [Spin.character,Spin.Dinv,Matrix.trace_conjTranspose]
       _=_:=LQG.SpinFoam.Edge.real_character n g
theorem cyclic (n:ℕ) (g h:SU2):Spin.character n (g*h)=Spin.character n (h*g):=by
  simp only [Spin.character,Spin.Dmul];exact Matrix.trace_mul_comm _ _
def word (a b c d:SU2):SU2:=(a⁻¹*b)*(c⁻¹*d)
theorem rev (n:ℕ) (a b c d:SU2):Spin.character n (word d c b a)=Spin.character n (word a b c d):=by
  rw [show word d c b a=(word a b c d)⁻¹ from by unfold word;group,char_inv]
theorem rot (n:ℕ) (a b c d:SU2):Spin.character n (word c d a b)=Spin.character n (word a b c d):=cyclic .. 
theorem back (n:ℕ) (a b c d:SU2):Spin.character n (word b a d c)=Spin.character n (word a b c d):=(rev n c d a b).trans (rot ..)
theorem unordered (n:ℕ) {L K:Lens} (e:shape L=shape K) (w:Fresh.Bank):Spin.character n (read L w)=Spin.character n (read K w):=by
  have c:=reordered (a:=⇑L.c) (b:=⇑K.c) (by rw [←track_image L,←track_image K,e])
  have v:=reordered (a:=⇑L.v) (b:=⇑K.v) (by rw [←vertex_image L,←vertex_image K,e])
  rcases c with ⟨c0,c1⟩|⟨c0,c1⟩ <;> rcases v with ⟨v0,v1⟩|⟨v0,v1⟩ <;> simp only [read,mark,c0,c1,v0,v1]
  · exact back ..
  · exact rev ..
  · exact rot ..
def wave (n:ℕ) (L:Lens):Hilbert:=Lp.compMeasurePreserving _ (law L) (groupWave n)
theorem representative (n:ℕ) (L:Lens):⇑(wave n L)=ᵐ[Curved.law] fun a=>Spin.character n (raw L a):=
  (Lp.coeFn_compMeasurePreserving _ (law L)).trans ((law L).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) H (letter n)))
theorem on_frames (n:ℕ) (L:Lens):⇑(test (wave n L))=ᵐ[Fresh.P] fun w=>Spin.character n (read L w):=by
  have a:=Lp.coeFn_compMeasurePreserving (wave n L) observe_law
  have b:=observe_law.quasiMeasurePreserving.ae_eq_comp (representative n L)
  filter_upwards [a,b] with w x y;exact x.trans (y.trans (congrArg (Spin.character n) (raw_observe L w)))
theorem same_wave (n:ℕ) {L K:Lens} (e:shape L=shape K):wave n L=wave n K:=by
  apply test.injective;apply Lp.ext;filter_upwards [on_frames n L,on_frames n K] with w h k;exact h.trans ((unordered n e w).trans k.symm)
#print axioms unordered
#print axioms same_wave
end LQG.Kinematics.Graph.Curved.Atlas.Digon

