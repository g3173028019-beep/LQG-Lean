import LQG.Continuum.ThinVortex
import Mathlib.Data.ZMod.Basic
/-! The Z₂ center projection of an actual SU(2) link field on the
four-dimensional hypercubic lattice, Han 2612.40411v1 §IV. The six face
observables are restrictions of *one* field; local gauge transformations
and reversal of orientation do not change the center flux. -/
noncomputable section
namespace LQG.Continuum.Cube
open LQG.Kinematics.Graph MatrixClass
abbrev Dir := Fin 4
abbrev Site := Dir → ℤ
def axis (i:Dir) : Site := Pi.single i 1
abbrev GaugeField := Site → Dir → SU2

def squareAt (U:GaugeField) (x:Site) (i j:Dir):SU2 :=
  square (U x i) (U (x+axis i) j) (U x j) (U (x+axis j) i)
def transform (h:Site→SU2) (U:GaugeField) : GaugeField :=
  fun x i=>h x * U x i * (h (x+axis i))⁻¹

theorem square_flip (U:GaugeField) (x:Site) (i j:Dir) :
    squareAt U x j i=(squareAt U x i j)⁻¹ := by simp [squareAt,square]

theorem square_gauge (h:Site→SU2) (U:GaugeField) (x:Site) (i j:Dir) :
    squareAt (transform h U) x i j=h x*squareAt U x i j*(h x)⁻¹ := by
  simp [squareAt,square,transform,add_right_comm,mul_assoc]

def negative (a:SU2) : Bool := decide (su2HalfTr a<0)
theorem negative_inv (a:SU2) : negative a⁻¹=negative a := by
  have he:su2HalfTr a⁻¹=su2HalfTr a:=rfl
  simp [negative,he]
theorem negative_conj (g a:SU2) : negative (g*a*g⁻¹)=negative a := by
  simp [negative,su2HalfTr_conj]

def flux (U:GaugeField) (x:Site) (i j:Dir): ZMod 2 := bitCount (negative (squareAt U x i j))
theorem flux_flip (U:GaugeField) (x:Site) (i j:Dir) : flux U x j i=flux U x i j := by
  simp only [flux,square_flip U x i j,negative_inv]
theorem flux_gauge (h:Site→SU2) (U:GaugeField) : flux (transform h U)=flux U := by
  funext x i j;simp [flux,square_gauge,negative_conj]

def restriction (U:GaugeField) (x:Site) (i j k:Dir) : Links SU2 where
  x00:=U x i
  x01:=U (x+axis k) i
  x10:=U (x+axis j) i
  x11:=U (x+axis j+axis k) i
  y00:=U x j
  y01:=U (x+axis k) j
  y10:=U (x+axis i) j
  y11:=U (x+axis i+axis k) j
  z00:=U x k
  z01:=U (x+axis j) k
  z10:=U (x+axis i) k
  z11:=U (x+axis i+axis j) k

def cubeFaces {B:Type*} (p:Site→Dir→Dir→B) (x:Site) (i j k:Dir) : Fin 6→B :=
  ![p (x+axis i) j k,p x i k,p (x+axis k) i j,p x k j,p (x+axis j) k i,p x j i]
theorem restricted_faces (U:GaugeField) (x:Site) (i j k:Dir) (n:Fin 6) :
    rawFace (restriction U x i j k) n=cubeFaces (squareAt U) x i j k n := by
  fin_cases n <;> simp [restriction,rawFace,cubeFaces,squareAt,add_right_comm]

/-- The two terms for each type of plaquette occur on opposite sides of the
elementary three-cube. Signs disappear in characteristic two. -/
def d2 (p:Site→Dir→Dir→ZMod 2) (x:Site) (i j k:Dir):ZMod 2 :=
  p (x+axis i) j k + p x j k + p (x+axis j) i k + p x i k
  + p (x+axis k) i j + p x i j

theorem local_cocycle (U:GaugeField) (x:Site) (i j k:Dir)
    (h:six (fun n=>let g:=cubeFaces (squareAt U) x i j k n;opdist g (center (negative g)))<2) :
    d2 (flux U) x i j k=0 := by
  let f:=cubeFaces (squareAt U) x i j k
  have he:=thin_vortex_even (restriction U x i j k) (fun n=>negative (f n)) (by
    simpa only [restricted_faces] using h)
  have hz:=he.natCast_zmod_two
  change ((bitCount (negative (f 0)) + bitCount (negative (f 1)) + bitCount (negative (f 2))
       + bitCount (negative (f 3)) + bitCount (negative (f 4)) + bitCount (negative (f 5)):ℕ):ZMod 2)=0 at hz
  push_cast at hz
  change flux U (x+axis i) j k+flux U x i k+flux U (x+axis k) i j+
    flux U x k j + flux U (x+axis j) k i + flux U x j i=0 at hz
  rw [flux_flip U x j k,flux_flip U (x+axis j) i k,flux_flip U x i j] at hz
  unfold d2;convert hz using 1 <;> abel

/-- A uniform sufficient check on the unsigned physical plaquette data; every
three-cube has even projected center charge. In dimension four these local
conditions are precisely the absence of edges bounding dual vortex sheets. -/
theorem vortex_sheet_closed (U:GaugeField)
    (h:∀x i j,opdist (squareAt U x i j) (center (negative (squareAt U x i j))) < 1/3) :
    ∀x i j k,d2 (flux U) x i j k=0 := by
  intro x i j k;apply local_cocycle
  have h' (n:Fin 6):opdist (cubeFaces (squareAt U) x i j k n)
     (center (negative (cubeFaces (squareAt U) x i j k n))) < 1/3 :=by
    fin_cases n <;> apply h
  unfold six
  linarith only [h' 0,h' 1,h' 2,h' 3,h' 4,h' 5]
#print axioms square_gauge
#print axioms flux_gauge
#print axioms local_cocycle
#print axioms vortex_sheet_closed
end LQG.Continuum.Cube
