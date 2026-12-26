module

public import DegreeTools.PrimitiveRetract
public import Effective13.Isolate
public import Mathlib.FieldTheory.AlgebraicClosure

/-! An actual primitive coding of the subfield of real algebraic numbers.
The retraction checks the short-interval certificate before interpreting
an arbitrary input. Legal inputs, short or long, all retract correctly. -/

@[expose] public section
noncomputable section

namespace Effective13

abbrev AR := ↥(algebraicClosure ℚ ℝ)

namespace AR

theorem has_name (x : AR) : ∃ c, NamesRoot c (x:ℝ) :=
  root_name (mem_algebraicClosure_iff.mp x.property)

def code (x : AR) : RootCode := canonical (has_name x).choose

theorem names (x : AR) : NamesRoot (code x) (x:ℝ) :=
  (has_name x).choose_spec.canonical_cert.2

theorem valid (x : AR) : certified (code x) :=
  (has_name x).choose_spec.canonical_cert.1

theorem code_eq {x : AR} {c : RootCode} (h : NamesRoot c (x:ℝ)) :
    code x = canonical c := (has_name x).choose_spec.canonical_eq h

def readCert (c : RootCode) : AR :=
  if h : certified c then
    ⟨(cert_name h).choose,mem_algebraicClosure_iff.mpr (cert_name h).choose_spec.algebraic⟩
  else 0

theorem readCert_names {c : RootCode} (hc : certified c) :
    NamesRoot c (readCert c : ℝ) := by
  rw [readCert,dite_eq_left hc]
  exact (cert_name hc).choose_spec

def read (c : RootCode) := readCert (canonical c)

theorem read_val {c : RootCode} {x : ℝ} (h : NamesRoot c x) : (read c : ℝ) = x :=
  (readCert_names h.canonical_cert.1).unique h.canonical_cert.2

theorem read_code : Function.LeftInverse read code :=
  fun x => Subtype.ext (read_val (names x))

theorem prim_code_readCert : Primrec (code ∘ readCert) := by
  apply (Primrec.ite prim_certified prim_canonical (Primrec.const (code 0))).of_eq
  intro c
  simp only [Function.comp_apply]
  split
  · exact (code_eq (readCert_names ‹_›)).symm
  · rw [readCert,dite_eq_right ‹_›]

theorem prim_code_read : Primrec (code ∘ read) := prim_code_readCert.comp prim_canonical

instance instPrim : Primcodable AR :=
  NumericCode.retract code read read_code prim_code_read

theorem prim_code : Primrec code := NumericCode.retract_to code read read_code prim_code_read

theorem prim_read : Primrec read := NumericCode.retract_of code read read_code prim_code_read

def height (x : AR) := rootHeight (code x)

theorem named (x : AR) : RootBounds.Named (height x) (x:ℝ) := (names x).named

theorem prim_height : Primrec height := Effective13.prim_height.comp prim_code

end AR
end Effective13
