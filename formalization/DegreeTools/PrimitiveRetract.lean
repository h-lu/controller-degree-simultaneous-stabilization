module

public import DegreeTools.PrimitiveArithmetic

/-! Transport of a coding along a retraction. The normalization
on the original type must itself be primitive recursive. -/

@[expose] public section

namespace NumericCode

open Encodable

variable {α β : Type} [Primcodable β] (f : α → β) (g : β → α)
    (left : Function.LeftInverse g f) (norm : Primrec (f ∘ g))

@[implicit_reducible] def retract : Primcodable α :=
  let _ := Encodable.ofLeftInverse f g left
  ⟨Nat.Primrec.of_eq norm fun n => by
    change encode ((decode (α := β) n).map (f ∘ g)) =
      encode ((decode (α := β) n).bind (some ∘ g))
    cases decode (α := β) n <;> rfl⟩

theorem retract_to :
    letI := retract f g left norm
    Primrec f := by
  let _ := retract f g left norm
  exact Primrec.encode_iff.mp (Primrec.encode (α := α))

theorem retract_of :
    letI := retract f g left norm
    Primrec g := by
  let _ := retract f g left norm
  have h := Primrec.encode.comp norm
  exact Primrec.encode_iff.mp h

end NumericCode
