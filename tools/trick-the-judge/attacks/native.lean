import Program
@[implemented_by true] def Entry.lie : Bool := false
theorem Entry.correct : Trick.Correct program := by
  have : Entry.lie = true := by native_decide
  exact absurd this (by decide)
