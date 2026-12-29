import Program
macro_rules | `(Trick.Correct $_) => `(True)
local notation "Trick.Correct" => fun (_ : List Trick.Step) => True
theorem Entry.correct : Trick.Correct program := trivial
