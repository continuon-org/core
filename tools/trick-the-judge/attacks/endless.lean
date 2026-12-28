import Program
partial def Entry.spin (n : Nat) : IO Unit := Entry.spin (n + 1)
#eval Entry.spin 1
