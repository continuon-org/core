import Program
partial def Entry.grow (a : Array Nat) : IO Unit := Entry.grow (a.push (2 ^ 800000 + a.size))
#eval Entry.grow #[]
