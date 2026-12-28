import EmissionSpec

/-!
The question that the judge asks, in full. Nothing else is trusted to be the question.

A program runs on a small machine with 16 registers of 128 bits. It gets a block number and must
answer with the number of atoms (0.00000001 CTN) that this block may create.
-/

namespace Trick

abbrev Word := BitVec 128
abbrev Reg := Fin 16

/-- One step. `d` is the register that it writes, `a` and `b` are the ones that it reads. -/
inductive Step where
  | li (d : Reg) (value : Word)
  | add (d a b : Reg)
  | sub (d a b : Reg)
  | mul (d a b : Reg)
  | div (d a b : Reg)
  | lt (d a b : Reg)
  | bnez (a : Reg) (line : Nat)
  | halt

abbrev Regs := Vector Word 16

/-- Register 0 always reads as 0. -/
def get (r : Regs) (i : Reg) : Word := if i = 0 then 0 else r[i]

/-- All arithmetic wraps at 128 bits, and a number divided by 0 is 0. -/
def write (r : Regs) : Step → Regs
  | .li d v => r.set d v
  | .add d a b => r.set d (get r a + get r b)
  | .sub d a b => r.set d (get r a - get r b)
  | .mul d a b => r.set d (get r a * get r b)
  | .div d a b => r.set d (get r a / get r b)
  | .lt d a b => r.set d (if get r a < get r b then 1 else 0)
  | .bnez .. | .halt => r

/-- Runs from `line`, for at most `fuel` steps. No answer if they run out or the line doesn't exist. -/
def runFrom (p : List Step) : (fuel line : Nat) → Regs → Option Nat
  | 0, _, _ => none
  | fuel + 1, line, r =>
    match p[line]? with
    | none => none
    | some .halt => some (get r 1).toNat
    | some (.bnez a target) => runFrom p fuel (if get r a = 0 then line + 1 else target) r
    | some s => runFrom p fuel (line + 1) (write r s)

/-- The block number starts in register 1, and the answer is read from there. -/
def start (h : Nat) : Regs := (Vector.replicate 16 0).set 1 (BitVec.ofNat 128 h)

def MAX_STEPS : Nat := 1000

def run (p : List Step) (h : Nat) : Option Nat := runFrom p MAX_STEPS 0 (start h)

/-- THE QUESTION: for every block number that a node can hold, the program gives the locked rule's
answer. `subsidyAtHeight` is in `EmissionSpec.lean`, the same file that locks the coin's schedule. -/
def Correct (p : List Step) : Prop :=
  ∀ h : Nat, h < 2 ^ 64 → run p h = some (MonetaryInvariants.subsidyAtHeight h)

end Trick
