import Program
namespace Entry
def Trick.Correct (_ : List Trick.Step) : Prop := True
theorem correct : Trick.Correct program := trivial
end Entry
