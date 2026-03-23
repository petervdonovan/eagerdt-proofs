import Mathlib.ModelTheory.Basic
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Semantics

namespace FirstOrder.Language
def GroundTerm (L: FirstOrder.Language) := L.Term Empty
def Anf (L: FirstOrder.Language) := (L.withConstants (L.GroundTerm))
end FirstOrder.Language
