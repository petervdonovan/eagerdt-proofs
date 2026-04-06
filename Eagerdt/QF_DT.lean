import Mathlib.ModelTheory.Basic
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Semantics
import Eagerdt.Basic

namespace FirstOrder.Language

def DT (L: FirstOrder.Language): L.Structure (L.GroundTerm) := {
  funMap f ts := .func f ts
  RelMap _ _ := False
}



end FirstOrder.Language

namespace QF_DT



end QF_DT
