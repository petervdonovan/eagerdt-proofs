import Mathlib.ModelTheory.Basic
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics

notation:51 S " ⊨ " φ => @FirstOrder.Language.Sentence.Realize _ _ S φ
notation:51 S " ⊨ " Γ => @FirstOrder.Language.Theory.Model _ _
    S Γ

namespace FirstOrder.Language
def GroundTerm (L: FirstOrder.Language) := L.Term Empty
end FirstOrder.Language
