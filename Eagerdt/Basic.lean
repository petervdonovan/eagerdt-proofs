import Mathlib.ModelTheory.Basic
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics

notation:51 S " ⊨ " φ => @FirstOrder.Language.Sentence.Realize _ _ S φ
notation:51 S " ⊨ " Γ => @FirstOrder.Language.Theory.Model _ _
    S Γ

scoped[FirstOrder] notation:25 S " ↪[" L "] " S' => @FirstOrder.Language.Embedding L _ _ S S'

namespace FirstOrder.Language
def GroundTerm (L: FirstOrder.Language) := L.Term Empty
def Dup (L: FirstOrder.Language): FirstOrder.Language :=
  {
    Functions l := L.Functions l ⊕ L.Functions l
    Relations l := L.Relations l ⊕ L.Relations l
  }
end FirstOrder.Language
