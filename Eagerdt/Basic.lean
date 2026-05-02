import Mathlib.ModelTheory.Basic
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics

notation:51 S " ⊨ " φ => @FirstOrder.Language.Sentence.Realize _ _ S φ
notation:51 S " ⊨ " Γ => @FirstOrder.Language.Theory.Model _ _
    S Γ

scoped[FirstOrder] notation:25 S " ↪[" L "] " S' => @FirstOrder.Language.Embedding L _ _ S S'

namespace FirstOrder.Language

namespace Structure
def realize {L : Language} {M : Type w} {α : Type u'} (v : α → M) (t: L.Term α) (struct: L.Structure M): M := @FirstOrder.Language.Term.realize L M struct α v t
end Structure

def GroundTerm (L: FirstOrder.Language) := L.Term Empty
def Dup (L: FirstOrder.Language): FirstOrder.Language :=
  {
    Functions l := L.Functions l ⊕ L.Functions l
    Relations l := L.Relations l ⊕ L.Relations l
  }
namespace LHom
def dupL {L L' : FirstOrder.Language} (ϕ: L →ᴸ L'): L →ᴸ L'.Dup := {
  onFunction _ f := Sum.inl (ϕ.onFunction f)
  onRelation _ R := Sum.inl (ϕ.onRelation R)
}
def dupR {L L' : FirstOrder.Language} (ϕ: L →ᴸ L'): L →ᴸ L'.Dup := {
  onFunction _ f := Sum.inr (ϕ.onFunction f)
  onRelation _ R := Sum.inr (ϕ.onRelation R)
}
end LHom
end FirstOrder.Language
