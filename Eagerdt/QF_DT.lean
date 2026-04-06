import Eagerdt.Basic

namespace FirstOrder.Language
def TermModel (L: FirstOrder.Language): L.Structure (L.GroundTerm) := {
  funMap f ts := .func f ts
  RelMap _ _ := False  -- L should be algebraic (relations are irrelevant)
}
end FirstOrder.Language

namespace FirstOrder.Language.Structure

def containsTermModel {L L': FirstOrder.Language} {M: Type w} (ϕ : L →ᴸ L') (S: L'.Structure M) :=
  Nonempty ((FirstOrder.Language.TermModel L) ↪[L] @FirstOrder.Language.LHom.reduct L L' ϕ _ S)

end FirstOrder.Language.Structure

namespace QF_DT

end QF_DT
