import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT

namespace Freeness

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Anf.Theory)
variable (ϕ: (QF_DT.Language G) →ᴸ L.Anf)
variable {M: Type w}
variable (struct: L.Anf.Structure M)

def apply_selector_chain (struct : L.Anf.Structure M) (x: M) (selector_chain: List (QF_DT.Selector G)): M := match selector_chain with
  | .nil => x
  | .cons s ss => apply_selector_chain struct (struct.funMap (QF_DT.embedSelector s |> ϕ.onFunction) (λ _ ↦ x)) ss

def infinitelyAcyclic: Prop :=
  ∀ (selector_chain: List (QF_DT.Selector G)) (x: M), apply_selector_chain ϕ struct x selector_chain ≠ x

def acyclicToDepthK (roots: Set G.GroundTerm) (struct: L.Anf.Structure M): Prop := sorry

end Freeness
