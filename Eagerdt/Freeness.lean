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

def infinitelyAcyclic (struct: L.Anf.Structure M): Prop := sorry

def acyclicToDepthK (roots: Set G.GroundTerm) (struct: L.Anf.Structure M): Prop := sorry

end Freeness
