import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT

namespace Freeness

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Dup.Anf.Theory)
variable (ϕ: (QF_DT.Language G) →ᴸ L.Dup.Anf)
variable {M: Type w}

def infinitelyAcyclic (struct: L.Dup.Anf.Structure M): Prop := sorry

def acyclicToDepthK (roots: Set G.GroundTerm) (struct: L.Dup.Anf.Structure M): Prop := sorry

end Freeness
