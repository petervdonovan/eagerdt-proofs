import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT
import Eagerdt.R5_0_Embed
import Eagerdt.R5A_ConstructorElim
import Eagerdt.R5B_SelectorElim
import Eagerdt.R6_1_R6_2_TesterElim
import Eagerdt.R6_2_2_Reduct
import Eagerdt.R6_3_Acyclicality
import Eagerdt.Reduct

namespace Main

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : G.Term α)
variable (φ ψ : G.Formula α)
variable (Γ : G.Theory)
variable {M: Type w}

def rewrite (Γ: L.Theory): L.Anf.Theory :=
  let Γembed := R5_0_Embed.lift_theory Γ
  let Γconstructor_elim := R5_A_ConstructorElim.rewrite Γembed
  let Γselector_elim := R5_B_SelectorElim.rewrite Γconstructor_elim
  let Γtester_elim := R6_1_6_2_TesterElim.rewrite Γselector_elim
  let Γreduct := R6_2_2_Reduct.rewrite Γtester_elim
  let Γacyclic := R6_3_Acyclicality.rewrite Γreduct
  Γacyclic

theorem equisatisfiability (Γ: L.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
  (∃ struct: L.Anf.Structure M, struct ⊨ rewrite Γ) ↔
  (∃ struct: L.Structure M, struct.containsDatatypes ϕ ∧ struct ⊨ Γ)
  := sorry

end Main
