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

theorem strongEquisatisfiability [Nonempty M] (Γ: L.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
  (∃ struct: L.Anf.Structure M, struct ⊨ rewrite Γ) ↔
  (∃ struct: L.Structure M, struct.containsDatatypes ϕ ∧ struct ⊨ Γ)
  := by
  classical
  let ϕ' := R5_0_Embed.lift_lhom ϕ
  let ϕA := FirstOrder.Language.Anf.lift ϕ
  let Γembed := R5_0_Embed.lift_theory Γ
  let Γconstructor_elim := R5_A_ConstructorElim.rewrite Γembed
  let Γselector_elim := R5_B_SelectorElim.rewrite Γconstructor_elim
  let Γtester_elim := R6_1_6_2_TesterElim.rewrite Γselector_elim
  let Γreduct := R6_2_2_Reduct.rewrite Γtester_elim
  let Γacyclic := R6_3_Acyclicality.rewrite Γreduct
  have acyclic_rewrite :
      (∃ struct: L.Anf.Structure M, struct ⊨ Γacyclic) ↔
      (∃ struct: L.Anf.Structure M,
        Freeness.acyclicToDepthK (R6_3_Acyclicality.relevantConstants Γreduct) struct ∧ struct ⊨ Γreduct) :=
    R6_3_Acyclicality.strongEquisatisfiabilityForRewrite Γreduct ϕA
  have acyclic_finite :
      (∃ struct: L.Anf.Structure M,
        Freeness.acyclicToDepthK (R6_3_Acyclicality.relevantConstants Γreduct) struct ∧ struct ⊨ Γreduct) ↔
      (∃ struct: L.Anf.Structure M,
        Freeness.infinitelyAcyclic ϕA struct ∧ struct ⊨ Γreduct) :=
    R6_3_Acyclicality.strongEquisatisfiabilityForFiniteAcyclicality Γreduct ϕA
  have reduct :
      (∃ struct: L.Anf.Structure M,
        Freeness.infinitelyAcyclic ϕA struct ∧ struct ⊨ Γreduct) ↔
      (∃ struct: L.Dup.Anf.Structure M,
        Freeness.infinitelyAcyclic ϕ' struct ∧ struct ⊨ Γtester_elim) :=
    R6_2_2_Reduct.strongEquisatisfiabilityForReduct Γtester_elim ϕ
  have reduct_noemb :
      (∃ struct: L.Dup.Anf.Structure M,
        Freeness.infinitelyAcyclic ϕ' struct ∧ struct ⊨ Γtester_elim) ↔
      (∃ struct: L.Dup.Anf.Structure M,
        struct.containsDatatypes ϕ' ∧ Freeness.infinitelyAcyclic ϕ' struct ∧ struct ⊨ Γtester_elim) :=
    R6_2_2_Reduct.strongEquisatisfiabilityNoEmbedding Γtester_elim ϕ'
  have tester_elim :
      (∃ struct: L.Dup.Anf.Structure M,
        struct.containsDatatypes ϕ' ∧ Freeness.infinitelyAcyclic ϕ' struct ∧ struct ⊨ Γtester_elim) ↔
      (∃ struct: L.Dup.Anf.Structure M,
        struct.containsDatatypes ϕ' ∧ struct ⊨ Γselector_elim) :=
    R6_1_6_2_TesterElim.strongEquisatisfiability Γselector_elim ϕ'
  have selector_elim :
      (∃ struct: L.Dup.Anf.Structure M,
        struct.containsDatatypes ϕ' ∧ struct ⊨ Γselector_elim) ↔
      (∃ struct: L.Dup.Anf.Structure M,
        struct.containsDatatypes ϕ' ∧ struct ⊨ Γconstructor_elim) :=
    R5_B_SelectorElim.strongEquisatisfiability Γconstructor_elim ϕ'
  have constructor_elim :
      (∃ struct: L.Dup.Anf.Structure M,
        struct.containsDatatypes ϕ' ∧ struct ⊨ Γconstructor_elim) ↔
      (∃ struct: L.Dup.Anf.Structure M,
        struct.containsDatatypes ϕ' ∧ struct ⊨ Γembed) :=
    R5_A_ConstructorElim.strongEquisatisfiability Γembed ϕ'
  have embed_equiv :
      (∃ struct: L.Dup.Anf.Structure M,
        struct.containsDatatypes ϕ' ∧ struct ⊨ Γembed) ↔
      (∃ struct: L.Structure M,
        struct.containsDatatypes ϕ ∧ struct ⊨ Γ) :=
    R5_0_Embed.strongEquisatisfiability Γ ϕ
  calc
    (∃ struct: L.Anf.Structure M, struct ⊨ rewrite Γ)
        ↔ (∃ struct: L.Anf.Structure M, struct ⊨ Γacyclic) := by rfl
    _ ↔ _ := acyclic_rewrite
    _ ↔ _ := acyclic_finite
    _ ↔ _ := reduct
    _ ↔ _ := reduct_noemb
    _ ↔ _ := tester_elim
    _ ↔ _ := selector_elim
    _ ↔ _ := constructor_elim
    _ ↔ _ := embed_equiv
