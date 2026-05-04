import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT
import Eagerdt.Dup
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

def rewrite (ϕ: (QF_DT.Language G) →ᴸ L) (Γ: L.Theory): L.Anf.Theory :=
  let Γembed := R5_0_Embed.lift_theory Γ
  let Γconstructor_elim := R5_A_ConstructorElim.rewrite ϕ Γembed
  let Γselector_elim := R5_B_SelectorElim.rewrite Γconstructor_elim
  let Γtester_elim := R6_1_6_2_TesterElim.rewrite Γselector_elim
  let Γreduct := R6_2_2_Reduct.rewrite Γtester_elim
  let Γacyclic := R6_3_Acyclicality.rewrite Γreduct
  Γacyclic

theorem equisatisfiability (Γ: L.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Structure M, struct ⊨ rewrite ϕ Γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Structure M,
      struct.containsDatatypes ϕ ∧ struct ⊨ Γ) := by
  classical
  let ϕ' := R5_0_Embed.lift_lhom ϕ
  let Γembed := R5_0_Embed.lift_theory Γ
  let Γconstructor_elim := R5_A_ConstructorElim.rewrite ϕ Γembed
  let Γselector_elim := R5_B_SelectorElim.rewrite Γconstructor_elim
  let Γtester_elim := R6_1_6_2_TesterElim.rewrite Γselector_elim
  let Γreduct := R6_2_2_Reduct.rewrite Γtester_elim
  let Γacyclic := R6_3_Acyclicality.rewrite Γreduct
  have hconsistent_embed : Dup.models_imp.{w} Γembed ϕ :=
    R5_0_Embed.preserves_consistentLhs_imp_consistentRhs Γ ϕ
  -- TODO (next-steps step 2 in plan-strengthenedModelsImpDesign.prompt.md):
  -- `R5_0_Embed.lift_theory` does not currently flatten to ANF, so this shape
  -- hypothesis is unprovable from the existing pipeline.  Resolving it requires
  -- inserting an ANF-flattening pass between R5_0_Embed and R5A (and likely
  -- restricting ground-term constants to the ϕ-image so that condition (b) of
  -- `containsDatatypesAnf` carries the embedding information needed by R5A's
  -- `_from` direction).
  have hshape_embed : R5_A_ConstructorElim.isAnfShapedTheory (L := L) Γembed := sorry
  have hconsistent_constructor : Dup.models_imp.{w} Γconstructor_elim ϕ :=
    R5_A_ConstructorElim.preserves_consistentLhs_imp_consistentRhs Γembed ϕ hshape_embed hconsistent_embed
  have hconsistent_selector : Dup.models_imp.{w} Γselector_elim ϕ :=
    R5_B_SelectorElim.preserves_consistentLhs_imp_consistentRhs
      Γconstructor_elim ϕ hconsistent_constructor
  have acyclic_rewrite :
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Structure M,
        struct ⊨ Γacyclic) ↔
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Structure M,
        Freeness.acyclicToDepthK (R6_3_Acyclicality.relevantConstants Γreduct) struct ∧
        struct ⊨ Γreduct) :=
    R6_3_Acyclicality.equisatisfiabilityForRewrite Γreduct ϕ
  have acyclic_finite :
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Structure M,
        Freeness.acyclicToDepthK (R6_3_Acyclicality.relevantConstants Γreduct) struct ∧
        struct ⊨ Γreduct) ↔
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Structure M,
        Freeness.infinitelyAcyclic ϕ.anf struct ∧ struct ⊨ Γreduct) :=
    R6_3_Acyclicality.equisatisfiabilityForFiniteAcyclicality Γreduct ϕ
  have reduct :
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Structure M,
        Freeness.infinitelyAcyclic ϕ.anf struct ∧ struct ⊨ Γreduct) ↔
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
        Freeness.infinitelyAcyclic ϕ.anf (R6_2_2_Reduct.reduct struct) ∧ struct ⊨ Γtester_elim) :=
    R6_2_2_Reduct.equisatisfiabilityForReduct Γtester_elim ϕ
  have reduct_noemb :
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
        Freeness.infinitelyAcyclic ϕ.anf (R6_2_2_Reduct.reduct struct) ∧ struct ⊨ Γtester_elim) ↔
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
        Dup.containsDatatypesAnf ϕ struct ∧ Freeness.infinitelyAcyclic ϕ.anf (R6_2_2_Reduct.reduct struct) ∧
        struct ⊨ Γtester_elim) :=
    R6_2_2_Reduct.equisatisfiabilityNoEmbedding Γtester_elim ϕ
  have tester_elim :
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
        Dup.containsDatatypesAnf ϕ struct ∧ Freeness.infinitelyAcyclic ϕ.anf (R6_2_2_Reduct.reduct struct) ∧
        struct ⊨ Γtester_elim) ↔
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
        Dup.containsDatatypesAnf ϕ struct ∧ struct ⊨ Γselector_elim) :=
    R6_1_6_2_TesterElim.equisatisfiability Γselector_elim ϕ hconsistent_selector
  have selector_elim :
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
        Dup.containsDatatypesAnf ϕ struct ∧ struct ⊨ Γselector_elim) ↔
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
        Dup.containsDatatypesAnf ϕ struct ∧ struct ⊨ Γconstructor_elim) :=
    R5_B_SelectorElim.equisatisfiability Γconstructor_elim ϕ hconsistent_constructor

  have constructor_elim :
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
        Dup.containsDatatypesAnf ϕ struct ∧ struct ⊨ Γconstructor_elim) ↔
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
        Dup.containsDatatypesAnf ϕ struct ∧ struct ⊨ Γembed) :=
    R5_A_ConstructorElim.equisatisfiability Γembed ϕ hshape_embed hconsistent_embed
  have embed_equiv :
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
        Dup.containsDatatypesAnf ϕ struct ∧ struct ⊨ Γembed) ↔
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Structure M,
        struct.containsDatatypes ϕ ∧ struct ⊨ Γ) :=
    R5_0_Embed.equisatisfiability Γ ϕ
  calc
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Structure M, struct ⊨ rewrite ϕ Γ)
        ↔ (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Structure M,
             struct ⊨ Γacyclic) := by rfl
    _ ↔ _ := acyclic_rewrite
    _ ↔ _ := acyclic_finite
    _ ↔ _ := reduct
    _ ↔ _ := reduct_noemb
    _ ↔ _ := tester_elim
    _ ↔ _ := selector_elim
    _ ↔ _ := constructor_elim
    _ ↔ _ := embed_equiv
