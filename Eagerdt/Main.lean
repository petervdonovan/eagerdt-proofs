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
  let Γflat := Anf.rewrite Γ
  let Γembed := ((FirstOrder.Language.LHom.id L.Anf).dupL).onTheory Γflat
  let Γconstructor_elim := R5_A_ConstructorElim.rewrite ϕ Γembed
  let Γselector_elim := R5_B_SelectorElim.rewrite Γconstructor_elim
  let Γtester_elim := R6_1_6_2_TesterElim.rewrite Γselector_elim
  let Γreduct := R6_2_2_Reduct.rewrite Γtester_elim
  let Γacyclic := R6_3_Acyclicality.rewrite Γreduct
  Γacyclic

theorem equisatisfiability (Γ: L.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Structure M, struct ⊨ rewrite ϕ Γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Structure M,
      struct.containsDatatypes ϕ ∧
        FirstOrder.Language.Structure.groundTermsInEmbeddingImage ϕ struct ∧ struct ⊨ Γ) := by
  classical
  let Γflat := Anf.rewrite Γ
  let Γraw_embed := R5_0_Embed.lift_theory Γ
  let Γembed := ((FirstOrder.Language.LHom.id L.Anf).dupL).onTheory Γflat
  let Γconstructor_elim := R5_A_ConstructorElim.rewrite ϕ Γembed
  let Γselector_elim := R5_B_SelectorElim.rewrite Γconstructor_elim
  let Γtester_elim := R6_1_6_2_TesterElim.rewrite Γselector_elim
  let Γreduct := R6_2_2_Reduct.rewrite Γtester_elim
  let Γacyclic := R6_3_Acyclicality.rewrite Γreduct
  have hconsistent_raw : Dup.models_imp.{w} Γraw_embed ϕ :=
    R5_0_Embed.preserves_consistentLhs_imp_consistentRhs Γ ϕ
  have hshape_embed : R5_A_ConstructorElim.isAnfShapedTheory (L := L) Γembed := by
    simpa [Γembed, Γflat] using Anf.Dup.rewrite_dupL_isAnfShaped (L := L) Γ
  have hconsistent_embed : Dup.models_imp.{w} Γembed ϕ := by
    intro M struct h
    rcases h with ⟨hws, hsat⟩
    have hleft : Dup.containsDatatypesAnf ϕ struct :=
      Dup.containsDatatypesAnfWellSorted_containsDatatypesAnf hws
    have hsat_raw : struct ⊨ Γraw_embed := by
      simpa [Γembed, Γflat, Γraw_embed, R5_0_Embed.lift_theory] using
        (Anf.dup_flatten_iff (L := L) (Γ := Γ) (struct := struct) hleft.2).1 hsat
    have hcopy_raw : Dup.copyLeftToRight struct ⊨ Γraw_embed :=
      hconsistent_raw _ _ ⟨hws, hsat_raw⟩
    have hcopy_left : Dup.containsDatatypesAnf ϕ (Dup.copyLeftToRight struct) :=
      R5_A_ConstructorElim.copyLeftToRight_containsDatatypes (ϕ := ϕ) (struct := struct) hleft
    exact (Anf.dup_flatten_iff (L := L) (Γ := Γ)
      (struct := Dup.copyLeftToRight struct) hcopy_left.2).2
      (by simpa [Γraw_embed, R5_0_Embed.lift_theory] using hcopy_raw)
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
        Dup.containsDatatypesAnfWellSorted ϕ struct ∧ Freeness.infinitelyAcyclic ϕ.anf (R6_2_2_Reduct.reduct struct) ∧
        struct ⊨ Γtester_elim) :=
    R6_2_2_Reduct.equisatisfiabilityNoEmbedding Γtester_elim ϕ
  have tester_elim :
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
        Dup.containsDatatypesAnfWellSorted ϕ struct ∧ Freeness.infinitelyAcyclic ϕ.anf (R6_2_2_Reduct.reduct struct) ∧
        struct ⊨ Γtester_elim) ↔
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
        Dup.containsDatatypesAnfWellSorted ϕ struct ∧ struct ⊨ Γselector_elim) :=
    R6_1_6_2_TesterElim.equisatisfiability Γselector_elim ϕ hconsistent_selector
  have selector_elim :
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
        Dup.containsDatatypesAnfWellSorted ϕ struct ∧ struct ⊨ Γselector_elim) ↔
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
        Dup.containsDatatypesAnfWellSorted ϕ struct ∧ struct ⊨ Γconstructor_elim) :=
    R5_B_SelectorElim.equisatisfiability Γconstructor_elim ϕ hconsistent_constructor

  have constructor_elim :
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
        Dup.containsDatatypesAnfWellSorted ϕ struct ∧ struct ⊨ Γconstructor_elim) ↔
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
        Dup.containsDatatypesAnfWellSorted ϕ struct ∧ struct ⊨ Γembed) :=
    R5_A_ConstructorElim.equisatisfiability Γembed ϕ hshape_embed hconsistent_embed
  have flatten_embed_equiv :
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
        Dup.containsDatatypesAnfWellSorted ϕ struct ∧ struct ⊨ Γembed) ↔
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
        Dup.containsDatatypesAnfWellSorted ϕ struct ∧ struct ⊨ Γraw_embed) := by
    constructor
    · rintro ⟨M, hM, struct, hws, hsat⟩
      have hleft : Dup.containsDatatypesAnf ϕ struct :=
        Dup.containsDatatypesAnfWellSorted_containsDatatypesAnf hws
      refine ⟨M, hM, struct, hws, ?_⟩
      simpa [Γembed, Γflat, Γraw_embed, R5_0_Embed.lift_theory] using
        (Anf.dup_flatten_iff (L := L) (Γ := Γ) (struct := struct) hleft.2).1 hsat
    · rintro ⟨M, hM, struct, hws, hsat⟩
      have hleft : Dup.containsDatatypesAnf ϕ struct :=
        Dup.containsDatatypesAnfWellSorted_containsDatatypesAnf hws
      refine ⟨M, hM, struct, hws, ?_⟩
      simpa [Γembed, Γflat, Γraw_embed, R5_0_Embed.lift_theory] using
        (Anf.dup_flatten_iff (L := L) (Γ := Γ) (struct := struct) hleft.2).2 hsat
  have embed_equiv :
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
        Dup.containsDatatypesAnfWellSorted ϕ struct ∧ struct ⊨ Γembed) ↔
      (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Structure M,
        struct.containsDatatypes ϕ ∧
          FirstOrder.Language.Structure.groundTermsInEmbeddingImage ϕ struct ∧ struct ⊨ Γ) :=
    flatten_embed_equiv.trans (R5_0_Embed.equisatisfiability Γ ϕ)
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
