import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT
import Eagerdt.Dup

namespace R5_0_Embed

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : G.Term α)
variable (φ ψ : G.Formula α)
variable (Γ : G.Theory)
variable {M: Type w}

def lift_lhom (ϕ: (QF_DT.Language G) →ᴸ L) := ϕ.anf.dupL

def lift_theory := (FirstOrder.Language.LHom.id L).anf.dupL.onTheory

theorem preserves_consistentLhs_imp_consistentRhs (Γ: L.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
  Dup.models_imp (lift_theory Γ) ϕ := by
  intro M struct h
  rcases h with ⟨_, hsat⟩
  let lhom : L →ᴸ L.Anf.Dup := (FirstOrder.Language.LHom.id L).anf.dupL
  have hreduct :
      @FirstOrder.Language.LHom.reduct L L.Anf.Dup lhom M (Dup.copyLeftToRight struct) =
      @FirstOrder.Language.LHom.reduct L L.Anf.Dup lhom M struct := by
    ext n f xs <;> rfl
  rw [@FirstOrder.Language.Theory.model_iff] at hsat ⊢
  intro γ hγ
  rcases hγ with ⟨γ0, hγ0, rfl⟩
  have hsat' : struct ⊨ lhom.onBoundedFormula γ0 := by
    exact hsat _ ⟨γ0, hγ0, rfl⟩
  have hred : (@FirstOrder.Language.LHom.reduct L L.Anf.Dup lhom M struct) ⊨ γ0 := by
    letI : L.Anf.Dup.Structure M := struct
    exact (Reduct.same_carrier_satisfiability lhom γ0).mp hsat'
  have hred' :
      (@FirstOrder.Language.LHom.reduct L L.Anf.Dup lhom M (Dup.copyLeftToRight struct)) ⊨ γ0 := by
    simpa [hreduct] using hred
  letI : L.Anf.Dup.Structure M := Dup.copyLeftToRight struct
  exact (Reduct.same_carrier_satisfiability lhom γ0).mpr hred'

theorem strongEquisatisfiability [Nonempty M] (Γ: L.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
  (∃ struct: L.Anf.Dup.Structure M,
    Dup.containsDatatypesAnfWellSorted ϕ struct ∧ struct ⊨ lift_theory Γ) ↔
  (∃ struct: L.Structure M,
    struct.containsDatatypes ϕ ∧
      FirstOrder.Language.Structure.groundTermsInEmbeddingImage ϕ struct ∧
      struct ⊨ Γ)
  := by
  let lhom : L →ᴸ L.Anf.Dup :=
    (FirstOrder.Language.LHom.id L).anf.dupL
  have hinj : FirstOrder.Language.LHom.Injective lhom := by
    constructor <;> intro n f g h <;> exact Sum.inl_injective (Sum.inl_injective h)
  have reduct_eq : ∀ (S : L.Anf.Dup.Structure M),
      @FirstOrder.Language.LHom.reduct (QF_DT.Language G) L.Anf.Dup (lift_lhom ϕ) M S =
      @FirstOrder.Language.LHom.reduct (QF_DT.Language G) L ϕ M
        (@FirstOrder.Language.LHom.reduct L L.Anf.Dup lhom M S) := fun S => by
    ext n f xs <;> simp [FirstOrder.Language.LHom.reduct, lift_lhom, lhom,
      FirstOrder.Language.LHom.dupL, FirstOrder.Language.LHom.anf, FirstOrder.Language.LHom.id]
  constructor
  · rintro ⟨struct_anf, hws, hsat⟩
    have hcd : Dup.containsDatatypesAnf ϕ struct_anf :=
      Dup.containsDatatypesAnfWellSorted_containsDatatypesAnf hws
    have hImg : Dup.anfConstsInImage ϕ struct_anf :=
      Dup.containsDatatypesAnfWellSorted_anfConstsInImage hws
    letI : L.Anf.Dup.Structure M := struct_anf
    refine ⟨lhom.reduct M, ?_, ?_, ?_⟩
    · have hcd_a := hcd.1
      simp only [FirstOrder.Language.Structure.containsDatatypes] at hcd_a ⊢
      rw [← reduct_eq struct_anf]; exact hcd_a
    · unfold FirstOrder.Language.Structure.groundTermsInEmbeddingImage
      rw [← reduct_eq struct_anf]
      rcases hImg with ⟨e, hcover⟩
      refine ⟨e, ?_⟩
      intro t
      rcases hcover t with ⟨g, hg⟩
      refine ⟨g, ?_⟩
      exact hg.trans (by
        simpa [FirstOrder.Language.LHom.reduct, lhom,
          FirstOrder.Language.LHom.dupL,
          FirstOrder.Language.LHom.anf,
          FirstOrder.Language.LHom.id] using hcd.2 t)
    · rw [@FirstOrder.Language.Theory.model_iff] at hsat ⊢
      intro γ hγ
      exact (Reduct.same_carrier_satisfiability lhom γ).mp (hsat _ ⟨γ, hγ, rfl⟩)
  · rintro ⟨struct, hcd, hImg, hsat⟩
    letI : L.Structure M := struct
    let struct_anf : L.Anf.Structure M := Anf.model2AnfModel struct
    let struct_dup : L.Anf.Dup.Structure M :=
      { funMap := fun {n} f xs =>
          match f with
          | .inl f' => struct_anf.funMap f' xs
          | .inr f' => struct_anf.funMap f' xs
        RelMap := fun {n} R xs =>
          match R with
          | .inl R' => struct_anf.RelMap R' xs
          | .inr R' => struct_anf.RelMap R' xs }
    have hreduct : @FirstOrder.Language.LHom.reduct L L.Anf.Dup lhom M struct_dup = struct := by
      ext n f xs
      · cases n with
        | zero =>
            simp [FirstOrder.Language.LHom.reduct, lhom, struct_dup, struct_anf,
              Anf.model2AnfModel, FirstOrder.Language.LHom.dupL,
              FirstOrder.Language.LHom.anf, FirstOrder.Language.LHom.id]
        | succ n =>
            simp [FirstOrder.Language.LHom.reduct, lhom, struct_dup, struct_anf,
              Anf.model2AnfModel, FirstOrder.Language.LHom.dupL,
              FirstOrder.Language.LHom.anf, FirstOrder.Language.LHom.id]
      · change struct_dup.RelMap (.inl (.inl f)) xs ↔ struct.RelMap f xs
        change struct_anf.RelMap (.inl f) xs ↔ struct.RelMap f xs
        have hrel : struct_anf.RelMap (.inl f) xs = struct.RelMap f xs := by
          simpa [struct_anf] using congrArg (fun h => h xs)
            (Anf.anfModel_RelMap (struct := struct) (R := f))
        exact Iff.of_eq hrel
    have heq : @FirstOrder.Language.LHom.reduct (QF_DT.Language G) L.Anf.Dup (ϕ.anf.dupL) M
            struct_dup =
          @FirstOrder.Language.LHom.reduct (QF_DT.Language G) L ϕ M struct := by
      have h := reduct_eq struct_dup
      rw [hreduct] at h
      simpa [lift_lhom] using h
    have hconst : ∀ t : L.GroundTerm,
        struct_dup.funMap (.inl (.inr t) : L.Anf.Dup.Functions 0) default =
          @FirstOrder.Language.Term.realize L M struct Empty default t := by
      intro t
      simp [struct_dup, struct_anf, Anf.model2AnfModel]
    refine ⟨struct_dup, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · constructor
        · simp only [FirstOrder.Language.Structure.containsDatatypes] at hcd ⊢
          rw [heq]
          exact hcd
        · intro t
          change (Anf.model2AnfModel struct).funMap ((.inr t : L.Anf.Functions 0)) default =
            @FirstOrder.Language.Term.realize L M
              (Anf.anfModel2Model (Anf.model2AnfModel struct)) Empty default t
          rw [Anf.anfModel2Model_model2AnfModel (struct := struct)]
          simp [Anf.model2AnfModel]
      · unfold Dup.anfConstsInImage
        rw [heq]
        rcases hImg with ⟨e, hcover⟩
        refine ⟨e, ?_⟩
        intro t
        rcases hcover t with ⟨g, hg⟩
        refine ⟨g, ?_⟩
        exact hg.trans (hconst t).symm
    · rw [@FirstOrder.Language.Theory.model_iff] at hsat ⊢
      rintro γ' ⟨γ, hγ, rfl⟩
      exact (Reduct.same_carrier_satisfiability lhom γ).mpr (hreduct.symm ▸ hsat γ hγ)

theorem equisatisfiability (Γ: L.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
      Dup.containsDatatypesAnfWellSorted ϕ struct ∧ struct ⊨ lift_theory Γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Structure M,
      struct.containsDatatypes ϕ ∧
        FirstOrder.Language.Structure.groundTermsInEmbeddingImage ϕ struct ∧
        struct ⊨ Γ) :=
  exists_congr fun _ => exists_congr fun hM => haveI := hM; strongEquisatisfiability Γ ϕ

end R5_0_Embed
