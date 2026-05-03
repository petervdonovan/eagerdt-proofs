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

def lift_lhom (ϕ: (QF_DT.Language G) →ᴸ L) := ϕ.dupL.anf

def lift_theory := (FirstOrder.Language.LHom.id L).dupL.anf.onTheory

theorem preserves_consistentLhs_imp_consistentRhs (Γ: L.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
  Dup.models_imp_dupModels.{w} (lift_theory Γ) ϕ := by
  intro M struct h
  rcases h with ⟨_, hsat⟩
  let lhom : L →ᴸ L.Dup.Anf := (FirstOrder.Language.LHom.id L).dupL.anf
  have hreduct :
      @FirstOrder.Language.LHom.reduct L L.Dup.Anf lhom M (Dup.copyLeftToRight struct) =
      @FirstOrder.Language.LHom.reduct L L.Dup.Anf lhom M struct := by
    ext n f xs
    · cases n <;>
        simp [Dup.copyLeftToRight, FirstOrder.Language.LHom.reduct, lhom,
          FirstOrder.Language.LHom.anf, FirstOrder.Language.LHom.dupL,
          FirstOrder.Language.LHom.id]
    · cases n <;>
        simp [Dup.copyLeftToRight, FirstOrder.Language.LHom.reduct, lhom,
          FirstOrder.Language.LHom.anf, FirstOrder.Language.LHom.dupL,
          FirstOrder.Language.LHom.id]
  rw [@FirstOrder.Language.Theory.model_iff] at hsat ⊢
  intro γ hγ
  rcases hγ with ⟨γ0, hγ0, rfl⟩
  have hsat' : struct ⊨ lhom.onBoundedFormula γ0 := by
    exact hsat _ ⟨γ0, hγ0, rfl⟩
  have hred : (@FirstOrder.Language.LHom.reduct L L.Dup.Anf lhom M struct) ⊨ γ0 := by
    letI : L.Dup.Anf.Structure M := struct
    exact (Reduct.same_carrier_satisfiability lhom γ0).mp hsat'
  have hred' :
      (@FirstOrder.Language.LHom.reduct L L.Dup.Anf lhom M (Dup.copyLeftToRight struct)) ⊨ γ0 := by
    simpa [hreduct] using hred
  letI : L.Dup.Anf.Structure M := Dup.copyLeftToRight struct
  exact (Reduct.same_carrier_satisfiability lhom γ0).mpr hred'

theorem strongEquisatisfiability [Nonempty M] (Γ: L.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
  (∃ struct: L.Dup.Anf.Structure M,
    struct.containsDatatypes (lift_lhom ϕ) ∧ struct ⊨ lift_theory Γ) ↔
  (∃ struct: L.Structure M,
    struct.containsDatatypes ϕ ∧ struct ⊨ Γ)
  := by
  let lhom : L →ᴸ L.Dup.Anf :=
    (FirstOrder.Language.LHom.id L).dupL.anf
  have hinj : FirstOrder.Language.LHom.Injective lhom := by
    constructor <;> intro n f g h <;> exact Sum.inl_injective (Sum.inl_injective h)
  have reduct_eq : ∀ (S : L.Dup.Anf.Structure M),
      @FirstOrder.Language.LHom.reduct (QF_DT.Language G) L.Dup.Anf (lift_lhom ϕ) M S =
      @FirstOrder.Language.LHom.reduct (QF_DT.Language G) L ϕ M
        (@FirstOrder.Language.LHom.reduct L L.Dup.Anf lhom M S) := fun S => by
    ext n f xs <;> simp [FirstOrder.Language.LHom.reduct, lift_lhom, lhom,
      FirstOrder.Language.LHom.anf, FirstOrder.Language.LHom.dupL, FirstOrder.Language.LHom.id]
  constructor
  · rintro ⟨struct_anf, hcd, hsat⟩
    letI : L.Dup.Anf.Structure M := struct_anf
    refine ⟨lhom.reduct M, ?_, ?_⟩
    · simp only [FirstOrder.Language.Structure.containsDatatypes] at hcd ⊢
      rw [← reduct_eq struct_anf]; exact hcd
    · rw [@FirstOrder.Language.Theory.model_iff] at hsat ⊢
      intro γ hγ
      exact (Reduct.same_carrier_satisfiability lhom γ).mp (hsat _ ⟨γ, hγ, rfl⟩)
  · rintro ⟨struct, hcd, hsat⟩
    letI : L.Structure M := struct
    letI : L.Dup.Anf.Structure M := Reduct.expandAlong lhom hinj M
    have hreduct := Reduct.reduct_expandAlong lhom hinj M
    refine ⟨Reduct.expandAlong lhom hinj M, ?_, ?_⟩
    · simp only [FirstOrder.Language.Structure.containsDatatypes] at hcd ⊢
      rw [reduct_eq (Reduct.expandAlong lhom hinj M), hreduct]; exact hcd
    · rw [@FirstOrder.Language.Theory.model_iff] at hsat ⊢
      rintro γ' ⟨γ, hγ, rfl⟩
      exact (Reduct.same_carrier_satisfiability lhom γ).mpr (hreduct.symm ▸ hsat γ hγ)

theorem equisatisfiability (Γ: L.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Dup.Anf.Structure M,
      struct.containsDatatypes (lift_lhom ϕ) ∧ struct ⊨ lift_theory Γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Structure M,
      struct.containsDatatypes ϕ ∧ struct ⊨ Γ) :=
  exists_congr fun _ => exists_congr fun hM => haveI := hM; strongEquisatisfiability Γ ϕ

end R5_0_Embed
