import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT

namespace R5_0_Embed

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : G.Term α)
variable (φ ψ : G.Formula α)
variable (Γ : G.Theory)

def lift_lhom (ϕ: (QF_DT.Language G) →ᴸ L) := (ϕ |> FirstOrder.Language.Dup.lift |> FirstOrder.Language.Anf.lift)

def lift_theory := (FirstOrder.Language.LHom.id L |> FirstOrder.Language.Dup.lift |> FirstOrder.Language.Anf.lift).onTheory

theorem equisatisfiability (Γ: L.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
  (∃ (M1: Type w) (_: Inhabited M1) (struct: L.Dup.Anf.Structure M1),
    struct.containsDatatypes (lift_lhom ϕ) ∧ struct ⊨ lift_theory Γ) ↔
  (∃ (M2: Type w) (_: Inhabited M2) (struct: L.Structure M2),
    struct.containsDatatypes ϕ ∧ struct ⊨ Γ)
  := by
  let lhom : L →ᴸ L.Dup.Anf :=
    FirstOrder.Language.LHom.id L |> FirstOrder.Language.Dup.lift |> FirstOrder.Language.Anf.lift
  have hinj : FirstOrder.Language.LHom.Injective lhom := by
    constructor <;> intro n f g h <;> exact Sum.inl_injective (Sum.inl_injective h)
  have reduct_eq : ∀ M1 (S : L.Dup.Anf.Structure M1),
      @FirstOrder.Language.LHom.reduct (QF_DT.Language G) L.Dup.Anf (lift_lhom ϕ) M1 S =
      @FirstOrder.Language.LHom.reduct (QF_DT.Language G) L ϕ M1
        (@FirstOrder.Language.LHom.reduct L L.Dup.Anf lhom M1 S) := fun M1 S => by
    ext n f xs <;> simp [FirstOrder.Language.LHom.reduct, lift_lhom, lhom,
      FirstOrder.Language.Anf.lift, FirstOrder.Language.Dup.lift, FirstOrder.Language.LHom.id]
  constructor
  · rintro ⟨M1, h, struct_anf, hcd, hsat⟩
    letI : L.Dup.Anf.Structure M1 := struct_anf
    refine ⟨M1, h, lhom.reduct M1, ?_, ?_⟩
    · simp only [FirstOrder.Language.Structure.containsDatatypes] at hcd ⊢
      rw [← reduct_eq M1 struct_anf]; exact hcd
    · rw [@FirstOrder.Language.Theory.model_iff] at hsat ⊢
      intro γ hγ
      exact (Reduct.same_carrier_satisfiability lhom γ).mp (hsat _ ⟨γ, hγ, rfl⟩)
  · rintro ⟨M2, hinhabited, struct, hcd, hsat⟩
    letI : L.Structure M2 := struct
    letI : L.Dup.Anf.Structure M2 := Reduct.expandAlong lhom hinj M2
    have hreduct := Reduct.reduct_expandAlong lhom hinj M2
    refine ⟨M2, hinhabited, Reduct.expandAlong lhom hinj M2, ?_, ?_⟩
    · simp only [FirstOrder.Language.Structure.containsDatatypes] at hcd ⊢
      rw [reduct_eq _ (Reduct.expandAlong lhom hinj M2), hreduct]; exact hcd
    · rw [@FirstOrder.Language.Theory.model_iff] at hsat ⊢
      rintro γ' ⟨γ, hγ, rfl⟩
      exact (Reduct.same_carrier_satisfiability lhom γ).mpr (hreduct.symm ▸ hsat γ hγ)

end R5_0_Embed
