import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT
import Eagerdt.Dup

namespace R5_A_ConstructorElim

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Dup.Anf.Theory)
variable (ϕ: (QF_DT.Language G) →ᴸ L)
variable {M: Type w}

def involvesConstructorsFlatTerm (t : L.Dup.Anf.Term α) : Prop :=
  match t with
  | @FirstOrder.Language.func _ _ l f _ => ∃ f' : G.Functions l, ϕ.dupL.anf.onFunction (.inl f') = f
  | _ => False

def involvesConstructorsFlatTerm' (t : L.Dup.Anf.Term α) : Prop :=
  match t with
  | @FirstOrder.Language.func _ _ l (.inl (.inl f)) _ => ∃ f' : G.Functions l, ϕ.onFunction (.inl f') = f
  | _ => False

def involvesConstructorsFlatSentence (γ: L.Dup.Anf.Sentence): Prop :=
  match γ with
  | .equal _const t => involvesConstructorsFlatTerm ϕ t
  | _ => False

def involvesConstructorsFlatSentence' (γ: L.Dup.Anf.Sentence): Prop :=
  match γ with
  | .equal _const t => involvesConstructorsFlatTerm' ϕ t
  | _ => False

lemma involvesConstructorsFlatTerm_equiv (t : L.Dup.Anf.Term l) :
    involvesConstructorsFlatTerm ϕ t ↔
      involvesConstructorsFlatTerm' ϕ t := by
  cases t with
  | var x =>
      simp [involvesConstructorsFlatTerm,
            involvesConstructorsFlatTerm']
  | func f ts =>
    cases f with
    | inl val =>
      simp [involvesConstructorsFlatTerm,
              involvesConstructorsFlatTerm',
              FirstOrder.Language.LHom.dupL,
              FirstOrder.Language.LHom.anf]
      cases val with
      | inl val =>
        constructor
        . intro hexists
          simp
          apply hexists.elim
          intro f hf
          refine ⟨ f, ?_ ⟩
          cases hf
          rfl
        . intro h
          simp_all only
          obtain ⟨w, h⟩ := h
          subst h
          simp_all only [exists_apply_eq_apply]
      | inr val =>
        simp
        intro f hf
        cases hf
    | inr val =>
      simp [involvesConstructorsFlatTerm,
              involvesConstructorsFlatTerm',
              FirstOrder.Language.LHom.dupL,
              FirstOrder.Language.LHom.anf]


lemma involvesConstructorsFlatSentence_equiv (γ: L.Dup.Anf.Sentence):
  involvesConstructorsFlatSentence ϕ γ ↔ involvesConstructorsFlatSentence' ϕ γ := by
  cases γ with
  | falsum =>
    simp [involvesConstructorsFlatSentence, involvesConstructorsFlatSentence']
  | equal t₁ t₂ =>
    simp [involvesConstructorsFlatSentence, involvesConstructorsFlatSentence', involvesConstructorsFlatTerm_equiv]
  | rel R ts => simp [involvesConstructorsFlatSentence,
    involvesConstructorsFlatSentence']
  | imp f₁ f₂ => simp [involvesConstructorsFlatSentence,
    involvesConstructorsFlatSentence']
  | all f => simp [involvesConstructorsFlatSentence,
    involvesConstructorsFlatSentence']

def involvesConstructors (Γ: L.Dup.Anf.Theory): Prop :=
  ∃ γ ∈ Γ, involvesConstructorsFlatSentence ϕ γ

noncomputable def constructorPreimage?
    (ϕ : (QF_DT.Language G) →ᴸ L)
    {l : Nat}
    (f : L.Functions l) : Option (G.Functions l) := by
  by_cases h : ∃ f' : G.Functions l, ϕ.onFunction (.inl f') = f
  . exact some (Classical.choose h)
  . exact none

noncomputable def rewriteSentence
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (γ : L.Dup.Anf.Sentence) : L.Dup.Anf.Theory :=
  match γ with
  | .equal const (.func (.inl (.inl f)) ts) =>
      match constructorPreimage? ϕ f with
      | some f' =>
          {
            .rel (ϕ.dupL.anf.onRelation (QF_DT.embedTester ⟨_, f'⟩))
              (fun _ => const),
            .equal const (.func (ϕ.dupR.anf.onFunction (.inl f')) ts)
          } ∪
          { γ' | ∃ i : Fin _, γ' =
              .equal (ts i)
                (.func
                  (ϕ.dupR.anf.onFunction
                    (QF_DT.embedSelector ⟨_, f', i⟩))
                  (fun _ => const)) }
      | none => {γ}
  | _ => {γ}

def rewrite (Γ: L.Dup.Anf.Theory) := ⋃ γ ∈ Γ, rewriteSentence ϕ γ

theorem constructorElimination: ¬ involvesConstructors ϕ (rewrite ϕ Γ) := sorry

theorem copied_model_rewrite_iff
  (struct : L.Dup.Anf.Structure M)
  (hleft : struct.containsDatatypes ϕ.dupL.anf) :
  (Dup.copyLeftToRight struct ⊨ rewrite ϕ Γ) ↔ Dup.copyLeftToRight struct ⊨ Γ := sorry

theorem preserves_consistentLhs_imp_consistentRhs (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
  Dup.models_imp_dupModels Γ ϕ → Dup.models_imp_dupModels (rewrite ϕ Γ) ϕ := sorry

theorem strongEquisatisfiability (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L) (hconsistent: Dup.models_imp_dupModels Γ ϕ):
  (∃ struct: L.Dup.Anf.Structure M,
    struct.containsDatatypes ϕ.dupL.anf ∧ struct ⊨ rewrite ϕ Γ) ↔
  (∃ struct: L.Dup.Anf.Structure M,
    struct.containsDatatypes ϕ.dupL.anf ∧ struct ⊨ Γ)
  := sorry

theorem equisatisfiability (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L) (hconsistent: Dup.models_imp_dupModels Γ ϕ):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Dup.Anf.Structure M,
      struct.containsDatatypes ϕ.dupL.anf ∧ struct ⊨ rewrite ϕ Γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Dup.Anf.Structure M,
      struct.containsDatatypes ϕ.dupL.anf ∧ struct ⊨ Γ) :=
  exists_congr fun _ => exists_congr fun _ => strongEquisatisfiability Γ ϕ hconsistent

end R5_A_ConstructorElim
