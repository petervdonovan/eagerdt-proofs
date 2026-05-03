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

@[simp]
lemma copyLeftToRight_funMap_dupR
  (struct : L.Dup.Anf.Structure M)
  {n : ℕ} (f : (QF_DT.Language G).Functions n) (xs : Fin n → M) :
  (Dup.copyLeftToRight struct).funMap (ϕ.dupR.anf.onFunction f) xs =
    struct.funMap (ϕ.dupL.anf.onFunction f) xs := by
  simpa [FirstOrder.Language.LHom.dupR, FirstOrder.Language.LHom.dupL,
    FirstOrder.Language.LHom.anf] using
    (Dup.copyLeftToRight_funMap_right
      (struct := struct) (f := ϕ.onFunction f) (xs := xs))

@[simp]
lemma copyLeftToRight_relMap_dupR
  (struct : L.Dup.Anf.Structure M)
  {n : ℕ} (R : (QF_DT.Language G).Relations n) (xs : Fin n → M) :
  (Dup.copyLeftToRight struct).RelMap (ϕ.dupR.anf.onRelation R) xs =
    struct.RelMap (ϕ.dupL.anf.onRelation R) xs := by
  simpa [FirstOrder.Language.LHom.dupR, FirstOrder.Language.LHom.dupL,
    FirstOrder.Language.LHom.anf] using
    (Dup.copyLeftToRight_relMap_right
      (struct := struct) (R := ϕ.onRelation R) (xs := xs))

lemma copyLeftToRight_containsDatatypes
  (struct : L.Dup.Anf.Structure M)
  (hleft : struct.containsDatatypes ϕ.dupL.anf) :
  (Dup.copyLeftToRight struct).containsDatatypes ϕ.dupL.anf := by
  classical
  have hreduct :
      @FirstOrder.Language.LHom.reduct (QF_DT.Language G) L.Dup.Anf
        (ϕ.dupL.anf) M (Dup.copyLeftToRight struct) =
      @FirstOrder.Language.LHom.reduct (QF_DT.Language G) L.Dup.Anf
        (ϕ.dupL.anf) M struct := by
    ext n f xs <;>
      cases n <;>
      simp [FirstOrder.Language.LHom.reduct, FirstOrder.Language.LHom.dupL,
        FirstOrder.Language.LHom.anf, Dup.copyLeftToRight]
  rcases hleft with ⟨emb⟩
  exact ⟨by simpa [hreduct] using emb⟩

@[simp]
lemma copyLeftToRight_realize_dupR
  (struct : L.Dup.Anf.Structure M)
  {n : ℕ} (f : (QF_DT.Language G).Functions n)
  (ts : Fin n → L.Dup.Anf.Term (Empty ⊕ Fin 0)) :
  FirstOrder.Language.Structure.realize (struct := Dup.copyLeftToRight struct)
      (v := default) (.func (ϕ.dupR.anf.onFunction f) ts) =
    FirstOrder.Language.Structure.realize (struct := Dup.copyLeftToRight struct)
      (v := default) (.func (ϕ.dupL.anf.onFunction f) ts) := by
  unfold FirstOrder.Language.Structure.realize
  simp [FirstOrder.Language.Term.realize, FirstOrder.Language.LHom.dupL,
    FirstOrder.Language.LHom.dupR, FirstOrder.Language.LHom.anf]
  have hright := Dup.copyLeftToRight_funMap_right (struct := struct)
    (f := ϕ.onFunction f)
    (xs := fun i =>
      @FirstOrder.Language.Term.realize L.Dup.Anf M (Dup.copyLeftToRight struct)
        (Empty ⊕ Fin 0) default (ts i))
  have hleft := Dup.copyLeftToRight_funMap_left (struct := struct)
    (f := ϕ.onFunction f)
    (xs := fun i =>
      @FirstOrder.Language.Term.realize L.Dup.Anf M (Dup.copyLeftToRight struct)
        (Empty ⊕ Fin 0) default (ts i))
  exact hright.trans hleft.symm

@[simp]
lemma copyLeftToRight_models_dupR_eq
  (struct : L.Dup.Anf.Structure M)
  (const : L.Dup.Anf.Term (Empty ⊕ Fin 0))
  {n : ℕ} (f : (QF_DT.Language G).Functions n)
  (ts : Fin n → L.Dup.Anf.Term (Empty ⊕ Fin 0)) :
  (Dup.copyLeftToRight struct ⊨ .equal const (.func (ϕ.dupR.anf.onFunction f) ts)) ↔
    Dup.copyLeftToRight struct ⊨ .equal const (.func (ϕ.dupL.anf.onFunction f) ts) := by
  classical
  cases n <;>
    simp [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.Realize, FirstOrder.Language.Term.realize,
      FirstOrder.Language.LHom.dupL, FirstOrder.Language.LHom.dupR,
      FirstOrder.Language.LHom.anf, Dup.copyLeftToRight, Anf.Empty0Vars]

theorem copied_model_rewriteSentence_constructor_iff
  (struct : L.Dup.Anf.Structure M)
  (hleft : struct.containsDatatypes ϕ.dupL.anf)
  {l : Nat}
  (const : L.Dup.Anf.Term (Empty ⊕ Fin 0))
  (f : L.Functions l)
  (ts : Fin l → L.Dup.Anf.Term (Empty ⊕ Fin 0))
  (f' : G.Functions l)
  (hpre : constructorPreimage? ϕ f = some f') :
  (Dup.copyLeftToRight struct ⊨
    rewriteSentence ϕ (.equal const (.func (.inl (.inl f)) ts))) ↔
    Dup.copyLeftToRight struct ⊨ .equal const (.func (.inl (.inl f)) ts) := by
  classical
  -- main constructor-case semantic equivalence
  -- TODO: use tester/constructor/selector helper lemmas under hleft
  constructor
  · intro hsat
    -- TODO: extract tester/selector clauses from hsat
    -- TODO: use hleft to relate tester/selector semantics to the constructor equation
    simp [rewriteSentence, hpre] at hsat
    have ⟨ ⟨htester, hconstructor⟩, hselectors ⟩ := hsat
    simp [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.Realize] at hconstructor
    conv at hselectors =>
      enter [k]; simp [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.Realize]
    simp [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.Realize, QF_DT.embedTester] at htester
    sorry
  · intro hsat
    -- TODO: show the rewritten theory fragment from the constructor equation
    simp [rewriteSentence, hpre]
    refine ⟨ ⟨?_, ?_ ⟩, ?_ ⟩
    . sorry
    . sorry
    . sorry

theorem copied_model_rewriteSentence_iff
  (struct : L.Dup.Anf.Structure M)
  (hleft : struct.containsDatatypes ϕ.dupL.anf)
  (γ : L.Dup.Anf.Sentence) :
  (Dup.copyLeftToRight struct ⊨ rewriteSentence ϕ γ) ↔
    Dup.copyLeftToRight struct ⊨ γ := by
  classical
  cases γ with
  | falsum =>
    simp [rewriteSentence]
  | rel R ts =>
    simp [rewriteSentence]
  | imp φ ψ =>
    simp [rewriteSentence]
  | all φ =>
    simp [rewriteSentence]
  | equal const t =>
    cases t with
    | var v =>
        simp [rewriteSentence]
    | func f ts =>
        cases f with
        | inl f =>
            cases f with
            | inl f =>
                cases hpre : constructorPreimage? ϕ f with
                | some f' =>
                    exact copied_model_rewriteSentence_constructor_iff
                      (ϕ := ϕ) (struct := struct) (hleft := hleft)
                      (const := const) (f := f) (ts := ts) (f' := f') hpre
                | none =>
                    simp [rewriteSentence, hpre]
            | inr f =>
                simp [rewriteSentence]
        | inr f =>
            simp [rewriteSentence]

theorem copied_model_rewrite_iff
  (struct : L.Dup.Anf.Structure M)
  (hleft : struct.containsDatatypes ϕ.dupL.anf) :
  (Dup.copyLeftToRight struct ⊨ rewrite ϕ Γ) ↔ Dup.copyLeftToRight struct ⊨ Γ := by
  classical
  letI : L.Dup.Anf.Structure M := Dup.copyLeftToRight struct
  constructor
  · intro h
    have h' :=
      (FirstOrder.Language.Theory.model_iff (T := rewrite ϕ Γ)).1 (by simpa using h)
    refine (FirstOrder.Language.Theory.model_iff (T := Γ)).2 ?_
    intro γ hγ
    have hrewrite : Dup.copyLeftToRight struct ⊨ rewriteSentence ϕ γ := by
      refine (FirstOrder.Language.Theory.model_iff (T := rewriteSentence ϕ γ)).2 ?_
      intro γ' hγ'
      exact h' _ (Set.mem_iUnion₂.mpr ⟨γ, hγ, hγ'⟩)
    exact (copied_model_rewriteSentence_iff (ϕ := ϕ)
      (struct := struct) (hleft := hleft) γ).1 hrewrite
  · intro h
    have h' :=
      (FirstOrder.Language.Theory.model_iff (T := Γ)).1 (by simpa using h)
    refine (FirstOrder.Language.Theory.model_iff (T := rewrite ϕ Γ)).2 ?_
    intro γ hγ
    rcases (by simpa [rewrite] using hγ) with ⟨γ0, hγ0, hγ'⟩
    have hrewrite : Dup.copyLeftToRight struct ⊨ rewriteSentence ϕ γ0 :=
      (copied_model_rewriteSentence_iff (ϕ := ϕ)
        (struct := struct) (hleft := hleft) γ0).2 (h' γ0 hγ0)
    exact (FirstOrder.Language.Theory.model_iff (T := rewriteSentence ϕ γ0)).1 hrewrite _ hγ'

theorem preserves_consistentLhs_imp_consistentRhs (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
  Dup.models_imp_dupModels Γ ϕ → Dup.models_imp_dupModels (rewrite ϕ Γ) ϕ := by
  intro hconsistent M struct h
  rcases h with ⟨hleft, hsat⟩
  -- Goal: copyLeftToRight struct ⊨ rewrite ϕ Γ
  -- Strategy: use copied_model_rewrite_iff and hconsistent, plus idempotence.
  have hcopyΓ : Dup.copyLeftToRight struct ⊨ Γ := by
    -- TODO: derive a Γ-model for copyLeftToRight struct from hsat
    sorry
  have hcopycopyΓ : Dup.copyLeftToRight (Dup.copyLeftToRight struct) ⊨ Γ := by
    -- TODO: apply the invariant to copyLeftToRight struct
    sorry
  have hcopyΓ' : Dup.copyLeftToRight struct ⊨ Γ := by
    simpa [Dup.copyLeftToRight_idempotent] using hcopycopyΓ
  have hrew := copied_model_rewrite_iff (Γ := Γ) (ϕ := ϕ)
    (struct := struct) (hleft := hleft)
  exact hrew.2 hcopyΓ'

theorem strongEquisatisfiability (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L) (hconsistent: Dup.models_imp_dupModels.{w} Γ ϕ):
  (∃ struct: L.Dup.Anf.Structure M,
    struct.containsDatatypes ϕ.dupL.anf ∧ struct ⊨ rewrite ϕ Γ) ↔
  (∃ struct: L.Dup.Anf.Structure M,
    struct.containsDatatypes ϕ.dupL.anf ∧ struct ⊨ Γ)
  := by
  have hconsistent' : Dup.models_imp_dupModels Γ ϕ := by
    intro M struct h
    exact hconsistent (M := M) (struct := struct) h
  constructor
  · rintro ⟨struct, hleft, hsat⟩
    have hconsistent' : Dup.models_imp_dupModels (rewrite ϕ Γ) ϕ :=
      preserves_consistentLhs_imp_consistentRhs (Γ := Γ) (ϕ := ϕ) hconsistent
    have hcopyrewrite : Dup.copyLeftToRight struct ⊨ rewrite ϕ Γ :=
      hconsistent' _ _ ⟨hleft, hsat⟩
    have hcopyΓ : Dup.copyLeftToRight struct ⊨ Γ :=
      (copied_model_rewrite_iff (Γ := Γ) (ϕ := ϕ)
        (struct := struct) (hleft := hleft)).1 hcopyrewrite
    exact ⟨Dup.copyLeftToRight struct,
      copyLeftToRight_containsDatatypes (ϕ := ϕ) (struct := struct) hleft,
      hcopyΓ⟩
  · rintro ⟨struct, hleft, hsat⟩
    have hcopyΓ : Dup.copyLeftToRight struct ⊨ Γ :=
      hconsistent' _ _ ⟨hleft, hsat⟩
    have hcopyrewrite : Dup.copyLeftToRight struct ⊨ rewrite ϕ Γ :=
      (copied_model_rewrite_iff (Γ := Γ) (ϕ := ϕ)
        (struct := struct) (hleft := hleft)).2 hcopyΓ
    exact ⟨Dup.copyLeftToRight struct,
      copyLeftToRight_containsDatatypes (ϕ := ϕ) (struct := struct) hleft,
      hcopyrewrite⟩

theorem equisatisfiability (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L) (hconsistent: Dup.models_imp_dupModels.{w} Γ ϕ):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Dup.Anf.Structure M,
      struct.containsDatatypes ϕ.dupL.anf ∧ struct ⊨ rewrite ϕ Γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Dup.Anf.Structure M,
      struct.containsDatatypes ϕ.dupL.anf ∧ struct ⊨ Γ) :=
  exists_congr fun _ => exists_congr fun _ => strongEquisatisfiability Γ ϕ hconsistent

end R5_A_ConstructorElim
