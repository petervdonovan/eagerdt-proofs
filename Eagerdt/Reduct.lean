import Mathlib.ModelTheory.Basic
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Semantics
import Eagerdt.Basic

namespace Reduct

variable {L: FirstOrder.Language}
variable {α: Type u}
variable {β: Type v}
variable {n: ℕ}
variable (t s: L.Term α)
variable (φ ψ: L.Formula α)
variable (Γ: L.Theory)

variable {L L': FirstOrder.Language}

open FirstOrder.Language

variable (ϕ : L →ᴸ L')

theorem reduct_term_realize
  (t: L.Term α)
  (M: Type*)
  [struc': L'.Structure M]
  (v: α → M):
  letI : L.Structure M := ϕ.reduct M
  (ϕ.onTerm t).realize v = t.realize v :=
  letI : L.Structure M := ϕ.reduct M
  by simp_all only [LHom.realize_onTerm, this]


theorem reduct_formula_realize
  (φ: L.BoundedFormula α n)
  (M : Type*)
  [struc': L'.Structure M]
  (v : α → M)
  (xs : Fin n → M):
  letI : L.Structure M := ϕ.reduct M
  φ.Realize v xs = (ϕ.onBoundedFormula φ).Realize v xs :=
  letI : L.Structure M := ϕ.reduct M
  by simp_all only [LHom.realize_onBoundedFormula, this]

theorem same_carrier_satisfiability
  (γ: L.Sentence)
  [struc': L'.Structure M]:
  (struc' ⊨ ϕ.onBoundedFormula γ) ↔ (ϕ.reduct M) ⊨ γ := by
  letI : L.Structure M := ϕ.reduct M
  rw [Sentence.Realize, Sentence.Realize, Formula.Realize, Formula.Realize]
  have eq := reduct_formula_realize ϕ γ M default default
  rw [←eq]

noncomputable def expandAlong
  (ϕ : L →ᴸ L')
  (_: FirstOrder.Language.LHom.Injective ϕ)
  (M : Type*)
  [hinhabited: Nonempty M]
  [S : L.Structure M]: L'.Structure M := by
    refine {funMap := ?_, RelMap := ?_}
    . intro n f'
      by_cases h : ∃ f : L.Functions n, ϕ.onFunction f = f'
      · let f : L.Functions n := Classical.choose h
        exact Structure.funMap f
      · exact fun _ => Classical.arbitrary _
    . intro n r'
      by_cases h : ∃ r : L.Relations n, ϕ.onRelation r = r'
      · let r : L.Relations n := Classical.choose h
        exact Structure.RelMap r
      · exact fun _ => False

theorem reduct_expandAlong
    (hinjective: FirstOrder.Language.LHom.Injective ϕ)
    (M : Type*)
    [hinhabited: Nonempty M]
    [S : L.Structure M] :
    letI : L'.Structure M := (expandAlong ϕ hinjective M)
    ϕ.reduct M = S := by
  letI : L'.Structure M := (expandAlong ϕ hinjective M)
  ext n f xs
  · unfold Structure.funMap
    change (expandAlong ϕ hinjective M).funMap (ϕ.onFunction f) xs = S.funMap f xs
    dsimp [expandAlong]
    have h : ∃ g : L.Functions n, ϕ.onFunction g = ϕ.onFunction f := ⟨f, rfl⟩
    simp [h]
    have hchoose : Classical.choose h = f := by
      apply hinjective.onFunction
      exact Classical.choose_spec h
    simp [hchoose]
  · change (expandAlong ϕ hinjective M).RelMap (ϕ.onRelation f) xs ↔ S.RelMap f xs
    dsimp [expandAlong]
    have h : ∃ Q : L.Relations n, ϕ.onRelation Q = ϕ.onRelation f := ⟨f, rfl⟩
    simp [h]
    have hchoose : Classical.choose h = f := by
      apply hinjective.onRelation
      exact Classical.choose_spec h
    simp [hchoose]

theorem strongEquisatisfiabilitySentence
  (ϕ : L →ᴸ L')
  (hinjective: FirstOrder.Language.LHom.Injective ϕ)
  (γ: L.Sentence):
    (∃ (M: Type u) (_: Nonempty M), ∃ struct': L'.Structure M,
      struct' ⊨ ϕ.onBoundedFormula γ) ↔
    (∃ (M: Type u) (_: Nonempty M), ∃ struct: L.Structure M,
      struct ⊨ γ) := by
  constructor
  . intro hexists_m
    rcases hexists_m with ⟨M, hinhabited, struct', sat⟩
    refine ⟨M, hinhabited, ϕ.reduct M, ?_⟩
    exact (same_carrier_satisfiability ϕ γ).mp sat
  . intro hexists_m
    rcases hexists_m with ⟨M, hinhabited, struct, sat⟩
    let struct': L'.Structure M := expandAlong ϕ hinjective M
    refine ⟨M, hinhabited, struct', ?_⟩
    have hreduct: ϕ.reduct M = struct := reduct_expandAlong ϕ hinjective M
    simp [←hreduct] at sat
    exact (same_carrier_satisfiability ϕ γ).mpr sat

theorem strongEquisatisfiability
  (ϕ : L →ᴸ L')
  (hinjective: FirstOrder.Language.LHom.Injective ϕ)
  (Γ: L.Theory):
    (∃ (M: Type u) (_: Nonempty M), ∃ struct': L'.Structure M,
      struct' ⊨ ϕ.onTheory Γ) ↔
    (∃ (M: Type u) (_: Nonempty M), ∃ struct: L.Structure M,
      struct ⊨ Γ) := by
  constructor
  . intro hexists_m
    rcases hexists_m with ⟨M, hinhabited, struct', sat⟩
    refine ⟨M, hinhabited, ϕ.reduct M, ?_⟩
    rw [@FirstOrder.Language.Theory.model_iff]
    rw [@FirstOrder.Language.Theory.model_iff] at sat
    intro γ hγ
    have sat': struct' ⊨ ϕ.onBoundedFormula γ := by aesop
    exact (same_carrier_satisfiability ϕ γ).mp sat'
  . intro hexists_m
    rcases hexists_m with ⟨M, hinhabited, struct, sat⟩
    let struct': L'.Structure M := expandAlong ϕ hinjective M
    refine ⟨M, hinhabited, struct', ?_⟩
    have hreduct: ϕ.reduct M = struct := reduct_expandAlong ϕ hinjective M
    simp [←hreduct] at sat
    rw [@FirstOrder.Language.Theory.model_iff]
    intro γ' hγ'
    have sat': ∃ (γ: L.Sentence), (ϕ.reduct M ⊨ γ) ∧ (ϕ.onBoundedFormula γ = γ') := by aesop
    exact sat'.elim (λ γ hγ ↦
      by
        rw [←hγ.right]
        exact (@same_carrier_satisfiability L L' ϕ _ γ).mpr hγ.left)

end Reduct
