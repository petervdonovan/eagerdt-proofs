import Mathlib.ModelTheory.Basic
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Semantics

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

-- inductive TermUsesOnly (ϕ : L →ᴸ L'): L'.Term α → Prop
--   | var (a: α): TermUsesOnly ϕ (.var a)
--   | func {n: ℕ} (f: L.Functions n) (ts': Fin n → L'.Term α): TermUsesOnly ϕ (.func (ϕ.onFunction f) ts')

-- inductive FormulaUsesOnly (ϕ : L →ᴸ L'): {n: ℕ} → L'.BoundedFormula α n → Prop
--   | falsum: FormulaUsesOnly ϕ .falsum
--   | equal {n: ℕ} {t₁ t₂ : L'.Term (α ⊕ Fin n)}
--     (h₁ : TermUsesOnly ϕ t₁)
--     (h₂ : TermUsesOnly ϕ t₂):
--     FormulaUsesOnly ϕ (.equal t₁ t₂)
--   | rel {n : ℕ} (R : L'.Relations n) {ts : Fin n → L'.Term _}
--     (hv : ∀ i, TermUsesOnly ϕ (ts i)) :
--     FormulaUsesOnly ϕ (.rel R ts)
--   | imp {n: ℕ} {φ ψ : L'.BoundedFormula α n}
--     (hφ : FormulaUsesOnly ϕ φ)
--     (hψ : FormulaUsesOnly ϕ ψ) :
--     FormulaUsesOnly ϕ (.imp φ ψ)
--   | all {n: ℕ} {φ : L'.BoundedFormula α (n + 1)}
--     (hφ : FormulaUsesOnly ϕ φ) :
--     FormulaUsesOnly ϕ (.all φ)

-- def restrict_term: L'.Term α → L.Term α
--   | .var a => .var a
--   | .func f ts => .

-- def restrict_formula: L'.BoundedFormula α n → L.BoundedFormula α n
--   | .falsum => .falsum
--   | .equal t₁ t₂ => .equal (restrict_term t₁) (restrict_term t₂)
--   | .rel R ts => .falsum
--   | .imp φ₁ φ₂ => .falsum
--   | .all φ' => .falsum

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
  (M : Type*)
  [struc': L'.Structure M]:
  letI : L.Structure M := ϕ.reduct M
  M ⊨ ϕ.onBoundedFormula γ ↔ M ⊨ γ := by
  letI : L.Structure M := ϕ.reduct M
  rw [Sentence.Realize, Sentence.Realize, Formula.Realize, Formula.Realize]
  have eq := reduct_formula_realize ϕ γ M default default
  rw [←eq]

noncomputable def expandAlong
  (ϕ : L →ᴸ L')
  (_: FirstOrder.Language.LHom.Injective ϕ)
  (M : Type*)
  [hinhabited: Inhabited M]
  [S : L.Structure M]: L'.Structure M := by
    refine {funMap := ?_, RelMap := ?_}
    . intro n f'
      by_cases h : ∃ f : L.Functions n, ϕ.onFunction f = f'
      · let f : L.Functions n := Classical.choose h
        exact Structure.funMap f
      · exact fun _ => hinhabited.default
    . intro n r'
      by_cases h : ∃ r : L.Relations n, ϕ.onRelation r = r'
      · let r : L.Relations n := Classical.choose h
        exact Structure.RelMap r
      · exact fun _ => False

theorem reduct_expandAlong
    (hinjective: FirstOrder.Language.LHom.Injective ϕ)
    (M : Type*)
    [hinhabited: Inhabited M]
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


theorem equisatisfiability
  (ϕ : L →ᴸ L')
  (hinjective: FirstOrder.Language.LHom.Injective ϕ)
  (γ: L.Sentence):
  (∃ (M: Type u) (_: Inhabited M), ∃ _struct': L'.Structure M, M ⊨ ϕ.onBoundedFormula γ) ↔ (∃ (M: Type u) (_: Inhabited M), ∃ _struct: L.Structure M, M ⊨ γ) := by
  constructor
  . intro hexists_m
    rcases hexists_m with ⟨M, hinhabited, struct', sat⟩
    refine ⟨M, hinhabited, ϕ.reduct M, ?_⟩
    exact (same_carrier_satisfiability ϕ γ M).mp sat
  . intro hexists_m
    rcases hexists_m with ⟨M, hinhabited, struct, sat⟩
    let struct': L'.Structure M := expandAlong ϕ hinjective M
    refine ⟨M, hinhabited, struct', ?_⟩
    have hreduct: ϕ.reduct M = struct := reduct_expandAlong ϕ hinjective M
    simp [←hreduct] at sat
    exact (same_carrier_satisfiability ϕ γ M).mpr sat

end Reduct
