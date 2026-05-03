import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT

namespace Dup

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Dup.Anf.Theory)
variable (ϕ: (QF_DT.Language G) →ᴸ L)
variable {M: Type w}

def copyLeftToRight (struct: L.Dup.Anf.Structure M): L.Dup.Anf.Structure M := {
  funMap {n} f xs :=
    match n with
    | .zero =>
      match f with
      | .inl (.inl f') => struct.funMap (.inl (.inl f')) xs  -- left copy: unchanged
      | .inl (.inr f') => struct.funMap (.inl (.inl f')) xs  -- right copy: use left
      | .inr t         => struct.funMap ((.inr t : L.Dup.Anf.Functions 0)) xs  -- ANF constant: unchanged
    | .succ _ =>
      match f with
      | .inl (.inl f') => struct.funMap (.inl (.inl f')) xs  -- left copy: unchanged
      | .inl (.inr f') => struct.funMap (.inl (.inl f')) xs  -- right copy: use left
      | .inr f         => by contradiction
  RelMap {_} R xs :=
    match R with
    | .inl (.inl R') => struct.RelMap (.inl (.inl R')) xs  -- left copy: unchanged
    | .inl (.inr R') => struct.RelMap (.inl (.inl R')) xs  -- right copy: use left
    | .inr r         => by contradiction
}

@[simp]
lemma copyLeftToRight_funMap_left (struct: L.Dup.Anf.Structure M)
    {n: ℕ} (f: L.Functions n) (xs: Fin n → M) :
    (copyLeftToRight struct).funMap (.inl (.inl f)) xs = struct.funMap (.inl (.inl f)) xs := by
  cases n <;> rfl

@[simp]
lemma copyLeftToRight_funMap_right (struct: L.Dup.Anf.Structure M)
    {n: ℕ} (f: L.Functions n) (xs: Fin n → M) :
    (copyLeftToRight struct).funMap (.inl (.inr f)) xs = struct.funMap (.inl (.inl f)) xs := by
  cases n <;> rfl

@[simp]
lemma copyLeftToRight_funMap_const (struct: L.Dup.Anf.Structure M)
    (t: L.Dup.GroundTerm) (xs: Fin 0 → M) :
    (copyLeftToRight struct).funMap ((.inr t : L.Dup.Anf.Functions 0)) xs =
    struct.funMap ((.inr t : L.Dup.Anf.Functions 0)) xs := rfl

@[simp]
lemma copyLeftToRight_relMap_left (struct: L.Dup.Anf.Structure M)
    {n: ℕ} (R: L.Relations n) (xs: Fin n → M) :
    (copyLeftToRight struct).RelMap (.inl (.inl R)) xs = struct.RelMap (.inl (.inl R)) xs := rfl

@[simp]
lemma copyLeftToRight_relMap_right (struct: L.Dup.Anf.Structure M)
    {n: ℕ} (R: L.Relations n) (xs: Fin n → M) :
    (copyLeftToRight struct).RelMap (.inl (.inr R)) xs = struct.RelMap (.inl (.inl R)) xs := rfl

def models_imp_dupModels :=
  (∀ (M: Type w) (struct: L.Dup.Anf.Structure M),
    (struct.containsDatatypes ϕ.dupL.anf ∧ struct ⊨ Γ) →
    copyLeftToRight struct ⊨ Γ)

lemma copyLeftToRight_idempotent (struct: L.Dup.Anf.Structure M) :
    copyLeftToRight (copyLeftToRight struct) = copyLeftToRight struct := by
  ext n f xs <;> cases n <;> rfl
end Dup
