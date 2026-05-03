import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT

namespace Dup

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Anf.Dup.Theory)
variable (ϕ: (QF_DT.Language G) →ᴸ L)
variable {M: Type w}

def copyLeftToRight (struct: L.Anf.Dup.Structure M): L.Anf.Dup.Structure M := {
  funMap {_} f xs :=
    match f with
    | .inl f' => struct.funMap (.inl f') xs  -- left copy: unchanged
    | .inr f' => struct.funMap (.inl f') xs  -- right copy: use left
  RelMap {_} R xs :=
    match R with
    | .inl R' => struct.RelMap (.inl R') xs  -- left copy: unchanged
    | .inr R' => struct.RelMap (.inl R') xs  -- right copy: use left
}

@[simp]
lemma copyLeftToRight_funMap_left (struct: L.Anf.Dup.Structure M)
    {n: ℕ} (f: L.Anf.Functions n) (xs: Fin n → M) :
    (copyLeftToRight struct).funMap (.inl f) xs = struct.funMap (.inl f) xs := rfl

@[simp]
lemma copyLeftToRight_funMap_right (struct: L.Anf.Dup.Structure M)
    {n: ℕ} (f: L.Anf.Functions n) (xs: Fin n → M) :
    (copyLeftToRight struct).funMap (.inr f) xs = struct.funMap (.inl f) xs := rfl

@[simp]
lemma copyLeftToRight_funMap_left_const (struct: L.Anf.Dup.Structure M)
    (t: L.GroundTerm) (xs: Fin 0 → M) :
    (copyLeftToRight struct).funMap (.inl (.inr t : L.Anf.Functions 0)) xs =
    struct.funMap (.inl (.inr t : L.Anf.Functions 0)) xs := rfl

@[simp]
lemma copyLeftToRight_funMap_right_const (struct: L.Anf.Dup.Structure M)
    (t: L.GroundTerm) (xs: Fin 0 → M) :
    (copyLeftToRight struct).funMap (.inr (.inr t : L.Anf.Functions 0)) xs =
    struct.funMap (.inl (.inr t : L.Anf.Functions 0)) xs := rfl

@[simp]
lemma copyLeftToRight_relMap_left (struct: L.Anf.Dup.Structure M)
    {n: ℕ} (R: L.Anf.Relations n) (xs: Fin n → M) :
    (copyLeftToRight struct).RelMap (.inl R) xs = struct.RelMap (.inl R) xs := rfl

@[simp]
lemma copyLeftToRight_relMap_right (struct: L.Anf.Dup.Structure M)
    {n: ℕ} (R: L.Anf.Relations n) (xs: Fin n → M) :
    (copyLeftToRight struct).RelMap (.inr R) xs = struct.RelMap (.inl R) xs := rfl

def models_imp (Γ : L.Anf.Dup.Theory) (ϕ : (QF_DT.Language G) →ᴸ L) : Prop :=
  ∀ (M: Type w) (struct: L.Anf.Dup.Structure M),
    (struct.containsDatatypes (ϕ.anf).dupL ∧ struct ⊨ Γ) →
    copyLeftToRight struct ⊨ Γ

lemma copyLeftToRight_idempotent (struct: L.Anf.Dup.Structure M) :
    copyLeftToRight (copyLeftToRight struct) = copyLeftToRight struct := by
  ext n f xs <;> cases f <;> rfl
end Dup
