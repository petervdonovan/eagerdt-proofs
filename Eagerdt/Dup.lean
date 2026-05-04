import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT

open scoped FirstOrder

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

/-- Bundles `containsDatatypes` (the QF_DT embedding exists in the reduct) with
    `Anf.hasIntendedInterpretation` for the left-copy ANF constants.  The left-copy
    L.Anf.Structure is the reduct obtained by keeping only `.inl`-tagged symbols.

    The ANF constant condition (b) is the key ingredient needed by
    `copied_model_rewriteSentence_constructor_iff`: `copyLeftToRight` maps every
    right-copy constant `.inr (.inr t)` to the left-copy `.inl (.inr t)`, so if the
    left-copy constants have the intended interpretation in `struct` then
    `copyLeftToRight struct` satisfies the same ANF equations for both copies. -/
def containsDatatypesAnf (ϕ : (QF_DT.Language G) →ᴸ L) (struct : L.Anf.Dup.Structure M) : Prop :=
  -- (a) The QF_DT embedding exists in the left-copy reduct
  struct.containsDatatypes (ϕ.anf).dupL ∧
  -- (b) Left-copy ANF constants have the intended interpretation: the constant for
  --     ground term `t` evaluates to the realization of `t` in the L-reduct.
  ∀ (t : L.GroundTerm),
    struct.funMap ((.inl (.inr t : L.Anf.Functions 0) : L.Anf.Dup.Functions 0)) default =
      @FirstOrder.Language.Term.realize L M
        { funMap := fun f xs => struct.funMap (.inl (.inl f)) xs
          RelMap := fun R xs => struct.RelMap (.inl (.inl R)) xs }
        Empty default t

/-- Every left-copy ANF constant lands in the image of the QF_DT embedding in the
    `(ϕ.anf).dupL` reduct. This is the well-sortedness side-condition needed when
    transporting constructor/tester/selector semantics back from the reduct to the
    ambient duplicated structure. -/
def anfConstsInImage
    (ϕ : (QF_DT.Language G) →ᴸ L) (struct : L.Anf.Dup.Structure M) : Prop :=
  ∃ e : (QF_DT.Structure G) ↪[QF_DT.Language G] @FirstOrder.Language.LHom.reduct _ L.Anf.Dup ((ϕ.anf).dupL) M struct,
    ∀ t : L.GroundTerm,
      ∃ g : G.GroundTerm,
        e g = struct.funMap (.inl (.inr t) : L.Anf.Dup.Functions 0) default

/-- `containsDatatypesAnf` plus the well-sortedness/image condition for ANF
    constants. This is the invariant the duplicated-language phases actually need:
    the reduct embedding exists, left-copy ANF constants have their intended
    interpretation, and those constants denote elements in the embedding image. -/
def containsDatatypesAnfWellSorted
    (ϕ : (QF_DT.Language G) →ᴸ L) (struct : L.Anf.Dup.Structure M) : Prop :=
  containsDatatypesAnf ϕ struct ∧ anfConstsInImage ϕ struct

lemma containsDatatypesAnf_containsDatatypes {ϕ : (QF_DT.Language G) →ᴸ L}
    {struct : L.Anf.Dup.Structure M} (h : containsDatatypesAnf ϕ struct) :
    struct.containsDatatypes (ϕ.anf).dupL := h.1

lemma anfConstsInImage_containsDatatypes {ϕ : (QF_DT.Language G) →ᴸ L}
    {struct : L.Anf.Dup.Structure M} (h : anfConstsInImage ϕ struct) :
    struct.containsDatatypes (ϕ.anf).dupL :=
  ⟨h.choose⟩

lemma containsDatatypesAnfWellSorted_containsDatatypesAnf
    {ϕ : (QF_DT.Language G) →ᴸ L} {struct : L.Anf.Dup.Structure M}
    (h : containsDatatypesAnfWellSorted ϕ struct) :
    containsDatatypesAnf ϕ struct :=
  h.1

lemma containsDatatypesAnfWellSorted_anfConstsInImage
    {ϕ : (QF_DT.Language G) →ᴸ L} {struct : L.Anf.Dup.Structure M}
    (h : containsDatatypesAnfWellSorted ϕ struct) :
    anfConstsInImage ϕ struct :=
  h.2

def models_imp (Γ : (L.Anf).Dup.Theory) (ϕ : (QF_DT.Language G) →ᴸ L) : Prop :=
  ∀ (M: Type w) (struct: L.Anf.Dup.Structure M),
    (containsDatatypesAnfWellSorted ϕ struct ∧ struct ⊨ Γ) →
    copyLeftToRight struct ⊨ Γ

lemma copyLeftToRight_idempotent (struct: L.Anf.Dup.Structure M) :
    copyLeftToRight (copyLeftToRight struct) = copyLeftToRight struct := by
  ext n f xs <;> cases f <;> rfl
end Dup
