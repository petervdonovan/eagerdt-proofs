import Eagerdt.Basic

namespace FirstOrder.Language
def TermModel (L: FirstOrder.Language): L.Structure (L.GroundTerm) := {
  funMap f ts := .func f ts
  RelMap _ _ := False  -- L should be algebraic (relations are irrelevant)
}
end FirstOrder.Language

namespace QF_DT

def Selector (L: FirstOrder.Language) :=
  Σ l: ℕ, L.Functions l × Fin l

def Tester (L: FirstOrder.Language) :=
  Σ l: ℕ, L.Functions l

def Language (L: FirstOrder.Language): FirstOrder.Language := L.sum {
  Functions
    | 1 => Selector L
    | _ => PEmpty
  Relations
    | 1 => Tester L
    | _ => PEmpty
  }

def Structure (L: FirstOrder.Language): (Language L).Structure L.GroundTerm :=
  {
    funMap {l} f ts :=
      match f with
      | .inl f => L.TermModel.funMap f ts
      | .inr f =>
      if h: l = 1 then
        by simp [h] at f; simp [h] at ts; cases f with
        | mk l fk => cases ts 0 with
          | var nope => contradiction
          | @func l' f' ts' => exact if h: l' = l then by simp [h] at ts'; exact ts' fk.2 else ts 0
      else
        by simp only at f; contradiction
    RelMap {l} R ts := match R with
      | .inl R => False
      | .inr R =>
      if h: l = 1 then
        by simp [h] at R; simp [h] at ts; cases ts 0 with
        | var nope => contradiction
        | @func l' f _ => exact if h: l' = R.1 then by simp [h] at f; exact f = R.2 else False
      else
        by simp only at R; contradiction
  }

end QF_DT

namespace FirstOrder.Language.Structure

def containsDatatypesLanguage {L: FirstOrder.Language} {L': FirstOrder.Language} {M: Type w} (ϕ : (QF_DT.Language L) →ᴸ L') (S: L'.Structure M) :=
  Nonempty ((QF_DT.Structure L) ↪[QF_DT.Language L] @FirstOrder.Language.LHom.reduct _ L' ϕ _ S)

end FirstOrder.Language.Structure
