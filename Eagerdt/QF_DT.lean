import Eagerdt.Basic

namespace FirstOrder.Language

-- TODO: Add the ability to define more than one datatype. Current implementation supports only one big sum type, where every function is a constructor for that sum type.

def TermModel (G: FirstOrder.Language): G.Structure (G.GroundTerm) := {
  funMap f ts := .func f ts
  RelMap _ _ := False  -- L should be algebraic (relations are irrelevant)
}
end FirstOrder.Language

namespace QF_DT

def Selector (G: FirstOrder.Language) :=
  Σ l: ℕ, G.Functions l × Fin l

def Tester (G: FirstOrder.Language) :=
  Σ l: ℕ, G.Functions l

def Language (G: FirstOrder.Language): FirstOrder.Language := G.sum {
  Functions
    | 1 => Selector G
    | _ => PEmpty
  Relations
    | 1 => Tester G
    | _ => PEmpty
  }

def Structure (G: FirstOrder.Language): (Language G).Structure G.GroundTerm :=
  {
    funMap {l} f ts :=
      match f with
      | .inl f => G.TermModel.funMap f ts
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

def containsDatatypes {G: FirstOrder.Language} {L: FirstOrder.Language} {M: Type w} (ϕ : (QF_DT.Language G) →ᴸ L) (S: L.Structure M) :=
  Nonempty ((QF_DT.Structure G) ↪[QF_DT.Language G] @FirstOrder.Language.LHom.reduct _ L ϕ _ S)

end FirstOrder.Language.Structure
