{-# OPTIONS --without-K --safe #-}

-- The constant-complement theorem for linear optics.
--
-- Setting: a closed monoidal category C in which idempotents split, and a
-- view object A that has the monoidal unit as a retract.  No symmetry,
-- nothing cartesian.
--
-- Theorem.  For an optic  p : S ⇸ A  (Riley, "Categories of Optics"), the
-- following are equivalent:
--
--   (1) p is lawful in Riley's sense (Definition 3.0.2):
--         outside p ≈ id   and   once p = twice p ;
--
--   (2) p is of constant-complement form: there are an object K and
--       mutually inverse maps  l : S ⇒ K ⊗ A ,  r : K ⊗ A ⇒ S  with
--         p = ⟨ l | r ⟩   in the coend.
--
-- (2) ⇒ (1) is Riley's Proposition 3.0.4 and needs no hypotheses.
-- (1) ⇒ (2) is the new direction.  Riley proves it for cartesian lenses
-- (Proposition 4.1.3, assuming pullbacks and a point of A) and remarks
-- that the complement does not seem to follow from the laws in general.
-- Here it follows, for linear lenses, from descent: a lawful optic is a
-- coalgebra for the costate comonad (LinearOptic), and such coalgebras
-- are constant-complement (LinearCostate).
--
-- So for linear lenses with a pointed-and-copointed view, the two
-- candidate definitions of lawfulness discussed at the start of Riley's
-- Section 3 agree.

open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)

module OpticComplement
  {o ℓ e} {C : Category o ℓ e} {M : Monoidal C} (Cl : Closed M)
  (A : Category.Obj C)
  (pt   : Category._⇒_ C (Monoidal.unit M) A)
  (copt : Category._⇒_ C A (Monoidal.unit M))
  (copt∘pt : Category._≈_ C (Category._∘_ C copt pt) (Category.id C))
  where

open import Level using (_⊔_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Categories.Adjoint using (Adjoint)
open import Categories.Functor using (Functor)
import Categories.Morphism as Mor

open Category C
open Closed Cl
open import Categories.Category.Monoidal.Reasoning M
open import Categories.Morphism.Reasoning C

import LinearCostate Cl A pt copt copt∘pt as Thm
import LinearOptic Cl A as Opt
open Opt using (PreOptic; optic; _∼_; ∼-slide; ∼-cong; ∼-sym; ∼-trans; Lawful; Λ)

private
  module Adj = Adjoint (adjoint {A})
  module η = Adj.unit
  module ε = Adj.counit
  module L = Functor (-⊗ A)

------------------------------------------------------------------------
-- Constant-complement form of an optic, and (2) ⇒ (1): Riley's
-- Proposition 3.0.4 transported along the coend relation.  Both live in
-- LinearOptic, since neither needs the point of A.

open Opt using (ConstantComplement; constant-complement⇒lawful) public

------------------------------------------------------------------------
-- (1) ⇒ (2): the constant-complement theorem

module _ (splits : Thm.IdempotentsSplit) where

  lawful⇒constant-complement : ∀ {S} (p : PreOptic S) → Lawful p → ConstantComplement p
  lawful⇒constant-complement {S} p law = record
    { complement = K
    ; l          = ψ
    ; r          = φ
    ; r∘l        = iso.isoʳ
    ; l∘r        = iso.isoˡ
    ; represents = p∼ψφ
    }
    where
      σ : S ⇒ [ A , S ]₀ ⊗₀ A
      σ = Opt.lens p

      -- the lawful optic as a coalgebra of the costate comonad
      X : Thm.LawfulLinearLens
      X = record
        { A        = S
        ; coaction = σ
        ; commute  = Opt.lawful⇒coassoc p law
        ; identity = Opt.lawful⇒counit p law
        }

      -- descent: X ≅ K ⊗ A as coalgebras
      fact = Thm.lawful⇒constant-complement splits X
      K    = proj₁ fact
      module iso = Mor._≅_ (proj₂ fact)

      φ : K ⊗₀ A ⇒ S
      φ = Thm.LensHom.arr iso.from

      ψ : S ⇒ K ⊗₀ A
      ψ = Thm.LensHom.arr iso.to

      -- σ factors through ψ by the curried φ
      σ≈ : σ ≈ Λ φ ⊗₁ id ∘ ψ
      σ≈ = begin
        σ                                        ≈⟨ introʳ iso.isoʳ ⟩
        σ ∘ φ ∘ ψ                                ≈⟨ pullˡ (Thm.LensHom.commute iso.from) ⟩
        (L.F₁ (Functor.F₁ [ A ,-] φ) ∘ L.F₁ (η.η K)) ∘ ψ   ≈˘⟨ L.homomorphism ⟩∘⟨refl ⟩
        Λ φ ⊗₁ id ∘ ψ                            ∎

      p∼ψφ : p ∼ optic ψ φ
      p∼ψφ =
        ∼-trans (Opt.to-canonical p)
        (∼-trans (∼-cong σ≈ Equiv.refl)
        (∼-trans (∼-slide (Λ φ) ψ (ε.η S))
                 (∼-cong Equiv.refl Adj.RLadjunct≈id)))

------------------------------------------------------------------------
-- The theorem, packaged

  lawful⇔constant-complement :
    ∀ {S} (p : PreOptic S) →
    (Lawful p → ConstantComplement p) × (ConstantComplement p → Lawful p)
  lawful⇔constant-complement p =
    lawful⇒constant-complement p , constant-complement⇒lawful
