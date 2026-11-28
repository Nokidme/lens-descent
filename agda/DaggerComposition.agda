{-# OPTIONS --without-K --safe #-}

-- Unitary observers compose, and unitary transport.
--
--   * If p : S ⇸ A and q : A ⇸ B have unitary constant complements, so
--     does q ⊚ p, with complement the tensor of the two (compose-unitary).
--     Together with DaggerOptic.unitary-optic (a unitary S ≅ A is such an
--     optic), the lawful self-adjoint optics form a subcategory of Optics
--     containing the unitaries.
--
--   * Hence a lawful self-adjoint observer transported along a unitary
--     change of its state is again a lawful self-adjoint observer, and its
--     subsystem decomposition is carried along unitarily
--     (transport-unitary-observer).  This is the gauge-observer statement:
--     the gauge transformation acts by the unitary, the observer keeps
--     reading a tensor factor.
--
--   * Transport itself: for a dependent linear type H : J → C, transport
--     along an invertible path that is an isometry is unitary, and its
--     adjoint is transport along the inverse path (isometric-transport).
--     This is the last step of the unitarity derivation in Section 8.8 of
--     the book: preservation of the inner product gives an isometry,
--     invertibility of paths makes it unitary.

open import Categories.Category using (Category; _[_,_]; _[_≈_]; _[_∘_])
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)
open import Categories.Functor using (Functor)
import DaggerMonoidal as DM

module DaggerComposition
  {o ℓ e} {C : Category o ℓ e} {M : Monoidal C} (Cl : Closed M)
  (D : DM.DaggerMonoidal M)
  where

open Category C
open Closed Cl
open import Categories.Category.Monoidal.Reasoning M
open import Categories.Morphism.Reasoning C
open DM.Derived M D

import LinearOptic
import DaggerOptic
import OpticComposition Cl as OC

------------------------------------------------------------------------
-- Composition

module _ {A B : Obj} where
  private
    module OA = LinearOptic Cl A
    module OB = LinearOptic Cl B
    module DA = DaggerOptic Cl D A
    module DB = DaggerOptic Cl D B

  compose-unitary : ∀ {S} {p : OA.PreOptic S} {q : OB.PreOptic A} →
                    DA.UnitaryComplement p → DB.UnitaryComplement q →
                    DB.UnitaryComplement (q OC.⊚ p)
  compose-unitary ucp ucq = record
    { complement = P.complement ⊗₀ Q.complement
    ; u          = U
    ; u†u        = (U†≈ ⟩∘⟨refl) ○ cc.r∘l
    ; uu†        = (refl⟩∘⟨ U†≈) ○ cc.l∘r
    ; represents = OB.∼-trans cc.represents (OB.∼-cong Equiv.refl (⟺ U†≈))
    }
    where
      module P = DA.UnitaryComplement ucp
      module Q = DB.UnitaryComplement ucq
      module cc = OB.ConstantComplement
                    (OC.compose-cc (DA.unitary⇒cc ucp) (DB.unitary⇒cc ucq))

      U : _ ⇒ (P.complement ⊗₀ Q.complement) ⊗₀ B
      U = associator.to ∘ id ⊗₁ Q.u ∘ P.u

      U†≈ : U † ≈ P.u † ∘ id ⊗₁ (Q.u †) ∘ associator.from
      U†≈ = †-∘₃ ○ (refl⟩∘⟨ (†-id⊗ ⟩∘⟨ α⇐-†))

------------------------------------------------------------------------
-- Transporting an observer along a unitary

module _ {A B S : Obj} (w : S ⇒ A) (w†w : w † ∘ w ≈ id) (ww† : w ∘ w † ≈ id) where
  private
    module OA = LinearOptic Cl A
    module OB = LinearOptic Cl B
    module DA = DaggerOptic Cl D A
    module DB = DaggerOptic Cl D B

  -- the observer q of A, seen from the unitarily equivalent state S
  along : OB.PreOptic A → OB.PreOptic S
  along q = q OC.⊚ OA.optic (unitorˡ.to ∘ w) (w † ∘ unitorˡ.from)

  transport-unitary-observer : ∀ {q : OB.PreOptic A} →
    DB.UnitaryComplement q → DB.UnitaryComplement (along q)
  transport-unitary-observer ucq =
    compose-unitary (DA.unitary-optic w w†w ww†) ucq

------------------------------------------------------------------------
-- Isometric transport along an invertible path is unitary

module _ {o′ ℓ′ e′} {J : Category o′ ℓ′ e′} (H : Functor J C) where
  private
    module J = Category J
    module H = Functor H

  isometric-transport :
    ∀ {j j′} (a : J [ j , j′ ]) (b : J [ j′ , j ]) →
    J [ J [ a ∘ b ] ≈ J.id ] →
    H.F₁ a † ∘ H.F₁ a ≈ id →
    H.F₁ a † ≈ H.F₁ b
  isometric-transport a b ab iso =
    isometric-iso⇒unitary iso (⟺ H.homomorphism ○ H.F-resp-≈ ab ○ H.identity)
