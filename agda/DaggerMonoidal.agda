{-# OPTIONS --without-K --safe #-}

-- Dagger monoidal categories.
--
-- A dagger on a monoidal category: an involutive, identity-on-objects,
-- contravariant functor † that is compatible with the tensor and for which
-- the associator and the unitors are unitary.  Finite-dimensional Hilbert
-- spaces are the motivating example, with † the adjoint.
--
-- Also here: the dagger form of idempotent splitting.  A projection is a
-- self-adjoint idempotent; it dagger-splits if it is  j ∘ j†  for an
-- isometry j.  In Hilbert spaces every projection dagger-splits (take j
-- the inclusion of its image).

open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)

module DaggerMonoidal
  {o ℓ e} {C : Category o ℓ e} (M : Monoidal C)
  where

open import Level using (_⊔_)
open import Categories.Category.Dagger using (HasDagger)

open Category C
open Monoidal M
open import Categories.Category.Monoidal.Reasoning M
open import Categories.Morphism.Reasoning C

record DaggerMonoidal : Set (o ⊔ ℓ ⊔ e) where
  field
    hasDagger : HasDagger C

  open HasDagger hasDagger public

  field
    †-⊗       : ∀ {X Y Z V} {f : X ⇒ Y} {g : Z ⇒ V} → (f ⊗₁ g) † ≈ (f †) ⊗₁ (g †)
    α-unitary : ∀ {X Y Z} → (associator.from {X} {Y} {Z}) † ≈ associator.to
    λ-unitary : ∀ {X} → (unitorˡ.from {X}) † ≈ unitorˡ.to
    ρ-unitary : ∀ {X} → (unitorʳ.from {X}) † ≈ unitorʳ.to

module Derived (D : DaggerMonoidal) where
  open DaggerMonoidal D public

  α⇐-† : ∀ {X Y Z} → (associator.to {X} {Y} {Z}) † ≈ associator.from
  α⇐-† = †-resp-≈ (⟺ α-unitary) ○ †-involutive _

  λ⇐-† : ∀ {X} → (unitorˡ.to {X}) † ≈ unitorˡ.from
  λ⇐-† = †-resp-≈ (⟺ λ-unitary) ○ †-involutive _

  ρ⇐-† : ∀ {X} → (unitorʳ.to {X}) † ≈ unitorʳ.from
  ρ⇐-† = †-resp-≈ (⟺ ρ-unitary) ○ †-involutive _

  †-⊗id : ∀ {X Y Z} {f : X ⇒ Y} → (f ⊗₁ id {Z}) † ≈ (f †) ⊗₁ id
  †-⊗id = †-⊗ ○ (refl⟩⊗⟨ †-identity)

  †-id⊗ : ∀ {X Y Z} {g : X ⇒ Y} → (id {Z} ⊗₁ g) † ≈ id ⊗₁ (g †)
  †-id⊗ = †-⊗ ○ (†-identity ⟩⊗⟨refl)

  †-∘₃ : ∀ {X Y Z V} {a : Z ⇒ V} {b : Y ⇒ Z} {c : X ⇒ Y} →
         (a ∘ b ∘ c) † ≈ c † ∘ b † ∘ a †
  †-∘₃ = †-homomorphism ○ (†-homomorphism ⟩∘⟨refl) ○ assoc

  -- a left inverse of an invertible map is its inverse
  left-inverse-unique : ∀ {X Y} {f : X ⇒ Y} {g h : Y ⇒ X} →
                        h ∘ f ≈ id → f ∘ g ≈ id → h ≈ g
  left-inverse-unique hf fg = introʳ fg ○ pullˡ hf ○ identityˡ

  -- so an isometry with a right inverse is unitary
  isometric-iso⇒unitary : ∀ {X Y} {f : X ⇒ Y} {g : Y ⇒ X} →
                          f † ∘ f ≈ id → f ∘ g ≈ id → f † ≈ g
  isometric-iso⇒unitary = left-inverse-unique

  -- dagger splitting of a projection
  record DaggerSplitting {X : Obj} (E : X ⇒ X) : Set (o ⊔ ℓ ⊔ e) where
    field
      {obj}    : Obj
      incl     : obj ⇒ X
      isometry : incl † ∘ incl ≈ id
      splits   : incl ∘ incl † ≈ E

  ProjectionsSplit : Set (o ⊔ ℓ ⊔ e)
  ProjectionsSplit = ∀ {X} (E : X ⇒ X) → E ∘ E ≈ E → E † ≈ E → DaggerSplitting E
