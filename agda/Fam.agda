{-# OPTIONS --without-K --safe #-}

-- The category of Y-indexed families of objects of B: the "types over Y"
-- when the context Y is a set.

open import Level
open import Categories.Category.Core using (Category)

module Fam {o ℓ e i} (B : Category o ℓ e) (Y : Set i) where

open Category B

Fam : Category (o ⊔ i) (ℓ ⊔ i) (e ⊔ i)
Fam = record
  { Obj       = Y → Obj
  ; _⇒_       = λ H H′ → ∀ y → H y ⇒ H′ y
  ; _≈_       = λ f g → ∀ y → f y ≈ g y
  ; id        = λ _ → id
  ; _∘_       = λ f g y → f y ∘ g y
  ; assoc     = λ _ → assoc
  ; sym-assoc = λ _ → sym-assoc
  ; identityˡ = λ _ → identityˡ
  ; identityʳ = λ _ → identityʳ
  ; identity² = λ _ → identity²
  ; equiv     = record
      { refl  = λ _ → Equiv.refl
      ; sym   = λ p y → Equiv.sym (p y)
      ; trans = λ p q y → Equiv.trans (p y) (q y)
      }
  ; ∘-resp-≈  = λ p q y → ∘-resp-≈ (p y) (q y)
  }
