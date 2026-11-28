{-# OPTIONS --without-K --safe #-}

-- Families over a set inherit closed monoidal structure, fibrewise.
--
-- If B is closed monoidal, so is the category Fam B Y of Y-indexed
-- families, with tensor, unit and internal hom computed in each fibre.
-- Idempotents split in Fam B Y as soon as they split in B.
--
-- This is what makes the relative lens–modality theorem applicable to a
-- map of sets f : X → Y: the linear types over Y form a closed monoidal
-- category.

open import Level
open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)

module FamClosed
  {o ℓ e i} {B : Category o ℓ e} {M : Monoidal B} (Cl : Closed M) (Y : Set i)
  where

open import Data.Product using (_,_)
open import Categories.Adjoint using (Adjoint)
open import Categories.Adjoint.Mate using (Mate)
open import Categories.NaturalTransformation using (ntHelper)
import Categories.Morphism.Idempotent as Idem

open import Fam B Y using (Fam)

private
  module B  = Category B
  module Cl = Closed Cl

------------------------------------------------------------------------
-- Fibrewise monoidal structure

monoidal : Monoidal Fam
monoidal = record
  { ⊗  = record
      { F₀           = λ { (H , H′) y → H y Cl.⊗₀ H′ y }
      ; F₁           = λ { (f , g) y → f y Cl.⊗₁ g y }
      ; identity     = λ _ → Cl.⊗.identity
      ; homomorphism = λ _ → Cl.⊗.homomorphism
      ; F-resp-≈     = λ { (p , q) y → Cl.⊗.F-resp-≈ (p y , q y) }
      }
  ; unit = λ _ → Cl.unit
  ; unitorˡ = record
      { from = λ _ → Cl.unitorˡ.from
      ; to   = λ _ → Cl.unitorˡ.to
      ; iso  = record { isoˡ = λ _ → Cl.unitorˡ.isoˡ ; isoʳ = λ _ → Cl.unitorˡ.isoʳ }
      }
  ; unitorʳ = record
      { from = λ _ → Cl.unitorʳ.from
      ; to   = λ _ → Cl.unitorʳ.to
      ; iso  = record { isoˡ = λ _ → Cl.unitorʳ.isoˡ ; isoʳ = λ _ → Cl.unitorʳ.isoʳ }
      }
  ; associator = record
      { from = λ _ → Cl.associator.from
      ; to   = λ _ → Cl.associator.to
      ; iso  = record { isoˡ = λ _ → Cl.associator.isoˡ ; isoʳ = λ _ → Cl.associator.isoʳ }
      }
  ; unitorˡ-commute-from = λ _ → Cl.unitorˡ-commute-from
  ; unitorˡ-commute-to   = λ _ → Cl.unitorˡ-commute-to
  ; unitorʳ-commute-from = λ _ → Cl.unitorʳ-commute-from
  ; unitorʳ-commute-to   = λ _ → Cl.unitorʳ-commute-to
  ; assoc-commute-from   = λ _ → Cl.assoc-commute-from
  ; assoc-commute-to     = λ _ → Cl.assoc-commute-to
  ; triangle             = λ _ → Cl.triangle
  ; pentagon             = λ _ → Cl.pentagon
  }

------------------------------------------------------------------------
-- Fibrewise closed structure

closed : Closed monoidal
closed = record
  { [-,-]   = record
      { F₀           = λ { (X , Z) y → Cl.[ X y , Z y ]₀ }
      ; F₁           = λ { (f , g) y → Cl.[ f y , g y ]₁ }
      ; identity     = λ _ → Cl.[-,-].identity
      ; homomorphism = λ _ → Cl.[-,-].homomorphism
      ; F-resp-≈     = λ { (p , q) y → Cl.[-,-].F-resp-≈ (p y , q y) }
      }
  ; adjoint = λ {X} → record
      { unit   = ntHelper record
          { η       = λ K y → Adjoint.unit.η (Cl.adjoint {X y}) (K y)
          ; commute = λ f y → Adjoint.unit.commute (Cl.adjoint {X y}) (f y)
          }
      ; counit = ntHelper record
          { η       = λ K y → Adjoint.counit.η (Cl.adjoint {X y}) (K y)
          ; commute = λ f y → Adjoint.counit.commute (Cl.adjoint {X y}) (f y)
          }
      ; zig    = λ y → Adjoint.zig (Cl.adjoint {X y})
      ; zag    = λ y → Adjoint.zag (Cl.adjoint {X y})
      }
  ; mate    = λ f → record
      { commute₁ = λ y → Mate.commute₁ (Cl.mate (f y))
      ; commute₂ = λ y → Mate.commute₂ (Cl.mate (f y))
      }
  }

------------------------------------------------------------------------
-- Idempotents split fibrewise

SplitIdempotents : ∀ {o′ ℓ′ e′} (C : Category o′ ℓ′ e′) → Set (o′ ⊔ ℓ′ ⊔ e′)
SplitIdempotents C =
  ∀ {A} (f : Category._⇒_ C A A) →
  Category._≈_ C (Category._∘_ C f f) f → Idem.IsSplitIdempotent C f

fibrewise-splits : SplitIdempotents B → SplitIdempotents Fam
fibrewise-splits splits f idem = record
  { obj      = λ y → s.obj y
  ; retract  = λ y → s.retract y
  ; section  = λ y → s.section y
  ; retracts = λ y → s.retracts y
  ; splits   = λ y → s.splits y
  }
  where module s y = Idem.IsSplitIdempotent (splits (f y) (idem y))
