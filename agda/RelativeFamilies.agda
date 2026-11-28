{-# OPTIONS --without-K --safe #-}

-- The relative lens–modality theorem for a map of sets.
--
-- A concrete instance of RelativeLensModality.  A map of sets f : X → Y is
-- presented by its fibres: a family W : Y → Set, with X = Σ Y W and f the
-- first projection.  A section of f is a point s y : W y in every fibre.
--
--     types over Y :   Fam B Y           (closed monoidal, fibrewise)
--     types over X :   Fam B (Σ Y W)
--     f^* K           = λ (y , w) → K y
--     f_* H           = λ y → Π_{w : W y} H (y , w)
--     □_f = f^* f_*   "necessarily, along the fibres of f"
--     Q_f = f_* f^* unit = λ y → Π_{W y} unit
--
-- Theorem (instance of the relative theorem).  If B is closed monoidal with
-- split idempotents and with products indexed by each fibre W y, then:
--
--   (1) an optic  p : S ⇸ Q_f  in Fam B Y is lawful iff  S ≅ K ⊗ Q_f,
--       i.e. fibrewise  S y ≅ K y ⊗ Π_{W y} unit ;
--   (2) every □_f-coalgebra over X is isomorphic to f^* K ;
--   (3) the two are exchanged through the complement K, a family over Y.
--
-- The absolute case is Y = ⊤.

open import Level
open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)
import Categories.Object.Product.Indexed as IP

module RelativeFamilies
  {o ℓ e i j} {B : Category o ℓ e} {M : Monoidal B} (Cl : Closed M)
  (Y : Set i) (W : Y → Set j)
  (s : ∀ y → W y)
  (prods : ∀ y (H : W y → Category.Obj B) → IP.IndexedProductOf B H)
  where

open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Categories.Functor using (Functor; _∘F_) renaming (id to idF)
open import Categories.Adjoint using (Adjoint; _⊣_)
open import Categories.NaturalTransformation using (NaturalTransformation; ntHelper)
open import Categories.Morphism.Reasoning B

open Category B
open HomReasoning

import Fam B Y as Over-Y
import Fam B (Σ Y W) as Over-X
import FamClosed Cl Y as FC

private
  module Π y (H : W y → Obj) = IP.IndexedProductOf (prods y H)

  B/Y = Over-Y.Fam
  B/X = Over-X.Fam

------------------------------------------------------------------------
-- Base change along f = proj₁ : Σ Y W → Y

f^* : Functor B/Y B/X
f^* = record
  { F₀           = λ K x → K (proj₁ x)
  ; F₁           = λ g x → g (proj₁ x)
  ; identity     = λ _ → Equiv.refl
  ; homomorphism = λ _ → Equiv.refl
  ; F-resp-≈     = λ eq x → eq (proj₁ x)
  }

f_* : Functor B/X B/Y
f_* = record
  { F₀           = λ H y → Π.X y (λ w → H (y , w))
  ; F₁           = λ {H} {H′} α y →
      Π.⟨_⟩ y (λ w → H′ (y , w)) (λ w → α (y , w) ∘ Π.π y (λ w → H (y , w)) w)
  ; identity     = λ {H} y → Π.unique y (λ w → H (y , w)) id _ (λ _ → id-comm)
  ; homomorphism = λ {H} {H′} {H″} y →
      Π.unique y (λ w → H″ (y , w)) _ _ (λ w →
        pullˡ (Π.commute y (λ w → H″ (y , w)) _ w)
        ○ pullʳ (Π.commute y (λ w → H′ (y , w)) _ w)
        ○ sym-assoc)
  ; F-resp-≈     = λ {H} {H′} eq y →
      Π.⟨⟩-cong y (λ w → H′ (y , w)) _ _ (λ w → ∘-resp-≈ˡ (eq (y , w)))
  }

f^*⊣f_* : f^* ⊣ f_*
f^*⊣f_* = record
  { unit   = ntHelper record
      { η       = λ K y → Π.⟨_⟩ y (λ _ → K y) (λ _ → id)
      ; commute = λ {K} {K′} g y → Π.unique′ y (λ _ → K′ y) _ _ (λ w →
          (pullˡ (Π.commute y (λ _ → K′ y) _ w) ○ identityˡ)
          ○ ⟺ (pullˡ (Π.commute y (λ _ → K′ y) _ w)
               ○ pullʳ (Π.commute y (λ _ → K y) _ w)
               ○ identityʳ))
      }
  ; counit = ntHelper record
      { η       = λ H x → Π.π (proj₁ x) (λ w → H (proj₁ x , w)) (proj₂ x)
      ; commute = λ {H} {H′} α x →
          Π.commute (proj₁ x) (λ w → H′ (proj₁ x , w)) _ (proj₂ x)
      }
  ; zig    = λ {K} x → Π.commute (proj₁ x) (λ _ → K (proj₁ x)) _ (proj₂ x)
  ; zag    = λ {H} y → Π.unique′ y (λ w → H (y , w)) _ _ (λ w →
      pullˡ (Π.commute y (λ w → H (y , w)) _ w)
      ○ pullʳ (Π.commute y (λ _ → Π.X y (λ w → H (y , w))) _ w))
  }

------------------------------------------------------------------------
-- The section gives the retraction: evaluate at s y in each fibre

ρ : NaturalTransformation (f_* ∘F f^*) idF
ρ = ntHelper record
  { η       = λ K y → Π.π y (λ _ → K y) (s y)
  ; commute = λ {K} {K′} g y → Π.commute y (λ _ → K′ y) _ (s y)
  }

ρ-retraction : ∀ {K : Y → Obj} y →
               Π.π y (λ _ → K y) (s y) ∘ Π.⟨_⟩ y (λ _ → K y) (λ _ → id) ≈ id
ρ-retraction {K} y = Π.commute y (λ _ → K y) _ (s y)

------------------------------------------------------------------------
-- The relative theorem for f

import RelativeLensModality FC.closed f^*⊣f_* ρ (λ {K} → ρ-retraction {K}) as Rel
open Rel public

-- Idempotents split over Y as soon as they split in B.
module _ (splits : FC.SplitIdempotents B) where

  splits/Y : Rel.SplitIdempotents
  splits/Y = FC.fibrewise-splits splits

  -- (1) lawful optics with view Q_f, in families over Y, are constant-complement
  relative-lawful⇒constant-complement = Rel.lawful⇒constant-complement splits/Y

  -- (2) □_f-coalgebras over X are pulled back from Y
  relative-pullback-esssurj = Rel.pullback-esssurj splits/Y

  -- (3) the exchange
  relative-optic⇒coalgebra = Rel.optic⇒coalgebra splits/Y
  relative-coalgebra⇒optic = Rel.coalgebra⇒optic splits/Y
