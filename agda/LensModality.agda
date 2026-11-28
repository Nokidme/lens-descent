{-# OPTIONS --without-K --safe #-}

-- Lawful linear lenses and necessity-coalgebras are the same thing.
--
-- Setting.  B is a closed monoidal category of linear types (no symmetry,
-- nothing cartesian), W a type of measurement outcomes with a chosen point
-- w₀, and B has W-indexed products.  Put
--
--     Q_W = Π_W unit                      ("W-many copies of the unit")
--
-- Two structures live over this data:
--
--   (lens)      A lawful linear lens with view Q_W: a coalgebra
--               σ : S ⇒ [Q_W , S] ⊗ Q_W for the costate comonad on B.
--               By Riley, "Categories of Optics" (2018), Thm 4.4.1 and
--               Prop. 4.8.1, these are exactly the lawful optics
--               (S , S) ⇸ (Q_W , Q_W) for the monoidal structure of B.
--
--   (modality)  A coalgebra H ⇒ □ H for the necessity comonad
--               □ = p^* p_* on W-dependent types, whose counit is
--               "collapse onto outcome w" (Sati & Schreiber, "The Quantum
--               Monadology", where measurement is this counit).
--
-- Theorem.  If idempotents split in B, then both
--
--     K ↦ K ⊗ Q_W  with structure η ⊗ id      : B → lawful lenses
--     K ↦ (λ _ → K) with structure p^* η       : B → □-coalgebras
--
-- are full, faithful and essentially surjective.  Consequently the two
-- categories are equivalent through B, and the translations below
-- (lens⇒coalgebra, coalgebra⇒lens) are mutually inverse up to isomorphism:
-- a lawful lens with view Q_W and a necessity-coalgebra over W are two
-- presentations of one object K of B, the complement.
--
-- Not formalized here: the identification of the underlying objects,
-- K ⊗ Q_W ≅ Π_W K (the projection formula / Frobenius reciprocity), which
-- holds when W is finite and B has biproducts over which ⊗ distributes.

open import Level
open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)
import Categories.Object.Product.Indexed as IP

module LensModality
  {o ℓ e i} {B : Category o ℓ e} {M : Monoidal B} (Cl : Closed M)
  (W : Set i) (w₀ : W)
  (prod : ∀ (H : W → Category.Obj B) → IP.IndexedProductOf B H)
  where

open import Data.Product using (Σ; _,_; _×_; proj₁; proj₂)
open import Categories.Functor using (Functor)
open import Categories.Functor.Properties
  using (Full; Faithful; EssentiallySurjective; [_]-resp-≅)
import Categories.Morphism as Mor
import Categories.Morphism.Idempotent as Idem

open Category B
open Closed Cl using (unit)

private
  module Πu = IP.IndexedProductOf (prod (λ _ → unit))

------------------------------------------------------------------------
-- The view object and its point / copoint

Q_W : Obj
Q_W = Πu.X

pt : unit ⇒ Q_W
pt = Πu.⟨_⟩ (λ _ → id)

copt : Q_W ⇒ unit
copt = Πu.π w₀

copt∘pt : copt ∘ pt ≈ id
copt∘pt = Πu.commute _ w₀

------------------------------------------------------------------------
-- The two sides

import LinearCostate Cl Q_W pt copt copt∘pt as Lens
import Families B W prod as Dependent

module Nec = Dependent.Pointed w₀

SplitIdempotents : Set (o ⊔ ℓ ⊔ e)
SplitIdempotents = ∀ {A} (f : A ⇒ A) → f ∘ f ≈ f → Idem.IsSplitIdempotent B f

------------------------------------------------------------------------
-- Fully faithful functors reflect isomorphisms

private
  module _ {o₁ ℓ₁ e₁ o₂ ℓ₂ e₂}
           {C : Category o₁ ℓ₁ e₁} {D : Category o₂ ℓ₂ e₂}
           (F : Functor C D) (full : Full F) (faith : Faithful F) where
    private
      module C = Category C
      module D = Category D
      module F = Functor F

    reflect-≅ : ∀ {X Y} → Mor._≅_ D (F.F₀ X) (F.F₀ Y) → Mor._≅_ C X Y
    reflect-≅ {X} {Y} φ = record
      { from = f
      ; to   = g
      ; iso  = record
          { isoˡ = faith (begin
              F.F₁ (g C.∘ f)       ≈⟨ F.homomorphism ⟩
              F.F₁ g D.∘ F.F₁ f    ≈⟨ Fg ⟩∘⟨ Ff ⟩
              φ.to D.∘ φ.from      ≈⟨ φ.isoˡ ⟩
              D.id                 ≈˘⟨ F.identity ⟩
              F.F₁ C.id            ∎)
          ; isoʳ = faith (begin
              F.F₁ (f C.∘ g)       ≈⟨ F.homomorphism ⟩
              F.F₁ f D.∘ F.F₁ g    ≈⟨ Ff ⟩∘⟨ Fg ⟩
              φ.from D.∘ φ.to      ≈⟨ φ.isoʳ ⟩
              D.id                 ≈˘⟨ F.identity ⟩
              F.F₁ C.id            ∎)
          }
      }
      where
        module φ = Mor._≅_ φ
        open D.HomReasoning
        f  = proj₁ (full {X} {Y} φ.from)
        Ff = proj₂ (full {X} {Y} φ.from)
        g  = proj₁ (full {Y} {X} φ.to)
        Fg = proj₂ (full {Y} {X} φ.to)

------------------------------------------------------------------------
-- The theorem

-- Unconditionally: both functors are full and faithful.

lens-full : Full Lens.ConstantComplement
lens-full = Lens.ConstantComplement-full

lens-faithful : Faithful Lens.ConstantComplement
lens-faithful = Lens.ConstantComplement-faithful

necessity-full : Full Nec.Constant
necessity-full = Nec.Constant-full

necessity-faithful : Faithful Nec.Constant
necessity-faithful = Nec.Constant-faithful

module _ (splits : SplitIdempotents) where

  -- With split idempotents: both are essentially surjective.

  lens-esssurj : EssentiallySurjective Lens.ConstantComplement
  lens-esssurj = Lens.lawful⇒constant-complement splits

  necessity-esssurj : EssentiallySurjective Nec.Constant
  necessity-esssurj = Nec.Constant-esssurj (Nec.IdempotentsSplit⇒Descent splits)

  -- The translations: pass through the complement.

  lens⇒coalgebra : Lens.LawfulLinearLens → Nec.□-Coalgebra
  lens⇒coalgebra X = Functor.F₀ Nec.Constant (proj₁ (lens-esssurj X))

  coalgebra⇒lens : Nec.□-Coalgebra → Lens.LawfulLinearLens
  coalgebra⇒lens H = Functor.F₀ Lens.ConstantComplement (proj₁ (necessity-esssurj H))

  -- They are mutually inverse up to isomorphism.

  private
    module ML = Mor Lens.LawfulLinearLenses
    module MN = Mor Nec.□-Coalgebras

  lens-roundtrip : ∀ X → coalgebra⇒lens (lens⇒coalgebra X) ML.≅ X
  lens-roundtrip X =
    ML.≅.trans
      ([ Lens.ConstantComplement ]-resp-≅
        (reflect-≅ Nec.Constant necessity-full necessity-faithful
          (proj₂ (necessity-esssurj (lens⇒coalgebra X)))))
      (proj₂ (lens-esssurj X))

  coalgebra-roundtrip : ∀ H → lens⇒coalgebra (coalgebra⇒lens H) MN.≅ H
  coalgebra-roundtrip H =
    MN.≅.trans
      ([ Nec.Constant ]-resp-≅
        (reflect-≅ Lens.ConstantComplement lens-full lens-faithful
          (proj₂ (lens-esssurj (coalgebra⇒lens H)))))
      (proj₂ (necessity-esssurj H))
