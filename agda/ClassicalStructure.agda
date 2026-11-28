{-# OPTIONS --without-K --safe #-}

-- The classical structure on the view of a classical context, and the
-- pointer coaction of a dependent linear type.
--
-- Setting: a closed monoidal category B with W-indexed coproducts,
-- Q = ∐_W unit, with points  pt w : unit ⇒ Q.
--
--   * Q is a comonoid: the copy map δ and the delete map ε, determined by
--         δ ∘ pt w = (pt w ⊗ pt w) ∘ λ⁻¹ ,     ε ∘ pt w = id ,
--     are coassociative and counital.  This is the image of the diagonal
--     of the set W: the points pt w are the copyable ("classical") states.
--
--   * for a W-dependent type H, the total type ∐_W H carries a coaction
--         pointer H : ∐_W H ⇒ ∐_W H ⊗ Q ,
--         pointer H ∘ ι w = (ι w ⊗ pt w) ∘ ρ⁻¹ ,
--     which records in Q the summand a state lies in.  It is counital and
--     coassociative: ∐_W H is a comodule of the comonoid Q.
--
-- A W-dependent type with total type S is what the measurement literature
-- calls a pointer decomposition of S with outcomes W (a projection-valued
-- measure, of arbitrary ranks).  The pointer coaction is its
-- non-destructive measurement: observe the outcome, keep the state.

open import Level
open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)
import Categories.Object.Product.Indexed as IP

module ClassicalStructure
  {o ℓ e i} {B : Category o ℓ e} {M : Monoidal B} (Cl : Closed M)
  (W : Set i)
  (coprod : ∀ (H : W → Category.Obj B) → IP.IndexedProductOf (Category.op B) H)
  where

open Category B
open Closed Cl
open import Categories.Category.Monoidal.Reasoning M
open import Categories.Morphism.Reasoning B
open import MonoidalCoherence M
  using (unit-split; triangle-inv; coherence-inv₃)

import Projection Cl W coprod as Proj
open Proj using (∐; ι; copair; copair-ι; jointly-epic; Q) public

private
  cu : W → Obj
  cu _ = unit

  α⇒ : ∀ {X Y Z} → (X ⊗₀ Y) ⊗₀ Z ⇒ X ⊗₀ (Y ⊗₀ Z)
  α⇒ = associator.from

  α⇐ : ∀ {X Y Z} → X ⊗₀ (Y ⊗₀ Z) ⇒ (X ⊗₀ Y) ⊗₀ Z
  α⇐ = associator.to

  λ⇐ : ∀ {X} → X ⇒ unit ⊗₀ X
  λ⇐ = unitorˡ.to

  ρ⇐ : ∀ {X} → X ⇒ X ⊗₀ unit
  ρ⇐ = unitorʳ.to

------------------------------------------------------------------------
-- The comonoid Q

pt : W → unit ⇒ Q
pt w = ι cu w

δ : Q ⇒ Q ⊗₀ Q
δ = copair cu (λ w → pt w ⊗₁ pt w ∘ λ⇐)

ε : Q ⇒ unit
ε = copair cu (λ _ → id)

-- the points are copyable and deletable
δ-pt : ∀ w → δ ∘ pt w ≈ pt w ⊗₁ pt w ∘ λ⇐
δ-pt w = copair-ι cu _ w

ε-pt : ∀ w → ε ∘ pt w ≈ id
ε-pt w = copair-ι cu _ w

δ-counitˡ : ε ⊗₁ id ∘ δ ≈ λ⇐
δ-counitˡ = jointly-epic cu _ _ (λ w → begin
  (ε ⊗₁ id ∘ δ) ∘ pt w               ≈⟨ pullʳ (δ-pt w) ⟩
  ε ⊗₁ id ∘ pt w ⊗₁ pt w ∘ λ⇐        ≈⟨ pullˡ (⟺ ⊗-distrib-over-∘ ○ (ε-pt w ⟩⊗⟨ identityˡ)) ⟩
  id ⊗₁ pt w ∘ λ⇐                    ≈⟨ ⟺ unitorˡ-commute-to ⟩
  λ⇐ ∘ pt w                          ∎)

δ-counitʳ : id ⊗₁ ε ∘ δ ≈ ρ⇐
δ-counitʳ = jointly-epic cu _ _ (λ w → begin
  (id ⊗₁ ε ∘ δ) ∘ pt w               ≈⟨ pullʳ (δ-pt w) ⟩
  id ⊗₁ ε ∘ pt w ⊗₁ pt w ∘ λ⇐        ≈⟨ pullˡ (⟺ ⊗-distrib-over-∘ ○ (identityˡ ⟩⊗⟨ ε-pt w)) ⟩
  pt w ⊗₁ id ∘ λ⇐                    ≈⟨ refl⟩∘⟨ coherence-inv₃ ⟩
  pt w ⊗₁ id ∘ ρ⇐                    ≈⟨ ⟺ unitorʳ-commute-to ⟩
  ρ⇐ ∘ pt w                          ∎)

private
  unit-split′ : α⇒ ∘ λ⇐ ⊗₁ id ∘ λ⇐ {unit} ≈ id ⊗₁ λ⇐ ∘ λ⇐
  unit-split′ = (refl⟩∘⟨ ⟺ unit-split) ○ cancelˡ associator.isoʳ

δ-coassoc : α⇒ ∘ δ ⊗₁ id ∘ δ ≈ id ⊗₁ δ ∘ δ
δ-coassoc = jointly-epic cu _ _ (λ w → begin
  (α⇒ ∘ δ ⊗₁ id ∘ δ) ∘ pt w
    ≈⟨ assoc ○ (refl⟩∘⟨ pullʳ (δ-pt w)) ⟩
  α⇒ ∘ δ ⊗₁ id ∘ pt w ⊗₁ pt w ∘ λ⇐
    ≈⟨ refl⟩∘⟨ pullˡ (⟺ ⊗-distrib-over-∘ ○ (δ-pt w ⟩⊗⟨ identityˡ)) ⟩
  α⇒ ∘ ((pt w ⊗₁ pt w ∘ λ⇐) ⊗₁ pt w) ∘ λ⇐
    ≈⟨ refl⟩∘⟨ (split₁ʳ ⟩∘⟨refl) ⟩
  α⇒ ∘ ((pt w ⊗₁ pt w) ⊗₁ pt w ∘ λ⇐ ⊗₁ id) ∘ λ⇐
    ≈⟨ refl⟩∘⟨ assoc ⟩
  α⇒ ∘ (pt w ⊗₁ pt w) ⊗₁ pt w ∘ λ⇐ ⊗₁ id ∘ λ⇐
    ≈⟨ pullˡ assoc-commute-from ⟩
  (pt w ⊗₁ (pt w ⊗₁ pt w) ∘ α⇒) ∘ λ⇐ ⊗₁ id ∘ λ⇐
    ≈⟨ pullʳ unit-split′ ⟩
  pt w ⊗₁ (pt w ⊗₁ pt w) ∘ id ⊗₁ λ⇐ ∘ λ⇐
    ≈⟨ pullˡ (⟺ split₂ʳ) ⟩
  pt w ⊗₁ (pt w ⊗₁ pt w ∘ λ⇐) ∘ λ⇐
    ≈⟨ pushˡ ((⟺ identityˡ ⟩⊗⟨ ⟺ (δ-pt w)) ○ ⊗-distrib-over-∘) ⟩
  id ⊗₁ δ ∘ pt w ⊗₁ pt w ∘ λ⇐
    ≈⟨ refl⟩∘⟨ ⟺ (δ-pt w) ⟩
  id ⊗₁ δ ∘ δ ∘ pt w
    ≈⟨ sym-assoc ⟩
  (id ⊗₁ δ ∘ δ) ∘ pt w ∎)

------------------------------------------------------------------------
-- The pointer coaction of a W-dependent type

module _ (H : W → Obj) where

  pointer : ∐ H ⇒ ∐ H ⊗₀ Q
  pointer = copair H (λ w → ι H w ⊗₁ pt w ∘ ρ⇐)

  pointer-ι : ∀ w → pointer ∘ ι H w ≈ ι H w ⊗₁ pt w ∘ ρ⇐
  pointer-ι w = copair-ι H _ w

  pointer-counit : id ⊗₁ ε ∘ pointer ≈ ρ⇐
  pointer-counit = jointly-epic H _ _ (λ w → begin
    (id ⊗₁ ε ∘ pointer) ∘ ι H w          ≈⟨ pullʳ (pointer-ι w) ⟩
    id ⊗₁ ε ∘ ι H w ⊗₁ pt w ∘ ρ⇐         ≈⟨ pullˡ (⟺ ⊗-distrib-over-∘ ○ (identityˡ ⟩⊗⟨ ε-pt w)) ⟩
    ι H w ⊗₁ id ∘ ρ⇐                     ≈⟨ ⟺ unitorʳ-commute-to ⟩
    ρ⇐ ∘ ι H w                           ∎)

  pointer-coassoc : pointer ⊗₁ id ∘ pointer ≈ α⇐ ∘ id ⊗₁ δ ∘ pointer
  pointer-coassoc = jointly-epic H _ _ (λ w → begin
    (pointer ⊗₁ id ∘ pointer) ∘ ι H w
      ≈⟨ pullʳ (pointer-ι w) ⟩
    pointer ⊗₁ id ∘ ι H w ⊗₁ pt w ∘ ρ⇐
      ≈⟨ pullˡ (⟺ ⊗-distrib-over-∘ ○ (pointer-ι w ⟩⊗⟨ identityˡ)) ⟩
    ((ι H w ⊗₁ pt w ∘ ρ⇐) ⊗₁ pt w) ∘ ρ⇐
      ≈⟨ split₁ʳ ⟩∘⟨refl ⟩
    ((ι H w ⊗₁ pt w) ⊗₁ pt w ∘ ρ⇐ ⊗₁ id) ∘ ρ⇐
      ≈⟨ assoc ⟩
    (ι H w ⊗₁ pt w) ⊗₁ pt w ∘ ρ⇐ ⊗₁ id ∘ ρ⇐
      ≈⟨ refl⟩∘⟨ (⟺ triangle-inv ⟩∘⟨refl) ⟩
    (ι H w ⊗₁ pt w) ⊗₁ pt w ∘ (α⇐ ∘ id ⊗₁ λ⇐) ∘ ρ⇐
      ≈⟨ refl⟩∘⟨ assoc ⟩
    (ι H w ⊗₁ pt w) ⊗₁ pt w ∘ α⇐ ∘ id ⊗₁ λ⇐ ∘ ρ⇐
      ≈⟨ pullˡ (⟺ assoc-commute-to) ⟩
    (α⇐ ∘ ι H w ⊗₁ (pt w ⊗₁ pt w)) ∘ id ⊗₁ λ⇐ ∘ ρ⇐
      ≈⟨ assoc ○ (refl⟩∘⟨ pullˡ (⟺ split₂ʳ)) ⟩
    α⇐ ∘ ι H w ⊗₁ (pt w ⊗₁ pt w ∘ λ⇐) ∘ ρ⇐
      ≈⟨ refl⟩∘⟨ pushˡ ((⟺ identityˡ ⟩⊗⟨ ⟺ (δ-pt w)) ○ ⊗-distrib-over-∘) ⟩
    α⇐ ∘ id ⊗₁ δ ∘ ι H w ⊗₁ pt w ∘ ρ⇐
      ≈⟨ refl⟩∘⟨ refl⟩∘⟨ ⟺ (pointer-ι w) ⟩
    α⇐ ∘ id ⊗₁ δ ∘ pointer ∘ ι H w
      ≈⟨ ⟺ (assoc ○ (refl⟩∘⟨ assoc)) ⟩
    (α⇐ ∘ id ⊗₁ δ ∘ pointer) ∘ ι H w ∎)
