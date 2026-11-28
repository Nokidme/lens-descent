{-# OPTIONS --without-K --safe #-}

-- Two standard coherence facts for a monoidal category, proved directly
-- from the pentagon and the triangle:
--
--   * the inverse pentagon, solved for the composite needed when
--     reassociating residuals of optics (pentagon-solved);
--   * Kelly's lemma  λ ∘ α ≈ λ ⊗ id  (coherence₁), with its inverse form
--     and a consequence for the unit (unit-split);
--   * the inverse triangle, and  λ ≈ ρ  on the unit (coherence₃).
--
-- Both are in agda-categories (Monoidal.Utilities, Monoidal.Properties).
-- They are reproved here to keep the development independent of those
-- modules, which pull in a larger part of the standard library.

open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)

module MonoidalCoherence
  {o ℓ e} {C : Category o ℓ e} (M : Monoidal C)
  where

open Category C
open Monoidal M
open import Categories.Category.Monoidal.Reasoning M
open import Categories.Morphism.Reasoning C

private
  α⇒ : ∀ {X Y Z} → (X ⊗₀ Y) ⊗₀ Z ⇒ X ⊗₀ (Y ⊗₀ Z)
  α⇒ = associator.from

  α⇐ : ∀ {X Y Z} → X ⊗₀ (Y ⊗₀ Z) ⇒ (X ⊗₀ Y) ⊗₀ Z
  α⇐ = associator.to

  λ⇒ : ∀ {X} → unit ⊗₀ X ⇒ X
  λ⇒ = unitorˡ.from

  λ⇐ : ∀ {X} → X ⇒ unit ⊗₀ X
  λ⇐ = unitorˡ.to

  ρ⇒ : ∀ {X} → X ⊗₀ unit ⇒ X
  ρ⇒ = unitorʳ.from

  ρ⇐ : ∀ {X} → X ⇒ X ⊗₀ unit
  ρ⇐ = unitorʳ.to

-- id ⊗ - and - ⊗ id preserve inverses
id⊗-inverse : ∀ {P X Y} {f : X ⇒ Y} {g : Y ⇒ X} →
              f ∘ g ≈ id → id {P} ⊗₁ f ∘ id ⊗₁ g ≈ id
id⊗-inverse fg = ⟺ split₂ˡ ○ (refl⟩⊗⟨ fg) ○ ⊗.identity

⊗id-inverse : ∀ {P X Y} {f : X ⇒ Y} {g : Y ⇒ X} →
              f ∘ g ≈ id → f ⊗₁ id {P} ∘ g ⊗₁ id ≈ id
⊗id-inverse fg = ⟺ split₁ˡ ○ (fg ⟩⊗⟨refl) ○ ⊗.identity

------------------------------------------------------------------------
-- The pentagon, inverted and solved

pentagon-solved : ∀ {X Y Z V} →
                  α⇐ {X} {Y ⊗₀ Z} {V} ∘ id ⊗₁ α⇐ ≈ α⇒ ⊗₁ id ∘ α⇐ ∘ α⇐
pentagon-solved = ⟺ (begin
  α⇒ ⊗₁ id ∘ α⇐ ∘ α⇐
    ≈⟨ introˡ (cancelInner (id⊗-inverse associator.isoˡ) ○ associator.isoˡ) ⟩
  ((α⇐ ∘ id ⊗₁ α⇐) ∘ id ⊗₁ α⇒ ∘ α⇒) ∘ α⇒ ⊗₁ id ∘ α⇐ ∘ α⇐
    ≈⟨ assoc ⟩
  (α⇐ ∘ id ⊗₁ α⇐) ∘ (id ⊗₁ α⇒ ∘ α⇒) ∘ α⇒ ⊗₁ id ∘ α⇐ ∘ α⇐
    ≈⟨ refl⟩∘⟨ pullˡ (assoc ○ pentagon) ⟩
  (α⇐ ∘ id ⊗₁ α⇐) ∘ (α⇒ ∘ α⇒) ∘ α⇐ ∘ α⇐
    ≈⟨ refl⟩∘⟨ (cancelInner associator.isoʳ ○ associator.isoʳ) ⟩
  (α⇐ ∘ id ⊗₁ α⇐) ∘ id
    ≈⟨ identityʳ ⟩
  α⇐ ∘ id ⊗₁ α⇐ ∎)

------------------------------------------------------------------------
-- Kelly's lemma

-- unit ⊗ - is faithful
unit⊗-faithful : ∀ {X Y} {f g : X ⇒ Y} → id {unit} ⊗₁ f ≈ id ⊗₁ g → f ≈ g
unit⊗-faithful {f = f} {g} eq = begin
  f                        ≈⟨ introʳ unitorˡ.isoʳ ⟩
  f ∘ λ⇒ ∘ λ⇐              ≈⟨ pullˡ (⟺ unitorˡ-commute-from) ⟩
  (λ⇒ ∘ id ⊗₁ f) ∘ λ⇐      ≈⟨ (refl⟩∘⟨ eq) ⟩∘⟨refl ⟩
  (λ⇒ ∘ id ⊗₁ g) ∘ λ⇐      ≈⟨ unitorˡ-commute-from ⟩∘⟨refl ⟩
  (g ∘ λ⇒) ∘ λ⇐            ≈⟨ cancelʳ unitorˡ.isoʳ ⟩
  g                        ∎

coherence₁ : ∀ {X Y} → λ⇒ ∘ α⇒ {unit} {X} {Y} ≈ λ⇒ ⊗₁ id
coherence₁ {X} {Y} = unit⊗-faithful (begin
  id ⊗₁ (λ⇒ ∘ α⇒)                                     ≈⟨ introʳ T-iso ⟩
  id ⊗₁ (λ⇒ ∘ α⇒) ∘ (α⇒ ∘ α⇒ ⊗₁ id) ∘ α⇐ ⊗₁ id ∘ α⇐   ≈⟨ pullˡ main ⟩
  (id ⊗₁ (λ⇒ ⊗₁ id) ∘ α⇒ ∘ α⇒ ⊗₁ id) ∘ α⇐ ⊗₁ id ∘ α⇐  ≈⟨ assoc ⟩
  id ⊗₁ (λ⇒ ⊗₁ id) ∘ (α⇒ ∘ α⇒ ⊗₁ id) ∘ α⇐ ⊗₁ id ∘ α⇐  ≈⟨ elimʳ T-iso ⟩
  id ⊗₁ (λ⇒ ⊗₁ id)                                    ∎)
  where
    T-iso : (α⇒ {unit} {unit ⊗₀ X} {Y} ∘ α⇒ ⊗₁ id) ∘ α⇐ ⊗₁ id ∘ α⇐ ≈ id
    T-iso = cancelInner (⊗id-inverse associator.isoʳ) ○ associator.isoʳ

    main : id ⊗₁ (λ⇒ ∘ α⇒ {unit} {X} {Y}) ∘ α⇒ ∘ α⇒ ⊗₁ id
         ≈ id ⊗₁ (λ⇒ ⊗₁ id) ∘ α⇒ ∘ α⇒ ⊗₁ id
    main = begin
      id ⊗₁ (λ⇒ ∘ α⇒) ∘ α⇒ ∘ α⇒ ⊗₁ id            ≈⟨ split₂ˡ ⟩∘⟨refl ⟩
      (id ⊗₁ λ⇒ ∘ id ⊗₁ α⇒) ∘ α⇒ ∘ α⇒ ⊗₁ id      ≈⟨ assoc ⟩
      id ⊗₁ λ⇒ ∘ id ⊗₁ α⇒ ∘ α⇒ ∘ α⇒ ⊗₁ id        ≈⟨ refl⟩∘⟨ pentagon ⟩
      id ⊗₁ λ⇒ ∘ α⇒ ∘ α⇒                         ≈⟨ pullˡ triangle ⟩
      ρ⇒ ⊗₁ id ∘ α⇒                              ≈⟨ (refl⟩⊗⟨ ⟺ ⊗.identity) ⟩∘⟨refl ⟩
      ρ⇒ ⊗₁ (id ⊗₁ id) ∘ α⇒                      ≈⟨ ⟺ assoc-commute-from ⟩
      α⇒ ∘ (ρ⇒ ⊗₁ id) ⊗₁ id                      ≈⟨ refl⟩∘⟨ (⟺ triangle ⟩⊗⟨refl) ⟩
      α⇒ ∘ (id ⊗₁ λ⇒ ∘ α⇒) ⊗₁ id                 ≈⟨ refl⟩∘⟨ split₁ˡ ⟩
      α⇒ ∘ (id ⊗₁ λ⇒) ⊗₁ id ∘ α⇒ ⊗₁ id           ≈⟨ pullˡ assoc-commute-from ⟩
      (id ⊗₁ (λ⇒ ⊗₁ id) ∘ α⇒) ∘ α⇒ ⊗₁ id         ≈⟨ assoc ⟩
      id ⊗₁ (λ⇒ ⊗₁ id) ∘ α⇒ ∘ α⇒ ⊗₁ id           ∎

-- the inverse form
coherence-inv₁ : ∀ {X Y} → α⇐ {unit} {X} {Y} ∘ λ⇐ ≈ λ⇐ ⊗₁ id
coherence-inv₁ = begin
  α⇐ ∘ λ⇐                               ≈⟨ introˡ (⊗id-inverse unitorˡ.isoˡ) ⟩
  (λ⇐ ⊗₁ id ∘ λ⇒ ⊗₁ id) ∘ α⇐ ∘ λ⇐       ≈⟨ assoc ⟩
  λ⇐ ⊗₁ id ∘ λ⇒ ⊗₁ id ∘ α⇐ ∘ λ⇐         ≈⟨ refl⟩∘⟨ pullˡ ((⟺ coherence₁ ⟩∘⟨refl) ○ cancelʳ associator.isoʳ) ⟩
  λ⇐ ⊗₁ id ∘ λ⇒ ∘ λ⇐                    ≈⟨ elimʳ unitorˡ.isoʳ ⟩
  λ⇐ ⊗₁ id                              ∎

-- two ways of splitting the unit into three
unit-split : α⇐ ∘ id ⊗₁ λ⇐ ∘ λ⇐ {unit} ≈ λ⇐ ⊗₁ id ∘ λ⇐
unit-split = begin
  α⇐ ∘ id ⊗₁ λ⇐ ∘ λ⇐      ≈⟨ refl⟩∘⟨ ⟺ unitorˡ-commute-to ⟩
  α⇐ ∘ λ⇐ ∘ λ⇐            ≈⟨ pullˡ coherence-inv₁ ⟩
  λ⇐ ⊗₁ id ∘ λ⇐           ∎

------------------------------------------------------------------------
-- The triangle, inverted

triangle-inv : ∀ {X Y} → α⇐ {X} {unit} {Y} ∘ id ⊗₁ λ⇐ ≈ ρ⇐ ⊗₁ id
triangle-inv = begin
  α⇐ ∘ id ⊗₁ λ⇐                              ≈⟨ introˡ (⊗id-inverse unitorʳ.isoˡ) ⟩
  (ρ⇐ ⊗₁ id ∘ ρ⇒ ⊗₁ id) ∘ α⇐ ∘ id ⊗₁ λ⇐      ≈⟨ assoc ⟩
  ρ⇐ ⊗₁ id ∘ ρ⇒ ⊗₁ id ∘ α⇐ ∘ id ⊗₁ λ⇐        ≈⟨ refl⟩∘⟨ pullˡ ((⟺ triangle ⟩∘⟨refl) ○ cancelʳ associator.isoʳ) ⟩
  ρ⇐ ⊗₁ id ∘ id ⊗₁ λ⇒ ∘ id ⊗₁ λ⇐             ≈⟨ elimʳ (id⊗-inverse unitorˡ.isoʳ) ⟩
  ρ⇐ ⊗₁ id                                   ∎

------------------------------------------------------------------------
-- The two unitors agree on the unit

-- - ⊗ unit is faithful
⊗unit-faithful : ∀ {X Y} {f g : X ⇒ Y} → f ⊗₁ id {unit} ≈ g ⊗₁ id → f ≈ g
⊗unit-faithful {f = f} {g} eq = begin
  f                        ≈⟨ introʳ unitorʳ.isoʳ ⟩
  f ∘ ρ⇒ ∘ ρ⇐              ≈⟨ pullˡ (⟺ unitorʳ-commute-from) ⟩
  (ρ⇒ ∘ f ⊗₁ id) ∘ ρ⇐      ≈⟨ (refl⟩∘⟨ eq) ⟩∘⟨refl ⟩
  (ρ⇒ ∘ g ⊗₁ id) ∘ ρ⇐      ≈⟨ unitorʳ-commute-from ⟩∘⟨refl ⟩
  (g ∘ ρ⇒) ∘ ρ⇐            ≈⟨ cancelʳ unitorʳ.isoʳ ⟩
  g                        ∎

λ-unit⊗ : ∀ {X} → id ⊗₁ λ⇒ {X} ≈ λ⇒ {unit ⊗₀ X}
λ-unit⊗ = begin
  id ⊗₁ λ⇒                 ≈⟨ introˡ unitorˡ.isoˡ ⟩
  (λ⇐ ∘ λ⇒) ∘ id ⊗₁ λ⇒     ≈⟨ pullʳ unitorˡ-commute-from ⟩
  λ⇐ ∘ λ⇒ ∘ λ⇒             ≈⟨ cancelˡ unitorˡ.isoˡ ⟩
  λ⇒                       ∎

ρ⇐-⊗unit : ∀ {X} → ρ⇐ {X} ⊗₁ id {unit} ≈ ρ⇐ {X ⊗₀ unit}
ρ⇐-⊗unit = begin
  ρ⇐ ⊗₁ id                 ≈⟨ introʳ unitorʳ.isoˡ ⟩
  ρ⇐ ⊗₁ id ∘ ρ⇐ ∘ ρ⇒       ≈⟨ pullˡ (⟺ unitorʳ-commute-to) ⟩
  (ρ⇐ ∘ ρ⇐) ∘ ρ⇒           ≈⟨ cancelʳ unitorʳ.isoˡ ⟩
  ρ⇐                       ∎

coherence₃ : λ⇒ {unit} ≈ ρ⇒ {unit}
coherence₃ = ⊗unit-faithful (begin
  λ⇒ ⊗₁ id                 ≈⟨ ⟺ coherence₁ ⟩
  λ⇒ ∘ α⇒                  ≈⟨ ⟺ λ-unit⊗ ⟩∘⟨refl ⟩
  id ⊗₁ λ⇒ ∘ α⇒            ≈⟨ triangle ⟩
  ρ⇒ ⊗₁ id                 ∎)

coherence-inv₃ : λ⇐ {unit} ≈ ρ⇐ {unit}
coherence-inv₃ = begin
  λ⇐                       ≈⟨ introʳ unitorʳ.isoʳ ⟩
  λ⇐ ∘ ρ⇒ ∘ ρ⇐             ≈⟨ refl⟩∘⟨ (⟺ coherence₃ ⟩∘⟨refl) ⟩
  λ⇐ ∘ λ⇒ ∘ ρ⇐             ≈⟨ cancelˡ unitorˡ.isoˡ ⟩
  ρ⇐                       ∎
