{-# OPTIONS --without-K --safe #-}

-- The complement of a lawful optic is unique.
--
-- Setting as in OpticComplement: a closed monoidal category, a view A with
-- the unit as a retract.
--
-- Theorem.  If two constant-complement presentations
--
--     l  : S ≅ K  ⊗ A        l′ : S ≅ K′ ⊗ A
--
-- present the same optic, then the change of presentation is a map of
-- complements:   l′ ∘ l⁻¹ = m ⊗ id   for some  m : K ⇒ K′.
--
-- This is fullness of the comparison functor of the descent lemma, read
-- for optics.  Applied in both directions it shows that m is invertible,
-- so the complement is determined up to isomorphism.

open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)

module ComplementUnique
  {o ℓ e} {C : Category o ℓ e} {M : Monoidal C} (Cl : Closed M)
  (A : Category.Obj C)
  (pt   : Category._⇒_ C (Monoidal.unit M) A)
  (copt : Category._⇒_ C A (Monoidal.unit M))
  (copt∘pt : Category._≈_ C (Category._∘_ C copt pt) (Category.id C))
  where

open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Categories.Adjoint using (Adjoint)
open import Categories.Functor using (Functor)

open Category C
open Closed Cl
open import Categories.Category.Monoidal.Reasoning M
open import Categories.Morphism.Reasoning C

import LinearCostate Cl A pt copt copt∘pt as Thm
import LinearOptic Cl A as Opt
open Opt using (optic; _∼_; Λ)

private
  module Adj = Adjoint (adjoint {A})
  module η = Adj.unit
  module L = Functor (-⊗ A)
  module R = Functor [ A ,-]

module _ {S K K′ : Obj}
  {l  : S ⇒ K  ⊗₀ A} {r  : K  ⊗₀ A ⇒ S}
  {l′ : S ⇒ K′ ⊗₀ A} {r′ : K′ ⊗₀ A ⇒ S}
  (lr : l ∘ r ≈ id) (l′r′ : l′ ∘ r′ ≈ id)
  (same : optic l r ∼ optic l′ r′)
  where
  private
    lens-eq : L.F₁ (Λ r) ∘ l ≈ L.F₁ (Λ r′) ∘ l′
    lens-eq = Opt.lens-resp same

    ηeq : η.η K′ ≈ R.F₁ l′ ∘ Λ r′
    ηeq = begin
      η.η K′                          ≈⟨ introˡ (R.F-resp-≈ l′r′ ○ R.identity) ⟩
      R.F₁ (l′ ∘ r′) ∘ η.η K′         ≈⟨ R.homomorphism ⟩∘⟨refl ⟩
      (R.F₁ l′ ∘ R.F₁ r′) ∘ η.η K′    ≈⟨ assoc ⟩
      R.F₁ l′ ∘ R.F₁ r′ ∘ η.η K′      ∎

    -- the change of presentation is a map of cofree coalgebras
    hom : Thm.LensHom (Functor.F₀ Thm.ConstantComplement K)
                      (Functor.F₀ Thm.ConstantComplement K′)
    hom = record
      { arr     = l′ ∘ r
      ; commute = begin
          L.F₁ (η.η K′) ∘ l′ ∘ r                        ≈⟨ L.F-resp-≈ ηeq ⟩∘⟨refl ⟩
          L.F₁ (R.F₁ l′ ∘ Λ r′) ∘ l′ ∘ r                ≈⟨ L.homomorphism ⟩∘⟨refl ⟩
          (L.F₁ (R.F₁ l′) ∘ L.F₁ (Λ r′)) ∘ l′ ∘ r       ≈⟨ assoc ○ (refl⟩∘⟨ sym-assoc) ⟩
          L.F₁ (R.F₁ l′) ∘ (L.F₁ (Λ r′) ∘ l′) ∘ r       ≈⟨ refl⟩∘⟨ (⟺ lens-eq ⟩∘⟨refl) ⟩
          L.F₁ (R.F₁ l′) ∘ (L.F₁ (Λ r) ∘ l) ∘ r         ≈⟨ refl⟩∘⟨ cancelʳ lr ⟩
          L.F₁ (R.F₁ l′) ∘ L.F₁ (Λ r)                   ≈⟨ ⟺ L.homomorphism ⟩
          L.F₁ (R.F₁ l′ ∘ Λ r)                          ≈⟨ L.F-resp-≈ (pullˡ (⟺ R.homomorphism)) ⟩
          L.F₁ (R.F₁ (l′ ∘ r) ∘ η.η K)                  ≈⟨ L.homomorphism ⟩
          L.F₁ (R.F₁ (l′ ∘ r)) ∘ L.F₁ (η.η K)           ∎
      }

  complement-unique : Σ (K ⇒ K′) (λ m → m ⊗₁ id ≈ l′ ∘ r)
  complement-unique = Thm.ConstantComplement-full hom
