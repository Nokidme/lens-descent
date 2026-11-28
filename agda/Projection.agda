{-# OPTIONS --without-K --safe #-}

-- The projection formula (Frobenius reciprocity for p : W → 1).
--
-- Setting: a closed monoidal category B with W-indexed coproducts.
-- Coproducts in B are taken as indexed products in the opposite category.
-- Put
--
--     Q   = ∐_W unit        ("W-many copies of the unit")
--     ∐_W K                 (the total type of the constant family on K,
--                            i.e. p_! p^* K)
--
-- Theorem (projection):   ∐_W K  ≅  Q ⊗ K.
--
-- This is the projection formula  p_!(p^* K) ≅ p_!(p^* unit) ⊗ K, and it
-- holds because - ⊗ K is a left adjoint.  No finiteness of W is needed.
--
-- With a symmetry, also  ∐_W K ≅ K ⊗ Q : the state object of the
-- constant-complement lens with view Q is the total type of the constant
-- family on its complement.  (Without symmetry or left-closedness the
-- functor K ⊗ - need not preserve coproducts, so the handedness matters.)

open import Level
open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)
import Categories.Object.Product.Indexed as IP

module Projection
  {o ℓ e i} {B : Category o ℓ e} {M : Monoidal B} (Cl : Closed M)
  (W : Set i)
  (coprod : ∀ (H : W → Category.Obj B) → IP.IndexedProductOf (Category.op B) H)
  where

open import Categories.Adjoint using (Adjoint)
open import Categories.Functor using (Functor)
open import Categories.Functor.Properties using ([_]-resp-∘)
open import Categories.Category.Monoidal.Symmetric M using (Symmetric)
import Categories.Morphism as Mor

open Category B
open Closed Cl
open import Categories.Category.Monoidal.Reasoning M
open import Categories.Morphism.Reasoning B

private
  module ⊕ (H : W → Obj) = IP.IndexedProductOf (coprod H)
  module MB = Mor B

------------------------------------------------------------------------
-- Coproduct vocabulary (everything below is stated in B, not in B.op)

∐ : (W → Obj) → Obj
∐ = ⊕.X

-- injections
ι : ∀ (H : W → Obj) w → H w ⇒ ∐ H
ι = ⊕.π

-- copairing
copair : ∀ (H : W → Obj) {Y} → (∀ w → H w ⇒ Y) → ∐ H ⇒ Y
copair H = ⊕.⟨_⟩ H

copair-ι : ∀ (H : W → Obj) {Y} (f : ∀ w → H w ⇒ Y) w → copair H f ∘ ι H w ≈ f w
copair-ι H = ⊕.commute H

-- injections are jointly epic
jointly-epic : ∀ (H : W → Obj) {Y} (h h′ : ∐ H ⇒ Y) →
               (∀ w → h′ ∘ ι H w ≈ h ∘ ι H w) → h′ ≈ h
jointly-epic H = ⊕.unique′ H

------------------------------------------------------------------------
-- The view object

Q : Obj
Q = ∐ (λ _ → unit)

------------------------------------------------------------------------
-- The projection formula

module _ (K : Obj) where
  private
    module A = Adjoint (adjoint {K})          -- (- ⊗ K) ⊣ [K , -]
    L  = -⊗ K
    cK = λ (_ : W) → K
    cu = λ (_ : W) → unit
    T  = ∐ cK

  to-tensor : T ⇒ Q ⊗₀ K
  to-tensor = copair cK (λ w → ι cu w ⊗₁ id ∘ unitorˡ.to)

  private
    classify : Q ⇒ [ K , T ]₀
    classify = copair cu (λ w → A.Ladjunct (ι cK w ∘ unitorˡ.from))

  from-tensor : Q ⊗₀ K ⇒ T
  from-tensor = A.Radjunct classify

  private
    on-summand : ∀ w → from-tensor ∘ ι cu w ⊗₁ id ≈ ι cK w ∘ unitorˡ.from
    on-summand w = begin
      (A.counit.η T ∘ classify ⊗₁ id) ∘ ι cu w ⊗₁ id               ≈⟨ pullʳ ([ L ]-resp-∘ (copair-ι cu _ w)) ⟩
      A.counit.η T ∘ A.Ladjunct (ι cK w ∘ unitorˡ.from) ⊗₁ id      ≈⟨ A.RLadjunct≈id ⟩
      ι cK w ∘ unitorˡ.from                                        ∎

    summand : ∀ w → (to-tensor ∘ from-tensor) ∘ ι cu w ⊗₁ id ≈ id ∘ ι cu w ⊗₁ id
    summand w = begin
      (to-tensor ∘ from-tensor) ∘ ι cu w ⊗₁ id        ≈⟨ pullʳ (on-summand w) ⟩
      to-tensor ∘ ι cK w ∘ unitorˡ.from               ≈⟨ pullˡ (copair-ι cK _ w) ⟩
      (ι cu w ⊗₁ id ∘ unitorˡ.to) ∘ unitorˡ.from      ≈⟨ cancelʳ unitorˡ.isoˡ ⟩
      ι cu w ⊗₁ id                                    ≈˘⟨ identityˡ ⟩
      id ∘ ι cu w ⊗₁ id                               ∎

    adjunct-eq : A.Ladjunct (to-tensor ∘ from-tensor) ≈ A.Ladjunct id
    adjunct-eq = jointly-epic cu _ _ (λ w → begin
      A.Ladjunct (to-tensor ∘ from-tensor) ∘ ι cu w             ≈˘⟨ A.Ladjunct-comm′ ⟩
      A.Ladjunct ((to-tensor ∘ from-tensor) ∘ ι cu w ⊗₁ id)     ≈⟨ A.Ladjunct-resp-≈ (summand w) ⟩
      A.Ladjunct (id ∘ ι cu w ⊗₁ id)                            ≈⟨ A.Ladjunct-comm′ ⟩
      A.Ladjunct id ∘ ι cu w                                    ∎)

  from∘to : from-tensor ∘ to-tensor ≈ id
  from∘to = jointly-epic cK _ _ (λ w → begin
    (from-tensor ∘ to-tensor) ∘ ι cK w            ≈⟨ pullʳ (copair-ι cK _ w) ⟩
    from-tensor ∘ ι cu w ⊗₁ id ∘ unitorˡ.to       ≈⟨ pullˡ (on-summand w) ⟩
    (ι cK w ∘ unitorˡ.from) ∘ unitorˡ.to          ≈⟨ cancelʳ unitorˡ.isoʳ ⟩
    ι cK w                                        ≈˘⟨ identityˡ ⟩
    id ∘ ι cK w                                   ∎)

  to∘from : to-tensor ∘ from-tensor ≈ id
  to∘from = begin
    to-tensor ∘ from-tensor                             ≈˘⟨ A.RLadjunct≈id ⟩
    A.Radjunct (A.Ladjunct (to-tensor ∘ from-tensor))   ≈⟨ A.Radjunct-resp-≈ adjunct-eq ⟩
    A.Radjunct (A.Ladjunct id)                          ≈⟨ A.RLadjunct≈id ⟩
    id                                                  ∎

  -- p_! p^* K  ≅  p_! p^* unit ⊗ K
  projection : ∐ cK MB.≅ Q ⊗₀ K
  projection = record
    { from = to-tensor
    ; to   = from-tensor
    ; iso  = record { isoˡ = from∘to ; isoʳ = to∘from }
    }

------------------------------------------------------------------------
-- With a symmetry: the lens state object is the total type

module _ (Sym : Symmetric) where
  open Symmetric Sym using (braided-iso)

  total≅lens-state : ∀ K → ∐ (λ _ → K) MB.≅ K ⊗₀ Q
  total≅lens-state K = MB.≅.trans (projection K) braided-iso
