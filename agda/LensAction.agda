{-# OPTIONS --without-K --safe #-}

-- A lawful linear lens makes the endomorphisms of its view act on its state.
--
-- Setting: a closed monoidal category, a view object Q.  No symmetry, no
-- point of Q, no idempotent splitting: this file uses only the adjunction
-- (- ⊗ Q) ⊣ [Q , -].
--
-- For any linear lens  σ : S ⇒ [Q , S] ⊗ Q  (lawful or not) and any
-- x : Q ⇒ Q, define
--
--     act σ x  =  ev ∘ (id ⊗ x) ∘ σ   :  S ⇒ S
--
-- "open the lens, apply x to the view, close it again".
--
-- Results.
--
--   * If σ satisfies the two lens laws (counit, coassociativity), then
--     act σ is a monoid homomorphism  End(Q) → End(S):
--
--         act σ id ≈ id                     (this is exactly the counit law)
--         act σ (x ∘ y) ≈ act σ x ∘ act σ y
--
--     Contrapositive: a lens whose induced action fails to be
--     multiplicative is not lawful.
--
--   * σ itself intertwines the action with the view:
--         σ ∘ act σ y ≈ (id ⊗ y) ∘ σ
--
--   * On a constant-complement lens K ⊗ Q the action is ampliation:
--         act (η ⊗ id) x ≈ id ⊗ x
--
--   * Maps of lenses commute with the action.
--
-- So a lawful linear lens with view Q exhibits Q as an embedded subsystem
-- of S: the operations on Q act on S multiplicatively and unitally, and
-- every structure-preserving map of S commutes with them.

open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)

module LensAction
  {o ℓ e} {C : Category o ℓ e} {M : Monoidal C} (Cl : Closed M)
  (Q : Category.Obj C)
  where

open import Categories.Adjoint using (Adjoint)
open import Categories.Functor using (Functor)

open Category C
open Closed Cl
open import Categories.Category.Monoidal.Reasoning M
open import Categories.Morphism.Reasoning C

private
  module A = Adjoint (adjoint {Q})
  module η = A.unit
  module ε = A.counit

  -- interchange for maps acting on different tensor factors
  swap : ∀ {X X′ Y Y′} {a : Y ⇒ Y′} {b : X ⇒ X′} →
         id ⊗₁ a ∘ b ⊗₁ id ≈ b ⊗₁ id ∘ id ⊗₁ a
  swap = ⟺ serialize₂₁ ○ serialize₁₂

------------------------------------------------------------------------
-- The action induced by a linear lens

Lens : Obj → Set ℓ
Lens S = S ⇒ [ Q , S ]₀ ⊗₀ Q

act : ∀ {S} → Lens S → Q ⇒ Q → S ⇒ S
act {S} σ x = ε.η S ∘ id ⊗₁ x ∘ σ

act-resp-≈ : ∀ {S} (σ : Lens S) {x y : Q ⇒ Q} → x ≈ y → act σ x ≈ act σ y
act-resp-≈ σ x≈y = refl⟩∘⟨ (refl⟩⊗⟨ x≈y) ⟩∘⟨refl

------------------------------------------------------------------------
-- The two lens laws (the coalgebra laws for the costate comonad)

CounitLaw : ∀ {S} → Lens S → Set e
CounitLaw {S} σ = ε.η S ∘ σ ≈ id

CoassocLaw : ∀ {S} → Lens S → Set e
CoassocLaw {S} σ = [ id , σ ]₁ ⊗₁ id ∘ σ ≈ η.η [ Q , S ]₀ ⊗₁ id ∘ σ

------------------------------------------------------------------------
-- Lawful ⇒ the action is a monoid homomorphism

module _ {S : Obj} (σ : Lens S) where

  -- unitality is literally the counit law
  act-id : CounitLaw σ → act σ id ≈ id
  act-id counit = begin
    ε.η S ∘ id ⊗₁ id ∘ σ   ≈⟨ refl⟩∘⟨ elimˡ ⊗.identity ⟩
    ε.η S ∘ σ              ≈⟨ counit ⟩
    id                     ∎

  act-id⇒counit : act σ id ≈ id → CounitLaw σ
  act-id⇒counit eq = begin
    ε.η S ∘ σ              ≈˘⟨ refl⟩∘⟨ elimˡ ⊗.identity ⟩
    ε.η S ∘ id ⊗₁ id ∘ σ   ≈⟨ eq ⟩
    id                     ∎

  module _ (coassoc : CoassocLaw σ) where

    -- σ intertwines the action on S with the action on the view factor
    intertwine : ∀ y → σ ∘ act σ y ≈ id ⊗₁ y ∘ σ
    intertwine y = begin
      σ ∘ ε.η S ∘ id ⊗₁ y ∘ σ                         ≈⟨ pullˡ (ε.sym-commute σ) ⟩
      (ε.η _ ∘ [ id , σ ]₁ ⊗₁ id) ∘ id ⊗₁ y ∘ σ        ≈⟨ pullʳ (pullˡ (⟺ swap)) ⟩
      ε.η _ ∘ (id ⊗₁ y ∘ [ id , σ ]₁ ⊗₁ id) ∘ σ        ≈⟨ refl⟩∘⟨ pullʳ coassoc ⟩
      ε.η _ ∘ id ⊗₁ y ∘ η.η _ ⊗₁ id ∘ σ                ≈⟨ refl⟩∘⟨ pullˡ swap ⟩
      ε.η _ ∘ (η.η _ ⊗₁ id ∘ id ⊗₁ y) ∘ σ              ≈⟨ refl⟩∘⟨ assoc ⟩
      ε.η _ ∘ η.η _ ⊗₁ id ∘ id ⊗₁ y ∘ σ                ≈⟨ cancelˡ A.zig ⟩
      id ⊗₁ y ∘ σ                                      ∎

    -- multiplicativity
    act-∘ : ∀ x y → act σ (x ∘ y) ≈ act σ x ∘ act σ y
    act-∘ x y = ⟺ (begin
      (ε.η S ∘ id ⊗₁ x ∘ σ) ∘ act σ y     ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
      ε.η S ∘ id ⊗₁ x ∘ σ ∘ act σ y       ≈⟨ refl⟩∘⟨ refl⟩∘⟨ intertwine y ⟩
      ε.η S ∘ id ⊗₁ x ∘ id ⊗₁ y ∘ σ       ≈⟨ refl⟩∘⟨ pullˡ merge₂ˡ ⟩
      ε.η S ∘ id ⊗₁ (x ∘ y) ∘ σ           ∎)

------------------------------------------------------------------------
-- On a constant-complement lens the action is ampliation

constant-complement : ∀ K → Lens (K ⊗₀ Q)
constant-complement K = η.η K ⊗₁ id

ampliation : ∀ K x → act (constant-complement K) x ≈ id ⊗₁ x
ampliation K x = begin
  ε.η (K ⊗₀ Q) ∘ id ⊗₁ x ∘ η.η K ⊗₁ id     ≈⟨ refl⟩∘⟨ swap ⟩
  ε.η (K ⊗₀ Q) ∘ η.η K ⊗₁ id ∘ id ⊗₁ x     ≈⟨ cancelˡ A.zig ⟩
  id ⊗₁ x                                  ∎

------------------------------------------------------------------------
-- Maps of lenses commute with the action

IsLensMap : ∀ {S S′} → Lens S → Lens S′ → S ⇒ S′ → Set e
IsLensMap σ σ′ h = σ′ ∘ h ≈ [ id , h ]₁ ⊗₁ id ∘ σ

equivariant : ∀ {S S′} (σ : Lens S) (σ′ : Lens S′) (h : S ⇒ S′) →
              IsLensMap σ σ′ h → ∀ x → h ∘ act σ x ≈ act σ′ x ∘ h
equivariant {S} {S′} σ σ′ h hom x = begin
  h ∘ ε.η S ∘ id ⊗₁ x ∘ σ                        ≈⟨ pullˡ (ε.sym-commute h) ⟩
  (ε.η S′ ∘ [ id , h ]₁ ⊗₁ id) ∘ id ⊗₁ x ∘ σ      ≈⟨ pullʳ (pullˡ (⟺ swap)) ⟩
  ε.η S′ ∘ (id ⊗₁ x ∘ [ id , h ]₁ ⊗₁ id) ∘ σ      ≈⟨ refl⟩∘⟨ pullʳ (⟺ hom) ⟩
  ε.η S′ ∘ id ⊗₁ x ∘ σ′ ∘ h                       ≈⟨ ⟺ (assoc ○ (refl⟩∘⟨ assoc)) ⟩
  (ε.η S′ ∘ id ⊗₁ x ∘ σ′) ∘ h                     ∎
