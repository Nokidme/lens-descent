{-# OPTIONS --without-K --safe #-}

-- A lawful linear lens is an embedded subsystem.
--
-- Combines LinearCostate (lawful ⇒ S ≅ K ⊗ Q) with LensAction (a lawful
-- lens makes End(Q) act on S).  For every lawful linear lens X on S with
-- view Q:
--
--   * End(Q) acts on S by a unital, multiplicative map  action X;
--   * under the factorization  φ : K ⊗ Q ≅ S  the action is ampliation,
--
--         action X x  ≈  φ ∘ (id ⊗ x) ∘ φ⁻¹
--
--     so operations on the view act on the Q-factor and leave the
--     complement alone;
--   * every map of lenses commutes with the action.
--
-- In finite-dimensional Hilbert spaces this is the algebraic notion of a
-- subsystem: a unital representation of End(Q) on S, equivalently a
-- tensor factor (Zanardi's "virtual subsystem").

open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)

module Subsystem
  {o ℓ e} {C : Category o ℓ e} {M : Monoidal C} (Cl : Closed M)
  (Q : Category.Obj C)
  (pt   : Category._⇒_ C (Monoidal.unit M) Q)
  (copt : Category._⇒_ C Q (Monoidal.unit M))
  (copt∘pt : Category._≈_ C (Category._∘_ C copt pt) (Category.id C))
  where

open import Data.Product using (proj₁; proj₂)
import Categories.Morphism as Mor

open Category C
open Closed Cl
open import Categories.Category.Monoidal.Reasoning M
open import Categories.Morphism.Reasoning C

import LinearCostate Cl Q pt copt copt∘pt as Thm
import LensAction Cl Q as Act

------------------------------------------------------------------------
-- The action of End(Q) on a lawful lens

module _ (X : Thm.LawfulLinearLens) where
  private
    module X = Thm.LawfulLinearLens X

  action : Q ⇒ Q → X.A ⇒ X.A
  action = Act.act X.coaction

  action-id : action id ≈ id
  action-id = Act.act-id X.coaction X.identity

  action-∘ : ∀ x y → action (x ∘ y) ≈ action x ∘ action y
  action-∘ = Act.act-∘ X.coaction X.commute

------------------------------------------------------------------------
-- Maps of lawful lenses commute with the action

action-natural : ∀ {X Y : Thm.LawfulLinearLens} (h : Thm.LensHom X Y) x →
                 Thm.LensHom.arr h ∘ action X x ≈ action Y x ∘ Thm.LensHom.arr h
action-natural {X} {Y} h =
  Act.equivariant (Thm.LawfulLinearLens.coaction X)
                  (Thm.LawfulLinearLens.coaction Y)
                  (Thm.LensHom.arr h) (Thm.LensHom.commute h)

------------------------------------------------------------------------
-- Under the factorization, the action is ampliation

module _ (splits : Thm.IdempotentsSplit) (X : Thm.LawfulLinearLens) where
  private
    module X = Thm.LawfulLinearLens X
    K   = Thm.complement splits X
    iso = proj₂ (Thm.lawful⇒constant-complement splits X)
    module iso = Mor._≅_ iso
    φ = Thm.LensHom.arr iso.from      -- K ⊗ Q ⇒ S
    ψ = Thm.LensHom.arr iso.to        -- S ⇒ K ⊗ Q

  action-is-ampliation : ∀ x → action X x ≈ φ ∘ id ⊗₁ x ∘ ψ
  action-is-ampliation x = begin
    action X x                                    ≈⟨ introʳ iso.isoʳ ⟩
    action X x ∘ φ ∘ ψ                            ≈⟨ pullˡ (⟺ (action-natural iso.from x)) ⟩
    (φ ∘ Act.act (Act.constant-complement K) x) ∘ ψ  ≈⟨ (refl⟩∘⟨ Act.ampliation K x) ⟩∘⟨refl ⟩
    (φ ∘ id ⊗₁ x) ∘ ψ                             ≈⟨ assoc ⟩
    φ ∘ id ⊗₁ x ∘ ψ                               ∎
