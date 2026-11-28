{-# OPTIONS --without-K --safe #-}

-- Lawful linear lenses and possibility-algebras, with matching state objects.
--
-- This is the coproduct-side companion of LensModality.  It closes the gap
-- left there: here the state object of the lens IS the total type of the
-- corresponding dependent type, by the projection formula.
--
-- Setting.  B closed monoidal, W a type with a point w₀, B has W-indexed
-- coproducts (taken as indexed products in B.op), idempotents split in B.
--
--     Q = ∐_W unit
--
--   (lens)      lawful linear lenses with view Q  (costate coalgebras);
--   (modality)  algebras  a : ∀ w → ∐_W H ⇒ H w  of the possibility monad
--               ◊ = p^* p_! on W-dependent types, where p_! = ∐_W.
--
-- Theorem.
--   * Every lawful lens with view Q is isomorphic to K ⊗ Q.     (lens-esssurj)
--   * Every ◊-algebra (H , a) has H w ≅ K for all w.            (◊-constant)
--   * With a symmetry, K ⊗ Q ≅ ∐_W K: the state object of the
--     lens with complement K is the total type p_! p^* K of the
--     constant family on K.                                     (state≅total)
--
-- The ◊ side is obtained by running the necessity development (Families)
-- in the opposite category: a necessity-coalgebra in B.op is a
-- possibility-algebra in B.

open import Level
open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)
import Categories.Object.Product.Indexed as IP

module LensPossibility
  {o ℓ e i} {B : Category o ℓ e} {M : Monoidal B} (Cl : Closed M)
  (W : Set i) (w₀ : W)
  (coprod : ∀ (H : W → Category.Obj B) → IP.IndexedProductOf (Category.op B) H)
  where

open import Data.Product using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Categories.Functor using (Functor)
open import Categories.Functor.Properties using (EssentiallySurjective)
open import Categories.Category.Monoidal.Symmetric M using (Symmetric)
import Categories.Morphism as Mor
import Categories.Morphism.Idempotent as Idem

open Category B
open Closed Cl using (unit; _⊗₀_)

import Projection Cl W coprod as Proj
open Proj using (∐; ι; copair; copair-ι; Q)

private
  module MB = Mor B

------------------------------------------------------------------------
-- The view has the unit as a retract

pt : unit ⇒ Q
pt = ι (λ _ → unit) w₀

copt : Q ⇒ unit
copt = copair (λ _ → unit) (λ _ → id)

copt∘pt : copt ∘ pt ≈ id
copt∘pt = copair-ι (λ _ → unit) _ w₀

------------------------------------------------------------------------
-- The two sides

import LinearCostate Cl Q pt copt copt∘pt as Lens
import Families (Category.op B) W coprod as Dual

module Pos = Dual.Pointed w₀

SplitIdempotents : Set (o ⊔ ℓ ⊔ e)
SplitIdempotents = ∀ {A} (f : A ⇒ A) → f ∘ f ≈ f → Idem.IsSplitIdempotent B f

private
  -- idempotents split in B.op as soon as they split in B
  op-splits : SplitIdempotents → Pos.IdempotentsSplit
  op-splits splits f idem = record
    { obj      = s.obj
    ; retract  = s.section
    ; section  = s.retract
    ; retracts = s.retracts
    ; splits   = s.splits
    }
    where module s = Idem.IsSplitIdempotent (splits f idem)

------------------------------------------------------------------------
-- Possibility-algebras, stated in B

record ◊-Algebra : Set (o ⊔ ℓ ⊔ e ⊔ i) where
  field
    H         : W → Obj
    a         : ∀ w → ∐ H ⇒ H w
    unit-law  : ∀ w → a w ∘ ι H w ≈ id
    assoc-law : ∀ w → a w ∘ copair (λ _ → ∐ H) (λ w′ → ι H w′ ∘ a w′)
                      ≈ a w ∘ copair (λ _ → ∐ H) (λ _ → id)

-- a ◊-algebra in B is a necessity-coalgebra in B.op
pack : ◊-Algebra → Pos.□-Coalgebra
pack X = record
  { A        = H
  ; coaction = a
  ; commute  = assoc-law
  ; identity = unit-law
  }
  where open ◊-Algebra X

------------------------------------------------------------------------
-- The theorem

module _ (splits : SplitIdempotents) where

  -- lenses: every lawful lens with view Q is K ⊗ Q
  lens-esssurj : EssentiallySurjective Lens.ConstantComplement
  lens-esssurj = Lens.lawful⇒constant-complement splits

  -- possibility: every ◊-algebra is a constant family
  ◊-constant : (X : ◊-Algebra) →
               let open ◊-Algebra X in
               Σ[ K ∈ Obj ] (∀ w → H w MB.≅ K)
  ◊-constant X =
    let fact = Pos.Constant-esssurj (Pos.IdempotentsSplit⇒Descent (op-splits splits)) (pack X)
        K    = proj₁ fact
        iso  = proj₂ fact
        module iso = Mor._≅_ iso
    in K , λ w → record
         { from = Pos.□-Hom.arr iso.from w
         ; to   = Pos.□-Hom.arr iso.to w
         ; iso  = record { isoˡ = iso.isoʳ w ; isoʳ = iso.isoˡ w }
         }

------------------------------------------------------------------------
-- State object = total type

module _ (Sym : Symmetric) where

  -- the state object of the constant-complement lens on K is ∐_W K
  state≅total : ∀ K → Lens.LawfulLinearLens.A (Functor.F₀ Lens.ConstantComplement K)
                      MB.≅ ∐ (λ _ → K)
  state≅total K = MB.≅.sym (Proj.total≅lens-state Sym K)
