{-# OPTIONS --without-K --safe #-}

-- Views factor through shape, on the push-forward side.
--
-- ShapeView treats the view  lim_J (Δ K) = p_* p^* K.  The classical
-- structure of ClassicalStructure and the composition theorem of
-- ContextComposition live on the other side, with the view
--
--     colim_J (Δ K)                    (p_! p^* K).
--
-- This file is ShapeView applied to the opposite categories:
--
--     colim_J (Δ K)  ≅  ∐_W K
--
-- whenever W presents the pieces of J.  For K = unit the right-hand side
-- is F W = ∐_W unit, the comonoid whose copyable points are the pieces.
-- So what a context contributes to an observation is a classical type:
-- the free object on its set of pieces.
--
-- Colimits in B are taken as limits in the opposite category, as
-- coproducts are in Projection.

open import Level
open import Categories.Category using (Category; _[_,_])
open import Categories.Functor using (Functor)
import Categories.Diagram.Limit as Lim
import Categories.Object.Product.Indexed as IP
open import Relation.Binary.PropositionalEquality using (_≡_; sym)

module ShapeViewDual
  {o ℓ e o′ ℓ′ e′ i} (B : Category o ℓ e) (J : Category o′ ℓ′ e′)
  (colims : ∀ (F : Functor (Category.op J) (Category.op B)) → Lim.Limit F)
  (W : Set i)
  (comp      : Category.Obj J → W)
  (comp-resp : ∀ {j j′} → J [ j , j′ ] → comp j ≡ comp j′)
  (rep       : W → Category.Obj J)
  (comp-rep  : ∀ w → comp (rep w) ≡ w)
  (conn      : ∀ j → J [ j , rep (comp j) ])
  (coprod : ∀ (H : W → Category.Obj B) → IP.IndexedProductOf (Category.op B) H)
  where

import Categories.Morphism as Mor
import ShapeView

open Category B

private
  module MB = Mor B
  module Dual = ShapeView (Category.op B) (Category.op J) colims W
                  comp (λ u → sym (comp-resp u)) rep comp-rep conn coprod

module _ (K : Obj) where

  -- colim_J (Δ K)
  coview : Obj
  coview = Dual.view K

  -- ∐_W K
  shape-coview : Obj
  shape-coview = Dual.shape-view K

  coview≅shape-coview : coview MB.≅ shape-coview
  coview≅shape-coview = record
    { from = Dual.shape⇒view K
    ; to   = Dual.view⇒shape K
    ; iso  = record
      { isoˡ = Mor._≅_.isoˡ (Dual.view≅shape-view K)
      ; isoʳ = Mor._≅_.isoʳ (Dual.view≅shape-view K)
      }
    }
