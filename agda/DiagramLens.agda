{-# OPTIONS --without-K --safe #-}

-- Lawful linear optics over a groupoid of worlds, and gauge invariance.
--
-- The lens–modality theorem with the context a CATEGORY J (in particular
-- a groupoid: configurations and the gauge transformations between them)
-- instead of a set.  B is closed monoidal with J-shaped limits and split
-- idempotents; J has an object j₀.
--
--     Q_J = lim_J (Δ unit)
--
-- This is the instance of RelativeLensModality for the adjunction Δ ⊣ lim
-- of Diagrams.
--
-- Theorem.
--   (1) An optic p : S ⇸ Q_J is lawful iff S ≅ K ⊗ Q_J.
--   (2) Every □_J-coalgebra on a J-dependent type is a constant diagram.
--   (3) The two are exchanged through the complement K.
--   (4) Gauge invariance: on any □_J-coalgebra, transport along paths of J
--       is path-independent and every loop acts as the identity.
--
-- (4) is the formal content of "a lawful observer cannot see gauge": the
-- J-dependent type attached to a lawful optic has trivial holonomy.

open import Level
open import Categories.Category using (Category; _[_,_])
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)
open import Categories.Functor using (Functor)
import Categories.Diagram.Limit as Lim

module DiagramLens
  {o ℓ e o′ ℓ′ e′} {B : Category o ℓ e} {M : Monoidal B} (Cl : Closed M)
  (J : Category o′ ℓ′ e′) (j₀ : Category.Obj J)
  (lims : ∀ (F : Functor J B) → Lim.Limit F)
  where

open Category B

import Diagrams B J lims as Dia
module Pt = Dia.Pointed j₀

import RelativeLensModality Cl Dia.Δ⊣lim Pt.ρ Pt.ρ-retraction as Rel
open Rel public
  using ( Q_f; SplitIdempotents
        ; lawful⇒constant-complement; constant-complement⇒lawful
        ; pullback-full; pullback-faithful; pullback-esssurj
        ; optic⇒coalgebra; coalgebra⇒optic
        ; module Opt; module OC )

------------------------------------------------------------------------
-- Gauge invariance of the dependent type attached to a lawful optic

module _ (splits : SplitIdempotents) {S : Obj} (p : Opt.PreOptic S) (law : Opt.Lawful p) where
  private
    X = optic⇒coalgebra splits p law
    H = Pt.□-Coalgebra.A X

  -- the J-dependent type of a lawful optic
  dependent-type : Functor J B
  dependent-type = H

  path-independent : ∀ {j j′} (u v : J [ j , j′ ]) → Functor.F₁ H u ≈ Functor.F₁ H v
  path-independent = Pt.coalgebra-path-independent X

  loops-trivial : ∀ {j} (u : J [ j , j ]) → Functor.F₁ H u ≈ id
  loops-trivial = Pt.coalgebra-loops-trivial X
