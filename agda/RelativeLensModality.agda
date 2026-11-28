{-# OPTIONS --without-K --safe #-}

-- The relative lens–modality theorem.
--
-- Abstract base change along a map f : X → Y.
--
--     B           the linear types over Y: a closed monoidal category
--                 (no symmetry, nothing cartesian)
--     E           the linear types over X: any category
--     f^* ⊣ f_*   pullback and dependent product
--     ρ           a natural retraction of the unit  K ⇒ f_* f^* K
--                 (it exists whenever f has a section: SectionRetraction)
--
-- The view is   Q_f = f_* f^* unit   ("the fibres of f, as a linear type
-- over Y").  The unit of the adjunction and ρ, at the monoidal unit, make
-- the unit a retract of Q_f, which is all the lens side needs.
--
-- Theorem.  If idempotents split in B:
--
--   (1) an optic  p : S ⇸ Q_f  in B is lawful (Riley) iff it is of
--       constant-complement form  S ≅ K ⊗ Q_f ;
--   (2) every coalgebra of the necessity comonad □_f = f^* f_* on E is
--       isomorphic to f^* K, and maps of coalgebras are maps of the K's;
--   (3) the two are exchanged by passing through the complement K.
--
-- The absolute statements are the case Y = 1:
--   * X a set W with a point           (Families, LensModality)
--   * X a category or groupoid J with an object   (Diagrams, DiagramLens)

open import Level
open import Categories.Category using (Category; _[_≈_]; _[_∘_])
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)
open import Categories.Functor using (Functor; _∘F_) renaming (id to idF)
open import Categories.Adjoint using (Adjoint; _⊣_)
open import Categories.NaturalTransformation using (NaturalTransformation)

module RelativeLensModality
  {o ℓ e o′ ℓ′ e′} {B : Category o ℓ e} {M : Monoidal B} (Cl : Closed M)
  {E : Category o′ ℓ′ e′} {f^* : Functor B E} {f_* : Functor E B}
  (adj : f^* ⊣ f_*)
  (ρ : NaturalTransformation (f_* ∘F f^*) idF)
  (ρ-retraction : ∀ {K} →
     B [ B [ NaturalTransformation.η ρ K ∘ NaturalTransformation.η (Adjoint.unit adj) K ]
       ≈ Category.id B ])
  where

open import Data.Product using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Categories.Functor.Properties using (Full; Faithful; EssentiallySurjective)
import Categories.Morphism.Idempotent as Idem

open Category B
open Closed Cl using (unit; _⊗₀_)

private
  module f^* = Functor f^*
  module f_* = Functor f_*
  module Adj = Adjoint adj
  module ρ   = NaturalTransformation ρ

------------------------------------------------------------------------
-- The view: the fibres of f

Q_f : Obj
Q_f = f_*.F₀ (f^*.F₀ unit)

pt : unit ⇒ Q_f
pt = Adj.unit.η unit

copt : Q_f ⇒ unit
copt = ρ.η unit

copt∘pt : copt ∘ pt ≈ id
copt∘pt = ρ-retraction

------------------------------------------------------------------------
-- The two sides

import LinearOptic Cl Q_f as Optics
import OpticComplement Cl Q_f pt copt copt∘pt as Complement
import SplitUnitComonadicity adj ρ ρ-retraction as Necessity

module Opt = Optics
module OC  = Complement
module Nec = Necessity

SplitIdempotents : Set (o ⊔ ℓ ⊔ e)
SplitIdempotents = ∀ {A} (f : A ⇒ A) → f ∘ f ≈ f → Idem.IsSplitIdempotent B f

------------------------------------------------------------------------
-- The theorem

-- (2), unconditional part: K ↦ f^* K is full and faithful into □_f-coalgebras
pullback-full : Full Nec.Comparison
pullback-full = Nec.Comparison-full

pullback-faithful : Faithful Nec.Comparison
pullback-faithful = Nec.Comparison-faithful

module _ (splits : SplitIdempotents) where

  -- (1) lawful optics with view Q_f are constant-complement, and conversely
  lawful⇒constant-complement : ∀ {S} (p : Opt.PreOptic S) → Opt.Lawful p → OC.ConstantComplement p
  lawful⇒constant-complement = OC.lawful⇒constant-complement splits

  constant-complement⇒lawful : ∀ {S} {p : Opt.PreOptic S} → OC.ConstantComplement p → Opt.Lawful p
  constant-complement⇒lawful = OC.constant-complement⇒lawful

  -- (2) every □_f-coalgebra is a pulled-back type
  pullback-esssurj : EssentiallySurjective Nec.Comparison
  pullback-esssurj = Nec.Comparison-esssurj (Nec.IdempotentsSplit⇒Descent splits)

  -- (3) the exchange, through the complement
  optic⇒coalgebra : ∀ {S} (p : Opt.PreOptic S) → Opt.Lawful p → Nec.Comodule
  optic⇒coalgebra p law =
    Functor.F₀ Nec.Comparison
      (OC.ConstantComplement.complement (lawful⇒constant-complement p law))

  coalgebra⇒optic : Nec.Comodule →
                    Σ[ S ∈ Obj ] Σ[ p ∈ Opt.PreOptic S ] Opt.Lawful p
  coalgebra⇒optic X =
      K ⊗₀ Q_f
    , Opt.optic id id
    , Opt.inverse⇒lawful id id identity² identity²
    where K = proj₁ (pullback-esssurj X)
