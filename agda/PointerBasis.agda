{-# OPTIONS --without-K --safe #-}

-- Pointer structures and lawful lenses.
--
-- Setting: a closed monoidal category B with W-indexed coproducts; the
-- view Q = ∐_W unit with its classical structure (ClassicalStructure).
--
-- Two ways a state type S can be "read out" in terms of the outcomes W:
--
--   * a pointer structure: a W-dependent type H with total type S.  Its
--     pointer coaction  S ⇒ S ⊗ Q  measures the outcome and keeps the
--     state;
--   * a lawful lens with view Q, i.e. (OpticComplement) a decomposition
--     S ≅ K ⊗ Q.
--
-- This file relates them.
--
--   1. Every optic p : S ⇸ Q has an instrument  S ⇒ S ⊗ Q : get the view,
--      copy it with δ, put one copy back.  It is well defined on optics.
--      For a constant-complement optic it is the cofree coaction on K ⊗ Q
--      transported to S (lens⇒cofree).
--
--   2. Uniformity.  If the pointer coaction of a W-dependent type H is the
--      instrument of a constant-complement optic with complement K, then
--      every fibre H w is isomorphic to K (lens⇒uniform).  Conversely, in
--      the symmetric case, if every fibre is isomorphic to K then ∐_W H
--      carries a constant-complement optic with complement K whose
--      instrument is the pointer coaction of H (uniform⇒lens).
--      So the pointer structures that are lawful lenses are exactly the
--      uniform ones.  A pointer structure with fibres of different sizes is
--      not the instrument of any lawful lens.
--
--      The forward direction needs coordinates on the coproducts
--      (Coordinates below): projections onto the summands, compatible with
--      the pointer coaction.  They exist whenever B has zero morphisms and
--      W has decidable equality (PointerCoordinates).
--
--   3. No basis is selected.  Every isomorphism b : S ≅ Q is a lawful lens
--      with trivial complement, whatever b is (basis-lawful), and its
--      instrument is the copy map of that basis, (b⁻¹ ⊗ id) ∘ δ ∘ b
--      (basis-instrument).  Lawful lenses are closed under composing with
--      any automorphism of the view (rebase-cc).  The lens laws therefore
--      hold for every basis alike; what distinguishes one basis from
--      another is the classical structure δ on the view, that is, the
--      classical context W.

open import Level
open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)
import Categories.Object.Product.Indexed as IP

module PointerBasis
  {o ℓ e i} {B : Category o ℓ e} {M : Monoidal B} (Cl : Closed M)
  (W : Set i)
  (coprod : ∀ (H : W → Category.Obj B) → IP.IndexedProductOf (Category.op B) H)
  where

open import Data.Product using (Σ; _,_)
open import Categories.Adjoint using (Adjoint)
open import Categories.Category.Monoidal.Symmetric M using (Symmetric)
import Categories.Morphism as Mor

open Category B
open Closed Cl
open import Categories.Category.Monoidal.Reasoning M
open import Categories.Morphism.Reasoning B
open import MonoidalCoherence M
  using (⊗id-inverse; triangle-inv; coherence-inv₁; ρ⇐-⊗unit)

import Projection Cl W coprod as Proj
open import ClassicalStructure Cl W coprod
  using (∐; ι; copair; copair-ι; jointly-epic; Q; pt; δ; ε; δ-pt; ε-pt;
         δ-counitˡ; pointer; pointer-ι)
import LinearOptic Cl Q as Opt
import OpticComposition Cl as OC
import OpticComplement

private
  module MB = Mor B
  module Adj = Adjoint (adjoint {Q})

  ev : ∀ {S} → [ Q , S ]₀ ⊗₀ Q ⇒ S
  ev {S} = Adj.counit.η S

  α⇐ : ∀ {X Y Z} → X ⊗₀ (Y ⊗₀ Z) ⇒ (X ⊗₀ Y) ⊗₀ Z
  α⇐ = associator.to

  λ⇐ : ∀ {X} → X ⇒ unit ⊗₀ X
  λ⇐ = unitorˡ.to

  ρ⇒ : ∀ {X} → X ⊗₀ unit ⇒ X
  ρ⇒ = unitorʳ.from

  ρ⇐ : ∀ {X} → X ⇒ X ⊗₀ unit
  ρ⇐ = unitorʳ.to

------------------------------------------------------------------------
-- Coactions of Q

Coaction : Obj → Set ℓ
Coaction S = S ⇒ S ⊗₀ Q

IsCoactionMap : ∀ {S S′} → Coaction S → Coaction S′ → S ⇒ S′ → Set e
IsCoactionMap c c′ g = c′ ∘ g ≈ g ⊗₁ id ∘ c

-- the cofree coaction: copy the view
cofree : ∀ K → Coaction (K ⊗₀ Q)
cofree K = α⇐ ∘ id ⊗₁ δ

private
  -- copying a point of the view
  copy-slice : ∀ {K} w →
    (α⇐ ∘ id ⊗₁ δ) ∘ id {K} ⊗₁ pt w ≈ (id ⊗₁ pt w) ⊗₁ pt w ∘ ρ⇐ ⊗₁ id
  copy-slice w = begin
    (α⇐ ∘ id ⊗₁ δ) ∘ id ⊗₁ pt w
      ≈⟨ pullʳ (⟺ split₂ˡ ○ (refl⟩⊗⟨ δ-pt w) ○ split₂ˡ) ⟩
    α⇐ ∘ id ⊗₁ (pt w ⊗₁ pt w) ∘ id ⊗₁ λ⇐
      ≈⟨ pullˡ assoc-commute-to ⟩
    ((id ⊗₁ pt w) ⊗₁ pt w ∘ α⇐) ∘ id ⊗₁ λ⇐
      ≈⟨ pullʳ triangle-inv ⟩
    (id ⊗₁ pt w) ⊗₁ pt w ∘ ρ⇐ ⊗₁ id ∎

------------------------------------------------------------------------
-- 1. The instrument of an optic

instrument : ∀ {S} → Opt.PreOptic S → Coaction S
instrument p = ev ⊗₁ id ∘ α⇐ ∘ id ⊗₁ δ ∘ Opt.lens p

instrument-resp : ∀ {S} {p p′ : Opt.PreOptic S} → p Opt.∼ p′ →
                  instrument p ≈ instrument p′
instrument-resp p∼ = refl⟩∘⟨ refl⟩∘⟨ refl⟩∘⟨ Opt.lens-resp p∼

instrument-optic : ∀ {S K} (l : S ⇒ K ⊗₀ Q) (r : K ⊗₀ Q ⇒ S) →
                   instrument (Opt.optic l r) ≈ r ⊗₁ id ∘ α⇐ ∘ id ⊗₁ δ ∘ l
instrument-optic l r = begin
  ev ⊗₁ id ∘ α⇐ ∘ id ⊗₁ δ ∘ Opt.Λ r ⊗₁ id ∘ l
    ≈⟨ refl⟩∘⟨ refl⟩∘⟨ pullˡ (⟺ serialize₂₁ ○ serialize₁₂) ⟩
  ev ⊗₁ id ∘ α⇐ ∘ (Opt.Λ r ⊗₁ id ∘ id ⊗₁ δ) ∘ l
    ≈⟨ refl⟩∘⟨ refl⟩∘⟨ assoc ⟩
  ev ⊗₁ id ∘ α⇐ ∘ Opt.Λ r ⊗₁ id ∘ id ⊗₁ δ ∘ l
    ≈⟨ refl⟩∘⟨ pullˡ ((refl⟩∘⟨ (refl⟩⊗⟨ ⟺ ⊗.identity)) ○ assoc-commute-to) ⟩
  ev ⊗₁ id ∘ ((Opt.Λ r ⊗₁ id) ⊗₁ id ∘ α⇐) ∘ id ⊗₁ δ ∘ l
    ≈⟨ refl⟩∘⟨ assoc ⟩
  ev ⊗₁ id ∘ (Opt.Λ r ⊗₁ id) ⊗₁ id ∘ α⇐ ∘ id ⊗₁ δ ∘ l
    ≈⟨ pullˡ (⟺ split₁ˡ ○ (Adj.RLadjunct≈id ⟩⊗⟨refl)) ⟩
  r ⊗₁ id ∘ α⇐ ∘ id ⊗₁ δ ∘ l ∎

module _ {S} {p : Opt.PreOptic S} (cc : Opt.ConstantComplement p) where
  open Opt.ConstantComplement cc

  cc-instrument : instrument p ≈ r ⊗₁ id ∘ α⇐ ∘ id ⊗₁ δ ∘ l
  cc-instrument = instrument-resp represents ○ instrument-optic l r

  -- the instrument of a constant-complement optic is the cofree coaction
  lens⇒cofree : IsCoactionMap (instrument p) (cofree complement) l
  lens⇒cofree = ⟺ (begin
    l ⊗₁ id ∘ instrument p                    ≈⟨ refl⟩∘⟨ cc-instrument ⟩
    l ⊗₁ id ∘ r ⊗₁ id ∘ α⇐ ∘ id ⊗₁ δ ∘ l      ≈⟨ cancelˡ (⊗id-inverse l∘r) ⟩
    α⇐ ∘ id ⊗₁ δ ∘ l                          ≈⟨ sym-assoc ⟩
    (α⇐ ∘ id ⊗₁ δ) ∘ l                        ∎)

------------------------------------------------------------------------
-- 2. Uniformity

-- Coordinates on the coproducts: projections onto the summands that are
-- compatible with the pointer coaction.
record Coordinates (H : W → Obj) : Set (i ⊔ ℓ ⊔ e) where
  field
    π      : ∀ w → Q ⇒ unit
    π-pt   : ∀ w → π w ∘ pt w ≈ id
    proj   : ∀ w → ∐ H ⇒ H w
    proj-ι : ∀ w → proj w ∘ ι H w ≈ id
    local  : ∀ w → ι H w ∘ proj w ≈ ρ⇒ ∘ id ⊗₁ π w ∘ pointer H

module Uniform
  (H : W → Obj) (coords : Coordinates H) (K : Obj)
  (g : ∐ H ⇒ K ⊗₀ Q) (h : K ⊗₀ Q ⇒ ∐ H)
  (hg : h ∘ g ≈ id) (gh : g ∘ h ≈ id)
  (g-map : IsCoactionMap (pointer H) (cofree K) g)
  where
  open Coordinates coords

  private
    -- the w-th slice of K ⊗ Q
    k : ∀ w → K ⇒ K ⊗₀ Q
    k w = id ⊗₁ pt w ∘ ρ⇐

  fibre⇒ : ∀ w → H w ⇒ K
  fibre⇒ w = ρ⇒ ∘ id ⊗₁ ε ∘ g ∘ ι H w

  fibre⇐ : ∀ w → K ⇒ H w
  fibre⇐ w = proj w ∘ h ∘ k w

  private
    collapse : (ρ⇒ ∘ id ⊗₁ ε) ⊗₁ id ∘ α⇐ ∘ id ⊗₁ δ ≈ id {K ⊗₀ Q}
    collapse = begin
      (ρ⇒ ∘ id ⊗₁ ε) ⊗₁ id ∘ α⇐ ∘ id ⊗₁ δ
        ≈⟨ split₁ˡ ⟩∘⟨refl ⟩
      (ρ⇒ ⊗₁ id ∘ (id ⊗₁ ε) ⊗₁ id) ∘ α⇐ ∘ id ⊗₁ δ
        ≈⟨ assoc ⟩
      ρ⇒ ⊗₁ id ∘ (id ⊗₁ ε) ⊗₁ id ∘ α⇐ ∘ id ⊗₁ δ
        ≈⟨ refl⟩∘⟨ pullˡ (⟺ assoc-commute-to) ⟩
      ρ⇒ ⊗₁ id ∘ (α⇐ ∘ id ⊗₁ (ε ⊗₁ id)) ∘ id ⊗₁ δ
        ≈⟨ refl⟩∘⟨ pullʳ (⟺ split₂ˡ ○ (refl⟩⊗⟨ δ-counitˡ)) ⟩
      ρ⇒ ⊗₁ id ∘ α⇐ ∘ id ⊗₁ λ⇐
        ≈⟨ refl⟩∘⟨ triangle-inv ⟩
      ρ⇒ ⊗₁ id ∘ ρ⇐ ⊗₁ id
        ≈⟨ ⊗id-inverse unitorʳ.isoʳ ⟩
      id ∎

    -- a coaction map sends the w-th summand into the w-th slice
    slice : ∀ w → g ∘ ι H w ≈ fibre⇒ w ⊗₁ pt w ∘ ρ⇐
    slice w = begin
      g ∘ ι H w
        ≈⟨ introˡ collapse ⟩
      ((ρ⇒ ∘ id ⊗₁ ε) ⊗₁ id ∘ α⇐ ∘ id ⊗₁ δ) ∘ g ∘ ι H w
        ≈⟨ assoc ○ (refl⟩∘⟨ sym-assoc) ⟩
      (ρ⇒ ∘ id ⊗₁ ε) ⊗₁ id ∘ ((α⇐ ∘ id ⊗₁ δ) ∘ g) ∘ ι H w
        ≈⟨ refl⟩∘⟨ (g-map ⟩∘⟨refl) ⟩
      (ρ⇒ ∘ id ⊗₁ ε) ⊗₁ id ∘ (g ⊗₁ id ∘ pointer H) ∘ ι H w
        ≈⟨ refl⟩∘⟨ pullʳ (pointer-ι H w) ⟩
      (ρ⇒ ∘ id ⊗₁ ε) ⊗₁ id ∘ g ⊗₁ id ∘ ι H w ⊗₁ pt w ∘ ρ⇐
        ≈⟨ refl⟩∘⟨ pullˡ (⟺ ⊗-distrib-over-∘ ○ (refl⟩⊗⟨ identityˡ)) ⟩
      (ρ⇒ ∘ id ⊗₁ ε) ⊗₁ id ∘ (g ∘ ι H w) ⊗₁ pt w ∘ ρ⇐
        ≈⟨ pullˡ (⟺ ⊗-distrib-over-∘ ○ (assoc ⟩⊗⟨ identityˡ)) ⟩
      fibre⇒ w ⊗₁ pt w ∘ ρ⇐ ∎

    -- the inverse of a coaction isomorphism is a coaction map
    h-map : IsCoactionMap (cofree K) (pointer H) h
    h-map = begin
      pointer H ∘ h                              ≈⟨ introˡ (⊗id-inverse hg) ⟩
      (h ⊗₁ id ∘ g ⊗₁ id) ∘ pointer H ∘ h        ≈⟨ assoc ○ (refl⟩∘⟨ sym-assoc) ⟩
      h ⊗₁ id ∘ (g ⊗₁ id ∘ pointer H) ∘ h        ≈⟨ refl⟩∘⟨ (⟺ g-map ⟩∘⟨refl) ⟩
      h ⊗₁ id ∘ (cofree K ∘ g) ∘ h               ≈⟨ refl⟩∘⟨ cancelʳ gh ⟩
      h ⊗₁ id ∘ cofree K                         ∎

    cofree-k : ∀ w → cofree K ∘ k w ≈ k w ⊗₁ pt w ∘ ρ⇐
    cofree-k w = begin
      (α⇐ ∘ id ⊗₁ δ) ∘ id ⊗₁ pt w ∘ ρ⇐           ≈⟨ pullˡ (copy-slice w) ⟩
      ((id ⊗₁ pt w) ⊗₁ pt w ∘ ρ⇐ ⊗₁ id) ∘ ρ⇐     ≈⟨ ⟺ split₁ʳ ⟩∘⟨refl ⟩
      (id ⊗₁ pt w ∘ ρ⇐) ⊗₁ pt w ∘ ρ⇐             ∎

    -- the image of the w-th slice is homogeneous of degree w ...
    homogeneous : ∀ w → pointer H ∘ h ∘ k w ≈ (h ∘ k w) ⊗₁ pt w ∘ ρ⇐
    homogeneous w = begin
      pointer H ∘ h ∘ k w                ≈⟨ pullˡ h-map ⟩
      (h ⊗₁ id ∘ cofree K) ∘ k w         ≈⟨ pullʳ (cofree-k w) ⟩
      h ⊗₁ id ∘ k w ⊗₁ pt w ∘ ρ⇐         ≈⟨ pullˡ (⟺ ⊗-distrib-over-∘ ○ (refl⟩⊗⟨ identityˡ)) ⟩
      (h ∘ k w) ⊗₁ pt w ∘ ρ⇐             ∎

    -- ... hence lies in the w-th summand
    in-summand : ∀ w → ι H w ∘ fibre⇐ w ≈ h ∘ k w
    in-summand w = begin
      ι H w ∘ proj w ∘ h ∘ k w
        ≈⟨ pullˡ (local w) ⟩
      (ρ⇒ ∘ id ⊗₁ π w ∘ pointer H) ∘ h ∘ k w
        ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
      ρ⇒ ∘ id ⊗₁ π w ∘ pointer H ∘ h ∘ k w
        ≈⟨ refl⟩∘⟨ refl⟩∘⟨ homogeneous w ⟩
      ρ⇒ ∘ id ⊗₁ π w ∘ (h ∘ k w) ⊗₁ pt w ∘ ρ⇐
        ≈⟨ refl⟩∘⟨ pullˡ (⟺ ⊗-distrib-over-∘ ○ (identityˡ ⟩⊗⟨ π-pt w)) ⟩
      ρ⇒ ∘ (h ∘ k w) ⊗₁ id ∘ ρ⇐
        ≈⟨ pullˡ unitorʳ-commute-from ⟩
      ((h ∘ k w) ∘ ρ⇒) ∘ ρ⇐
        ≈⟨ cancelʳ unitorʳ.isoʳ ⟩
      h ∘ k w ∎

    k∘fibre⇒ : ∀ w → k w ∘ fibre⇒ w ≈ g ∘ ι H w
    k∘fibre⇒ w = begin
      (id ⊗₁ pt w ∘ ρ⇐) ∘ fibre⇒ w          ≈⟨ pullʳ unitorʳ-commute-to ⟩
      id ⊗₁ pt w ∘ fibre⇒ w ⊗₁ id ∘ ρ⇐      ≈⟨ pullˡ (⟺ serialize₂₁) ⟩
      fibre⇒ w ⊗₁ pt w ∘ ρ⇐                 ≈⟨ ⟺ (slice w) ⟩
      g ∘ ι H w                             ∎

    ⇐∘⇒ : ∀ w → fibre⇐ w ∘ fibre⇒ w ≈ id
    ⇐∘⇒ w = begin
      (proj w ∘ h ∘ k w) ∘ fibre⇒ w         ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
      proj w ∘ h ∘ k w ∘ fibre⇒ w           ≈⟨ refl⟩∘⟨ refl⟩∘⟨ k∘fibre⇒ w ⟩
      proj w ∘ h ∘ g ∘ ι H w                ≈⟨ refl⟩∘⟨ cancelˡ hg ⟩
      proj w ∘ ι H w                        ≈⟨ proj-ι w ⟩
      id                                    ∎

    ⇒∘⇐ : ∀ w → fibre⇒ w ∘ fibre⇐ w ≈ id
    ⇒∘⇐ w = begin
      (ρ⇒ ∘ id ⊗₁ ε ∘ g ∘ ι H w) ∘ fibre⇐ w
        ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ○ (refl⟩∘⟨ refl⟩∘⟨ assoc) ⟩
      ρ⇒ ∘ id ⊗₁ ε ∘ g ∘ ι H w ∘ fibre⇐ w
        ≈⟨ refl⟩∘⟨ refl⟩∘⟨ refl⟩∘⟨ in-summand w ⟩
      ρ⇒ ∘ id ⊗₁ ε ∘ g ∘ h ∘ k w
        ≈⟨ refl⟩∘⟨ refl⟩∘⟨ cancelˡ gh ⟩
      ρ⇒ ∘ id ⊗₁ ε ∘ id ⊗₁ pt w ∘ ρ⇐
        ≈⟨ refl⟩∘⟨ cancelˡ (⟺ split₂ˡ ○ (refl⟩⊗⟨ ε-pt w) ○ ⊗.identity) ⟩
      ρ⇒ ∘ ρ⇐
        ≈⟨ unitorʳ.isoʳ ⟩
      id ∎

  fibres-constant : ∀ w → H w MB.≅ K
  fibres-constant w = record
    { from = fibre⇒ w
    ; to   = fibre⇐ w
    ; iso  = record { isoˡ = ⇐∘⇒ w ; isoʳ = ⇒∘⇐ w }
    }

module _ (H : W → Obj) (coords : Coordinates H) where

  -- a pointer structure that is the instrument of a constant-complement
  -- optic has all fibres isomorphic to the complement
  lens⇒uniform : ∀ (p : Opt.PreOptic (∐ H)) (cc : Opt.ConstantComplement p) →
                 instrument p ≈ pointer H →
                 ∀ w → H w MB.≅ Opt.ConstantComplement.complement cc
  lens⇒uniform p cc eq =
    Uniform.fibres-constant H coords complement l r r∘l l∘r
      (lens⇒cofree cc ○ (refl⟩∘⟨ eq))
    where open Opt.ConstantComplement cc

  -- the same for lawful optics, when W is inhabited and idempotents split
  module _ (w₀ : W) (splits : OC.SplitIdempotents) where
    private
      module Thm = OpticComplement Cl Q (pt w₀) ε (ε-pt w₀)

    lawful⇒uniform : ∀ (p : Opt.PreOptic (∐ H)) → Opt.Lawful p →
                     instrument p ≈ pointer H →
                     Σ Obj (λ K → ∀ w → H w MB.≅ K)
    lawful⇒uniform p law eq =
      Opt.ConstantComplement.complement cc , lens⇒uniform p cc eq
      where cc = Thm.lawful⇒constant-complement splits p law

-- Conversely, with a symmetry: a uniform pointer structure is the
-- instrument of a constant-complement optic.
module _ (Sym : Symmetric) (H : W → Obj) (K : Obj) (φ : ∀ w → H w MB.≅ K) where
  open Symmetric Sym using (module braiding)
  private
    module φ w = MB._≅_ (φ w)
    module τ = MB._≅_ (Proj.total≅lens-state Sym K)

    cK : W → Obj
    cK _ = K

    -- some isomorphism K ≅ K ⊗ unit (it is ρ⁻¹, but that is not needed)
    j : K ⇒ K ⊗₀ unit
    j = braiding.⇒.η (unit , K) ∘ λ⇐

    τ-ι : ∀ w → τ.from ∘ ι cK w ≈ id ⊗₁ pt w ∘ j
    τ-ι w = begin
      (braiding.⇒.η (Q , K) ∘ Proj.to-tensor K) ∘ ι cK w   ≈⟨ pullʳ (copair-ι cK _ w) ⟩
      braiding.⇒.η (Q , K) ∘ pt w ⊗₁ id ∘ λ⇐               ≈⟨ pullˡ (braiding.⇒.commute (pt w , id)) ⟩
      (id ⊗₁ pt w ∘ braiding.⇒.η (unit , K)) ∘ λ⇐          ≈⟨ assoc ⟩
      id ⊗₁ pt w ∘ j                                       ∎

    Φ : ∐ H ⇒ ∐ cK
    Φ = copair H (λ w → ι cK w ∘ φ.from w)

    Φ⁻¹ : ∐ cK ⇒ ∐ H
    Φ⁻¹ = copair cK (λ w → ι H w ∘ φ.to w)

    Φ⁻¹Φ : Φ⁻¹ ∘ Φ ≈ id
    Φ⁻¹Φ = jointly-epic H _ _ (λ w → begin
      (Φ⁻¹ ∘ Φ) ∘ ι H w                 ≈⟨ pullʳ (copair-ι H _ w) ⟩
      Φ⁻¹ ∘ ι cK w ∘ φ.from w           ≈⟨ pullˡ (copair-ι cK _ w) ⟩
      (ι H w ∘ φ.to w) ∘ φ.from w       ≈⟨ cancelʳ (φ.isoˡ w) ⟩
      ι H w                             ≈˘⟨ identityˡ ⟩
      id ∘ ι H w                        ∎)

    ΦΦ⁻¹ : Φ ∘ Φ⁻¹ ≈ id
    ΦΦ⁻¹ = jointly-epic cK _ _ (λ w → begin
      (Φ ∘ Φ⁻¹) ∘ ι cK w                ≈⟨ pullʳ (copair-ι cK _ w) ⟩
      Φ ∘ ι H w ∘ φ.to w                ≈⟨ pullˡ (copair-ι H _ w) ⟩
      (ι cK w ∘ φ.from w) ∘ φ.to w      ≈⟨ cancelʳ (φ.isoʳ w) ⟩
      ι cK w                            ≈˘⟨ identityˡ ⟩
      id ∘ ι cK w                       ∎)

    l : ∐ H ⇒ K ⊗₀ Q
    l = τ.from ∘ Φ

    r : K ⊗₀ Q ⇒ ∐ H
    r = Φ⁻¹ ∘ τ.to

    rl : r ∘ l ≈ id
    rl = cancelInner τ.isoˡ ○ Φ⁻¹Φ

    lr : l ∘ r ≈ id
    lr = cancelInner ΦΦ⁻¹ ○ τ.isoʳ

    l-ι : ∀ w → l ∘ ι H w ≈ id ⊗₁ pt w ∘ j ∘ φ.from w
    l-ι w = begin
      (τ.from ∘ Φ) ∘ ι H w              ≈⟨ pullʳ (copair-ι H _ w) ⟩
      τ.from ∘ ι cK w ∘ φ.from w        ≈⟨ pullˡ (τ-ι w) ⟩
      (id ⊗₁ pt w ∘ j) ∘ φ.from w       ≈⟨ assoc ⟩
      id ⊗₁ pt w ∘ j ∘ φ.from w         ∎

    l-map : IsCoactionMap (pointer H) (cofree K) l
    l-map = jointly-epic H _ _ (λ w → begin
      ((α⇐ ∘ id ⊗₁ δ) ∘ l) ∘ ι H w
        ≈⟨ pullʳ (l-ι w) ⟩
      (α⇐ ∘ id ⊗₁ δ) ∘ id ⊗₁ pt w ∘ j ∘ φ.from w
        ≈⟨ pullˡ (copy-slice w) ⟩
      ((id ⊗₁ pt w) ⊗₁ pt w ∘ ρ⇐ ⊗₁ id) ∘ j ∘ φ.from w
        ≈⟨ (refl⟩∘⟨ ρ⇐-⊗unit) ⟩∘⟨refl ⟩
      ((id ⊗₁ pt w) ⊗₁ pt w ∘ ρ⇐) ∘ j ∘ φ.from w
        ≈⟨ pullʳ unitorʳ-commute-to ⟩
      (id ⊗₁ pt w) ⊗₁ pt w ∘ (j ∘ φ.from w) ⊗₁ id ∘ ρ⇐
        ≈⟨ pullˡ (⟺ split₁ʳ) ⟩
      (id ⊗₁ pt w ∘ j ∘ φ.from w) ⊗₁ pt w ∘ ρ⇐
        ≈⟨ ((⟺ (l-ι w) ⟩⊗⟨ ⟺ identityˡ) ○ ⊗-distrib-over-∘) ⟩∘⟨refl ⟩
      (l ⊗₁ id ∘ ι H w ⊗₁ pt w) ∘ ρ⇐
        ≈⟨ pullʳ (⟺ (pointer-ι H w)) ⟩
      l ⊗₁ id ∘ pointer H ∘ ι H w
        ≈⟨ sym-assoc ⟩
      (l ⊗₁ id ∘ pointer H) ∘ ι H w ∎)

  uniform⇒lens : Opt.PreOptic (∐ H)
  uniform⇒lens = Opt.optic l r

  uniform⇒lens-cc : Opt.ConstantComplement uniform⇒lens
  uniform⇒lens-cc = record
    { complement = K
    ; l          = l
    ; r          = r
    ; r∘l        = rl
    ; l∘r        = lr
    ; represents = Opt.∼-refl
    }

  uniform⇒lens-instrument : instrument uniform⇒lens ≈ pointer H
  uniform⇒lens-instrument = begin
    instrument (Opt.optic l r)             ≈⟨ instrument-optic l r ⟩
    r ⊗₁ id ∘ α⇐ ∘ id ⊗₁ δ ∘ l             ≈⟨ refl⟩∘⟨ (sym-assoc ○ l-map) ⟩
    r ⊗₁ id ∘ l ⊗₁ id ∘ pointer H          ≈⟨ cancelˡ (⊗id-inverse rl) ⟩
    pointer H                              ∎

------------------------------------------------------------------------
-- 3. Every basis is a lawful lens; no basis is selected

module _ {S : Obj} (b : S MB.≅ Q) where
  private module b = MB._≅_ b

  -- a W-basis of S, as an optic with trivial complement
  basis-lens : Opt.PreOptic S
  basis-lens = OC.iso-optic b

  basis-cc : Opt.ConstantComplement basis-lens
  basis-cc = OC.iso-cc b

  basis-lawful : Opt.Lawful basis-lens
  basis-lawful = Opt.constant-complement⇒lawful basis-cc

  -- its instrument copies in that basis
  basis-instrument : instrument basis-lens ≈ b.to ⊗₁ id ∘ δ ∘ b.from
  basis-instrument = begin
    instrument (Opt.optic (λ⇐ ∘ b.from) (b.to ∘ unitorˡ.from))
      ≈⟨ instrument-optic (λ⇐ ∘ b.from) (b.to ∘ unitorˡ.from) ⟩
    (b.to ∘ unitorˡ.from) ⊗₁ id ∘ α⇐ ∘ id ⊗₁ δ ∘ λ⇐ ∘ b.from
      ≈⟨ refl⟩∘⟨ refl⟩∘⟨ pullˡ (⟺ unitorˡ-commute-to) ⟩
    (b.to ∘ unitorˡ.from) ⊗₁ id ∘ α⇐ ∘ (λ⇐ ∘ δ) ∘ b.from
      ≈⟨ refl⟩∘⟨ refl⟩∘⟨ assoc ⟩
    (b.to ∘ unitorˡ.from) ⊗₁ id ∘ α⇐ ∘ λ⇐ ∘ δ ∘ b.from
      ≈⟨ refl⟩∘⟨ pullˡ coherence-inv₁ ⟩
    (b.to ∘ unitorˡ.from) ⊗₁ id ∘ λ⇐ ⊗₁ id ∘ δ ∘ b.from
      ≈⟨ pullˡ (⟺ split₁ˡ ○ (cancelʳ unitorˡ.isoʳ ⟩⊗⟨refl)) ⟩
    b.to ⊗₁ id ∘ δ ∘ b.from ∎

-- lawful lenses are closed under any change of basis of the view
module _ {S : Obj} (u : Q MB.≅ Q) where

  rebase : Opt.PreOptic S → Opt.PreOptic S
  rebase p = OC.iso-optic u OC.⊚ p

  rebase-cc : ∀ {p : Opt.PreOptic S} →
              Opt.ConstantComplement p → Opt.ConstantComplement (rebase p)
  rebase-cc cc = OC.compose-cc cc (OC.iso-cc u)
