{-# OPTIONS --without-K --safe #-}

-- Lawful linear optics over a classical type are the possibility-algebras.
--
-- Setting.  B symmetric closed monoidal, W a type with a point w₀, B has
-- W-indexed coproducts, idempotents split in B.  The view is
--
--     Q = ∐_W unit .
--
-- An optic here is an optic in Riley's sense (LinearOptic), lawful in
-- Riley's sense.  A ◊-algebra is an algebra  a : ∀ w → ∐_W H ⇒ H w  of the
-- possibility monad ◊ = p^* p_! on W-dependent types (LensPossibility);
-- its total type is ∐_W H = p_! H.
--
-- Theorem.
--
--   (optic⇒◊)  If  p : S ⇸ Q  is a lawful optic, then S is the total type
--              of a ◊-algebra: there is K with  S ≅ ∐_W K, and the constant
--              family on K is a ◊-algebra.
--
--   (◊⇒optic)  If (H , a) is a ◊-algebra, then its total type ∐_W H carries
--              a lawful optic with view Q, of constant-complement form.
--
-- Together with OpticComplement and LensPossibility (each side is
-- equivalent to B through the complement K), this identifies lawful linear
-- optics with view Q with ◊-algebras on W-dependent linear types.  For
-- finite W in a category with biproducts, ◊-algebras and coalgebras of the
-- necessity comonad □ coincide (ambidexterity), which is the setting of
-- Sati and Schreiber's quantum modal logic.

open import Level
open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)
import Categories.Object.Product.Indexed as IP

module OpticModality
  {o ℓ e i} {B : Category o ℓ e} {M : Monoidal B} (Cl : Closed M)
  (W : Set i) (w₀ : W)
  (coprod : ∀ (H : W → Category.Obj B) → IP.IndexedProductOf (Category.op B) H)
  where

open import Data.Product using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Categories.Category.Monoidal.Symmetric M using (Symmetric)
import Categories.Morphism as Mor

open Category B
open Closed Cl using (unit; _⊗₀_)
open import Categories.Morphism.Reasoning B
open HomReasoning

import Projection Cl W coprod as Proj
open Proj using (∐; ι; copair; copair-ι; jointly-epic; Q)

import LensPossibility Cl W w₀ coprod as LP
open LP using (◊-Algebra; SplitIdempotents)

import LinearOptic Cl Q as Opt
import OpticComplement Cl Q LP.pt LP.copt LP.copt∘pt as OC

private
  module MB = Mor B

------------------------------------------------------------------------
-- The constant family on K is a ◊-algebra (the free one)

constant-◊ : Obj → ◊-Algebra
constant-◊ K = record
  { H         = cK
  ; a         = λ _ → ∇
  ; unit-law  = λ w → copair-ι cK _ w
  ; assoc-law = λ w → jointly-epic (λ _ → ∐ cK) _ _ (λ w′ → ⟺ (begin
      (∇ ∘ copair (λ _ → ∐ cK) (λ _ → id)) ∘ ι (λ _ → ∐ cK) w′    ≈⟨ pullʳ (copair-ι (λ _ → ∐ cK) _ w′) ⟩
      ∇ ∘ id                                                      ≈⟨ id-comm ⟩
      id ∘ ∇                                                      ≈˘⟨ pullˡ (copair-ι cK _ w′) ⟩
      ∇ ∘ ι cK w′ ∘ ∇                                             ≈˘⟨ pullʳ (copair-ι (λ _ → ∐ cK) _ w′) ⟩
      (∇ ∘ copair (λ _ → ∐ cK) (λ w″ → ι cK w″ ∘ ∇)) ∘ ι (λ _ → ∐ cK) w′  ∎))
  }
  where
    cK = λ (_ : W) → K
    -- codiagonal
    ∇ : ∐ cK ⇒ K
    ∇ = copair cK (λ _ → id)

------------------------------------------------------------------------
-- Coproducts of pointwise-isomorphic families are isomorphic

private
  ∐-iso : ∀ {H H′ : W → Obj} → (∀ w → H w MB.≅ H′ w) → ∐ H MB.≅ ∐ H′
  ∐-iso {H} {H′} isos = record
    { from = f
    ; to   = g
    ; iso  = record
        { isoˡ = jointly-epic H _ _ (λ w → begin
            (g ∘ f) ∘ ι H w                 ≈⟨ pullʳ (copair-ι H _ w) ⟩
            g ∘ ι H′ w ∘ I.from w           ≈⟨ pullˡ (copair-ι H′ _ w) ⟩
            (ι H w ∘ I.to w) ∘ I.from w     ≈⟨ cancelʳ (I.isoˡ w) ⟩
            ι H w                           ≈˘⟨ identityˡ ⟩
            id ∘ ι H w                      ∎)
        ; isoʳ = jointly-epic H′ _ _ (λ w → begin
            (f ∘ g) ∘ ι H′ w                ≈⟨ pullʳ (copair-ι H′ _ w) ⟩
            f ∘ ι H w ∘ I.to w              ≈⟨ pullˡ (copair-ι H _ w) ⟩
            (ι H′ w ∘ I.from w) ∘ I.to w    ≈⟨ cancelʳ (I.isoʳ w) ⟩
            ι H′ w                          ≈˘⟨ identityˡ ⟩
            id ∘ ι H′ w                     ∎)
        }
    }
    where
      module I w = Mor._≅_ (isos w)
      f = copair H  (λ w → ι H′ w ∘ I.from w)
      g = copair H′ (λ w → ι H w ∘ I.to w)

------------------------------------------------------------------------
-- The theorem

module _ (splits : SplitIdempotents) (Sym : Symmetric) where

  -- A lawful optic with view Q exhibits S as the total type of a ◊-algebra.
  optic⇒◊ : ∀ {S} (p : Opt.PreOptic S) → Opt.Lawful p →
            Σ[ X ∈ ◊-Algebra ] (S MB.≅ ∐ (◊-Algebra.H X))
  optic⇒◊ {S} p law =
    constant-◊ K , MB.≅.trans S≅K⊗Q (MB.≅.sym (Proj.total≅lens-state Sym K))
    where
      cc = OC.lawful⇒constant-complement splits p law
      module cc = OC.ConstantComplement cc
      K = cc.complement

      S≅K⊗Q : S MB.≅ K ⊗₀ Q
      S≅K⊗Q = record
        { from = cc.l
        ; to   = cc.r
        ; iso  = record { isoˡ = cc.r∘l ; isoʳ = cc.l∘r }
        }

  -- The total type of a ◊-algebra carries a lawful optic with view Q.
  ◊⇒optic : (X : ◊-Algebra) →
            Σ[ p ∈ Opt.PreOptic (∐ (◊-Algebra.H X)) ] Opt.Lawful p
  ◊⇒optic X =
    Opt.optic total.from total.to
    , Opt.inverse⇒lawful total.from total.to total.isoˡ total.isoʳ
    where
      open ◊-Algebra X
      fact = LP.◊-constant splits X
      K    = proj₁ fact

      -- ∐_W H ≅ ∐_W K ≅ K ⊗ Q
      total : ∐ H MB.≅ K ⊗₀ Q
      total = MB.≅.trans (∐-iso (proj₂ fact)) (Proj.total≅lens-state Sym K)
      module total = Mor._≅_ total
