{-# OPTIONS --without-K --safe #-}

-- Coordinates on coproducts from zero morphisms and decidable equality.
--
-- The uniformity theorem of PointerBasis assumes coordinates on the
-- W-indexed coproducts: projections onto the summands, compatible with
-- the pointer coaction.  This file shows that the assumption holds in the
-- usual situation:
--
--   * B has zero morphisms (a morphism  zero : X ⇒ Y  for all X, Y,
--     absorbing under composition on both sides), and tensoring with a
--     zero morphism gives a zero morphism;
--   * equality on W is decidable.
--
-- Vector spaces, Hilbert spaces, relations and pointed sets are examples.
-- The projection onto the w-th summand is the identity on that summand
-- and zero on the others.
--
-- (Decidable equality gives uniqueness of identity proofs for W by
-- Hedberg's theorem, which is what makes the projection restrict to the
-- identity without assuming axiom K.)

open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)
import Categories.Object.Product.Indexed as IP
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

module PointerCoordinates
  {o ℓ e i} {B : Category o ℓ e} {M : Monoidal B} (Cl : Closed M)
  (W : Set i)
  (coprod : ∀ (H : W → Category.Obj B) → IP.IndexedProductOf (Category.op B) H)
  (_≟_ : ∀ (w w′ : W) → Dec (w ≡ w′))
  (zero : ∀ {X Y} → Category._⇒_ B X Y)
  (zero-∘ˡ : ∀ {X Y Z} {f : Category._⇒_ B X Y} →
             Category._≈_ B (Category._∘_ B (zero {Y} {Z}) f) zero)
  (zero-∘ʳ : ∀ {X Y Z} {f : Category._⇒_ B Y Z} →
             Category._≈_ B (Category._∘_ B f (zero {X} {Y})) zero)
  (⊗-zeroʳ : ∀ {X Y Z V} {f : Category._⇒_ B X Y} →
             Category._≈_ B (Monoidal._⊗₁_ M f (zero {Z} {V})) zero)
  where

open import Data.Empty using (⊥-elim)
open import Axiom.UniquenessOfIdentityProofs using (module Decidable⇒UIP)
import Categories.Morphism as Mor

open Category B
open Closed Cl
open import Categories.Category.Monoidal.Reasoning M
open import Categories.Morphism.Reasoning B

open import ClassicalStructure Cl W coprod
  using (∐; ι; copair; copair-ι; jointly-epic; Q; pt; pointer; pointer-ι)
import PointerBasis Cl W coprod as PB
import LinearOptic Cl Q as Opt

private
  module MB = Mor B
  module UIP = Decidable⇒UIP _≟_

  cu : W → Obj
  cu _ = unit

  ρ⇒ : ∀ {X} → X ⊗₀ unit ⇒ X
  ρ⇒ = unitorʳ.from

  ρ⇐ : ∀ {X} → X ⇒ X ⊗₀ unit
  ρ⇐ = unitorʳ.to

  -- Kronecker delta on the unit
  kron : ∀ {w′ w : W} → Dec (w′ ≡ w) → unit ⇒ unit
  kron (yes _) = id
  kron (no _)  = zero

  kron-refl : ∀ {w} (d : Dec (w ≡ w)) → kron d ≈ id
  kron-refl (yes _)  = Equiv.refl
  kron-refl (no ¬e)  = ⊥-elim (¬e refl)

module _ (H : W → Obj) where
  private
    -- the (w′ , w) entry of the identity matrix on ∐ H
    entry : ∀ {w′ w : W} → Dec (w′ ≡ w) → H w′ ⇒ H w
    entry {w′} (yes eq) = subst (λ x → H w′ ⇒ H x) eq id
    entry      (no _)   = zero

    entry-refl : ∀ {w} (d : Dec (w ≡ w)) → entry d ≈ id
    entry-refl {w} (yes eq) =
      subst (λ eq′ → subst (λ x → H w ⇒ H x) eq′ id ≈ id)
            (UIP.≡-irrelevant refl eq) Equiv.refl
    entry-refl (no ¬e) = ⊥-elim (¬e refl)

    core : ∀ {w′ w} (d : Dec (w′ ≡ w)) →
           ι H w ∘ entry d ≈ ρ⇒ ∘ ι H w′ ⊗₁ kron d ∘ ρ⇐
    core {w′} (yes refl) = begin
      ι H w′ ∘ id                      ≈⟨ identityʳ ⟩
      ι H w′                           ≈⟨ introʳ unitorʳ.isoʳ ⟩
      ι H w′ ∘ ρ⇒ ∘ ρ⇐                 ≈⟨ pullˡ (⟺ unitorʳ-commute-from) ⟩
      (ρ⇒ ∘ ι H w′ ⊗₁ id) ∘ ρ⇐         ≈⟨ assoc ⟩
      ρ⇒ ∘ ι H w′ ⊗₁ id ∘ ρ⇐           ∎
    core {w′} {w} (no _) = begin
      ι H w ∘ zero                     ≈⟨ zero-∘ʳ ⟩
      zero                             ≈⟨ ⟺ zero-∘ʳ ⟩
      ρ⇒ ∘ zero                        ≈⟨ refl⟩∘⟨ ⟺ zero-∘ˡ ⟩
      ρ⇒ ∘ zero ∘ ρ⇐                   ≈⟨ refl⟩∘⟨ (⟺ ⊗-zeroʳ ⟩∘⟨refl) ⟩
      ρ⇒ ∘ ι H w′ ⊗₁ zero ∘ ρ⇐         ∎

    π : ∀ w → Q ⇒ unit
    π w = copair cu (λ w′ → kron (w′ ≟ w))

    proj : ∀ w → ∐ H ⇒ H w
    proj w = copair H (λ w′ → entry (w′ ≟ w))

  coordinates : PB.Coordinates H
  coordinates = record
    { π      = π
    ; π-pt   = λ w → copair-ι cu _ w ○ kron-refl (w ≟ w)
    ; proj   = proj
    ; proj-ι = λ w → copair-ι H _ w ○ entry-refl (w ≟ w)
    ; local  = λ w → jointly-epic H _ _ (λ w′ → begin
        (ι H w ∘ proj w) ∘ ι H w′
          ≈⟨ pullʳ (copair-ι H _ w′) ⟩
        ι H w ∘ entry (w′ ≟ w)
          ≈⟨ core (w′ ≟ w) ⟩
        ρ⇒ ∘ ι H w′ ⊗₁ kron (w′ ≟ w) ∘ ρ⇐
          ≈⟨ refl⟩∘⟨ pushˡ ((⟺ identityˡ ⟩⊗⟨ ⟺ (copair-ι cu _ w′)) ○ ⊗-distrib-over-∘) ⟩
        ρ⇒ ∘ id ⊗₁ π w ∘ ι H w′ ⊗₁ pt w′ ∘ ρ⇐
          ≈⟨ refl⟩∘⟨ refl⟩∘⟨ ⟺ (pointer-ι H w′) ⟩
        ρ⇒ ∘ id ⊗₁ π w ∘ pointer H ∘ ι H w′
          ≈⟨ ⟺ (assoc ○ (refl⟩∘⟨ assoc)) ⟩
        (ρ⇒ ∘ id ⊗₁ π w ∘ pointer H) ∘ ι H w′ ∎)
    }

  -- The uniformity theorem, with the coordinates supplied: a pointer
  -- structure that is the instrument of a constant-complement optic has
  -- all fibres isomorphic to the complement.
  pointer-lens⇒uniform :
    ∀ (p : Opt.PreOptic (∐ H)) (cc : Opt.ConstantComplement p) →
    PB.instrument p ≈ pointer H →
    ∀ w → H w MB.≅ Opt.ConstantComplement.complement cc
  pointer-lens⇒uniform = PB.lens⇒uniform H coordinates
