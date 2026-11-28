{-# OPTIONS --without-K --safe #-}

-- Views factor through shape.
--
-- Contexts are categories J (in particular groupoids), as in Diagrams.
-- Over the base of sets they carry the adjoint string
--
--     π₀  ⊣  Disc  ⊣  Ob  ⊣  coDisc
--
-- of a (1-categorical) cohesion: π₀ J is the set of pieces of J, its
-- shape, and Ob J its set of points.
--
-- The view of a context J with coefficients in an object K is
--
--     lim_J (Δ K)                      (p_* p^* K for p : J → 1).
--
-- Theorem.  If W presents the pieces of J, then
--
--     lim_J (Δ K)  ≅  Π_W K .
--
-- So the view of a context is the view of its shape: with ordinary
-- coefficients a lens sees a context only through its set of pieces.  In
-- particular  Q_J = lim_J (Δ unit) ≅ Π_{π₀ J} unit = Q_{π₀ J}, and over a
-- connected context the view is K itself.
--
-- "W presents the pieces of J" is given by data, since quotient sets are
-- not available: a map  comp : Ob J → W  constant along morphisms, a
-- section  rep : W → Ob J  of it, and for each object a morphism from the
-- representative of its piece.  For a groupoid this says exactly that
-- W ≅ π₀ J.

open import Level
open import Categories.Category using (Category; _[_,_])
open import Categories.Functor using (Functor)
import Categories.Diagram.Limit as Lim
import Categories.Object.Product.Indexed as IP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

module ShapeView
  {o ℓ e o′ ℓ′ e′ i} (B : Category o ℓ e) (J : Category o′ ℓ′ e′)
  (lims : ∀ (F : Functor J B) → Lim.Limit F)
  (W : Set i)
  (comp      : Category.Obj J → W)
  (comp-resp : ∀ {j j′} → J [ j , j′ ] → comp j ≡ comp j′)
  (rep       : W → Category.Obj J)
  (comp-rep  : ∀ w → comp (rep w) ≡ w)
  (conn      : ∀ j → J [ rep (comp j) , j ])
  (prod : ∀ (H : W → Category.Obj B) → IP.IndexedProductOf B H)
  where

import Categories.Diagram.Cone as Co
import Categories.Morphism as Mor
open import Categories.Morphism.Reasoning B

open Category B
open HomReasoning

open import Diagrams B J lims using (constF)

private
  module MB = Mor B
  module L (F : Functor J B) = Lim.Limit (lims F)

  cone : ∀ (F : Functor J B) {N : Obj} (ψ : ∀ j → N ⇒ Functor.F₀ F j) →
         (∀ {j j′} (u : J [ j , j′ ]) → Functor.F₁ F u ∘ ψ j ≈ ψ j′) → Co.Cone F
  cone F ψ comm = record { apex = record { ψ = ψ ; commute = comm } }

  tuple : ∀ (F : Functor J B) {N : Obj} (ψ : ∀ j → N ⇒ Functor.F₀ F j) →
          (∀ {j j′} (u : J [ j , j′ ]) → Functor.F₁ F u ∘ ψ j ≈ ψ j′) → N ⇒ L.apex F
  tuple F ψ comm = L.rep F (cone F ψ comm)

  jointly-monic : ∀ (F : Functor J B) {N : Obj} (h h′ : N ⇒ L.apex F) →
                  (∀ j → L.proj F j ∘ h ≈ L.proj F j ∘ h′) → h ≈ h′
  jointly-monic F h h′ eq =
    L.terminal.!-unique₂ F
      {cone F (λ j → L.proj F j ∘ h′) (λ u → pullˡ (L.limit-commute F u))}
      {record { arr = h  ; commute = λ {j} → eq j }}
      {record { arr = h′ ; commute = Equiv.refl }}

module _ (K : Obj) where
  private
    cK : W → Obj
    cK _ = K

    module Π = IP.IndexedProductOf (prod cK)

    π-resp : ∀ {w w′} → w ≡ w′ → Π.π w ≈ Π.π w′
    π-resp refl = Equiv.refl

  -- the view of the context J
  view : Obj
  view = L.apex (constF K)

  -- the view of its shape
  shape-view : Obj
  shape-view = Π.X

  view⇒shape : view ⇒ shape-view
  view⇒shape = Π.⟨ (λ w → L.proj (constF K) (rep w)) ⟩

  shape⇒view : shape-view ⇒ view
  shape⇒view = tuple (constF K) (λ j → Π.π (comp j))
                     (λ u → identityˡ ○ π-resp (comp-resp u))

  private
    there-back : view⇒shape ∘ shape⇒view ≈ id
    there-back = Π.unique′ _ _ (λ w → begin
      Π.π w ∘ view⇒shape ∘ shape⇒view            ≈⟨ pullˡ (Π.commute _ w) ⟩
      L.proj (constF K) (rep w) ∘ shape⇒view     ≈⟨ L.commute (constF K) ⟩
      Π.π (comp (rep w))                         ≈⟨ π-resp (comp-rep w) ⟩
      Π.π w                                      ≈˘⟨ identityʳ ⟩
      Π.π w ∘ id                                 ∎)

    back-there : shape⇒view ∘ view⇒shape ≈ id
    back-there = jointly-monic (constF K) _ _ (λ j → begin
      L.proj (constF K) j ∘ shape⇒view ∘ view⇒shape   ≈⟨ pullˡ (L.commute (constF K)) ⟩
      Π.π (comp j) ∘ view⇒shape                       ≈⟨ Π.commute _ (comp j) ⟩
      L.proj (constF K) (rep (comp j))                ≈˘⟨ identityˡ ⟩
      id ∘ L.proj (constF K) (rep (comp j))           ≈⟨ L.limit-commute (constF K) (conn j) ⟩
      L.proj (constF K) j                             ≈˘⟨ identityʳ ⟩
      L.proj (constF K) j ∘ id                        ∎)

  -- views factor through shape
  view≅shape-view : view MB.≅ shape-view
  view≅shape-view = record
    { from = view⇒shape
    ; to   = shape⇒view
    ; iso  = record { isoˡ = back-there ; isoʳ = there-back }
    }
