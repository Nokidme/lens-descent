{-# OPTIONS --without-K --safe #-}

-- W-dependent types and the necessity comonad.
--
-- B is the category of (linear) types; W is a type of "worlds" (measurement
-- outcomes).  A W-dependent type is a family H : W → Obj.  Assume B has
-- W-indexed products.  Then
--
--     p^* : B → Fam        K ↦ (λ _ → K)          (context extension)
--     p_* : Fam → B        H ↦ Π_W H              (dependent product)
--
-- are adjoint, p^* ⊣ p_*, and induce the necessity comonad
--
--     □ H = p^* p_* H = (λ _ → Π_W H)
--
-- on W-dependent types, whose counit  (Π_W H) ⇒ H w  is projection onto
-- the w-th component ("collapse onto outcome w").  This is the setting of
-- the quantum modal logic of Sati & Schreiber, "The Quantum Monadology",
-- where for finite W and linear types Π_W = ⊕_W.
--
-- Result (module Pointed): if W has a point w₀, the unit of p^* ⊣ p_* has
-- a natural retraction (projection at w₀), so by the split-unit descent
-- lemma p^* is comonadic as soon as idempotents split in B:
--
--     □-coalgebras  ≃  B,      H ≅ (λ _ → K).
--
-- No finiteness of W and no additive structure is used.

open import Level
open import Categories.Category.Core using (Category)
import Categories.Object.Product.Indexed as IP

module Families
  {o ℓ e i} (B : Category o ℓ e) (W : Set i)
  (prod : ∀ (H : W → Category.Obj B) → IP.IndexedProductOf B H)
  where

open import Categories.Functor using (Functor; _∘F_) renaming (id to idF)
open import Categories.Adjoint using (Adjoint; _⊣_)
open import Categories.NaturalTransformation using (NaturalTransformation; ntHelper)
open import Categories.Morphism.Reasoning B

open Category B
open HomReasoning

private
  module Π (H : W → Obj) = IP.IndexedProductOf (prod H)

------------------------------------------------------------------------
-- The category of W-dependent types

Fam : Category (o ⊔ i) (ℓ ⊔ i) (e ⊔ i)
Fam = record
  { Obj       = W → Obj
  ; _⇒_       = λ H H′ → ∀ w → H w ⇒ H′ w
  ; _≈_       = λ f g → ∀ w → f w ≈ g w
  ; id        = λ _ → id
  ; _∘_       = λ f g w → f w ∘ g w
  ; assoc     = λ _ → assoc
  ; sym-assoc = λ _ → sym-assoc
  ; identityˡ = λ _ → identityˡ
  ; identityʳ = λ _ → identityʳ
  ; identity² = λ _ → identity²
  ; equiv     = record
      { refl  = λ _ → Equiv.refl
      ; sym   = λ p w → Equiv.sym (p w)
      ; trans = λ p q w → Equiv.trans (p w) (q w)
      }
  ; ∘-resp-≈  = λ p q w → ∘-resp-≈ (p w) (q w)
  }

------------------------------------------------------------------------
-- Base change along p : W → 1

p^* : Functor B Fam
p^* = record
  { F₀           = λ K _ → K
  ; F₁           = λ f _ → f
  ; identity     = λ _ → Equiv.refl
  ; homomorphism = λ _ → Equiv.refl
  ; F-resp-≈     = λ eq _ → eq
  }

p_* : Functor Fam B
p_* = record
  { F₀           = Π.X
  ; F₁           = λ {H} {H′} f → Π.⟨_⟩ H′ (λ w → f w ∘ Π.π H w)
  ; identity     = λ {H} → Π.unique H id _ (λ _ → id-comm)
  ; homomorphism = λ {H} {H′} {H″} →
      Π.unique H″ _ _ (λ w →
        pullˡ (Π.commute H″ _ w) ○ pullʳ (Π.commute H′ _ w) ○ sym-assoc)
  ; F-resp-≈     = λ {H} {H′} eq → Π.⟨⟩-cong H′ _ _ (λ w → ∘-resp-≈ˡ (eq w))
  }

p^*⊣p_* : p^* ⊣ p_*
p^*⊣p_* = record
  { unit   = ntHelper record
      { η       = λ K → Π.⟨_⟩ (λ _ → K) (λ _ → id)
      ; commute = λ {K} {K′} f → Π.unique′ (λ _ → K′) _ _ (λ w →
          (pullˡ (Π.commute (λ _ → K′) _ w) ○ identityˡ)
          ○ ⟺ (pullˡ (Π.commute (λ _ → K′) _ w)
               ○ pullʳ (Π.commute (λ _ → K) _ w)
               ○ identityʳ))
      }
  ; counit = ntHelper record
      { η       = λ H w → Π.π H w
      ; commute = λ {H} {H′} f w → Π.commute H′ _ w
      }
  ; zig    = λ {K} w → Π.commute (λ _ → K) _ w
  ; zag    = λ {H} → Π.unique′ H _ _ (λ w →
      pullˡ (Π.commute H _ w) ○ pullʳ (Π.commute (λ _ → Π.X H) _ w))
  }

private
  module Adj = Adjoint p^*⊣p_*

------------------------------------------------------------------------
-- Measurement-controlled maps are coherent maps on total types.
--
-- A map  □ H ⇒ H′  in Fam is a W-indexed family  Π_W H ⇒ H′ w : a process
-- that may depend on which outcome w is the case.  Such maps correspond
-- bijectively to plain maps  Π_W H ⇒ Π_W H′  between total types.  This
-- is the adjunction p^* ⊣ p_*; it is the formal skeleton of the deferred
-- measurement principle (Sati & Schreiber, Prop. 2.38).

module Deferred {H H′ : W → Obj} where

  coherent : (∀ w → Π.X H ⇒ H′ w) → Π.X H ⇒ Π.X H′
  coherent = Adj.Ladjunct

  controlled : Π.X H ⇒ Π.X H′ → (∀ w → Π.X H ⇒ H′ w)
  controlled = Adj.Radjunct

  controlled∘coherent : ∀ (f : ∀ w → Π.X H ⇒ H′ w) w → controlled (coherent f) w ≈ f w
  controlled∘coherent f = Adj.RLadjunct≈id {f = f}

  coherent∘controlled : ∀ (g : Π.X H ⇒ Π.X H′) → coherent (controlled g) ≈ g
  coherent∘controlled g = Adj.LRadjunct≈id {f = g}

------------------------------------------------------------------------
-- With a point of W: necessity-coalgebras are exactly the constant families

module Pointed (w₀ : W) where

  ρ : NaturalTransformation (p_* ∘F p^*) idF
  ρ = ntHelper record
    { η       = λ K → Π.π (λ _ → K) w₀
    ; commute = λ {K} {K′} f → Π.commute (λ _ → K′) _ w₀
    }

  ρ-retraction : ∀ {K} → Π.π (λ _ → K) w₀ ∘ Π.⟨_⟩ (λ _ → K) (λ _ → id) ≈ id
  ρ-retraction {K} = Π.commute (λ _ → K) _ w₀

  open import SplitUnitComonadicity p^*⊣p_* ρ ρ-retraction public
    renaming ( G                   to □
             ; Comodule            to □-Coalgebra
             ; Comodule⇒           to □-Hom
             ; CoEilenbergMoore    to □-Coalgebras
             ; Comparison          to Constant
             ; Comparison-faithful to Constant-faithful
             ; Comparison-full     to Constant-full
             ; Comparison-esssurj  to Constant-esssurj
             )

  ----------------------------------------------------------------------
  -- Free necessity-coalgebras are the constant families on total types.
  --
  -- The free (cofree) □-coalgebra on a W-dependent type H is, on the nose,
  -- the constant family on the total type Π_W H.  So the Kleisli category
  -- of □ (measurement-controlled processes between W-dependent types)
  -- sits inside □-coalgebras as the constant families whose fibre is a
  -- total type, and maps between such coalgebras are exactly maps between
  -- the total types (Constant-full, Constant-faithful).

  open import Categories.Adjoint.Construction.CoEilenbergMoore □ using (Cofree)
  open import Relation.Binary.PropositionalEquality using (_≡_; refl)

  cofree-is-constant : ∀ (H : W → Obj) →
                       Functor.F₀ Cofree H ≡ Functor.F₀ Constant (Π.X H)
  cofree-is-constant H = refl
