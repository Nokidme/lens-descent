{-# OPTIONS --without-K --safe #-}

-- Comonadicity from a split unit.
--
-- Let L ⊣ R be an adjunction between C and D, and suppose the unit
-- η : Id ⇒ R ∘ L has a natural retraction ρ : R ∘ L ⇒ Id (ρ ∘ η ≈ id).
-- Then the comparison functor
--
--     Comparison : C → Coalgebras (L ∘ R),    K ↦ (L K , L η_K)
--
-- is full and faithful.  If moreover the idempotents
--
--     idem X = ρ ∘ R σ : R S ⇒ R S        (for X = (S , σ) a coalgebra)
--
-- split in C (in particular, if all idempotents split in C), then
-- Comparison is essentially surjective, so L is comonadic: every
-- coalgebra (S , σ) is isomorphic, as a coalgebra, to L K for the
-- splitting K of idem X.
--
-- This is the 1-categorical "split unit" descent lemma.  It is the engine
-- behind the constant-complement theorem for lawful lenses; see
-- LinearCostate.agda for the monoidal closed instance.

open import Level
open import Categories.Category.Core using (Category)
open import Categories.Functor using (Functor; _∘F_) renaming (id to idF)
open import Categories.Adjoint using (Adjoint; _⊣_)
open import Categories.NaturalTransformation using (NaturalTransformation; ntHelper)

module SplitUnitComonadicity
  {o ℓ e o′ ℓ′ e′}
  {C : Category o ℓ e} {D : Category o′ ℓ′ e′}
  {L : Functor C D} {R : Functor D C}
  (L⊣R : L ⊣ R)
  (ρ : NaturalTransformation (R ∘F L) idF)
  (ρ-retraction : ∀ {A} →
     Category._≈_ C
       (Category._∘_ C (NaturalTransformation.η ρ A)
                       (NaturalTransformation.η (Adjoint.unit L⊣R) A))
       (Category.id C))
  where

open import Data.Product using (Σ; _,_)
open import Categories.Comonad using (Comonad)
open import Categories.Functor.Properties
  using (Faithful; Full; EssentiallySurjective; [_]-resp-square; [_]-resp-∘)
import Categories.Category.Construction.CoEilenbergMoore as CoEM
import Categories.Morphism as Mor
import Categories.Morphism.Idempotent as Idem
import Categories.Morphism.Reasoning as MR

private
  module C = Category C
  module D = Category D
  module L = Functor L
  module R = Functor R
  module ρ = NaturalTransformation ρ
  module Adj = Adjoint L⊣R
  open Adj using (module unit; module counit; zig; zag; LRadjunct≈id)

-- The comonad L ∘ R on D and its category of coalgebras.
--
-- This is the comonad that Categories.Adjoint.Properties.adjoint⇒comonad
-- assigns to L ⊣ R, written out directly: that module imports the Yoneda
-- development, which is far heavier than anything needed here.
G : Comonad D
G = record
  { F         = L ∘F R
  ; ε         = Adj.counit
  ; δ         = ntHelper record
      { η       = λ X → L.F₁ (unit.η (R.F₀ X))
      ; commute = λ f → [ L ]-resp-square (unit.commute (R.F₁ f))
      }
  ; assoc     = [ L ]-resp-square (unit.commute (unit.η (R.F₀ _)))
  ; sym-assoc = [ L ]-resp-square (unit.sym-commute (unit.η (R.F₀ _)))
  ; identityˡ = [ L ]-resp-∘ zag ○ L.identity
  ; identityʳ = zig
  }
  where open D.HomReasoning

open CoEM G using (Comodule; Comodule⇒; CoEilenbergMoore) public

------------------------------------------------------------------------
-- The comparison functor

Comparison : Functor C CoEilenbergMoore
Comparison = record
  { F₀ = λ K → record
      { A        = L.F₀ K
      ; coaction = L.F₁ (unit.η K)
      ; commute  = [ L ]-resp-square (unit.sym-commute (unit.η K))
      ; identity = zig
      }
  ; F₁ = λ f → record
      { arr     = L.F₁ f
      ; commute = [ L ]-resp-square (unit.commute f)
      }
  ; identity     = L.identity
  ; homomorphism = L.homomorphism
  ; F-resp-≈     = L.F-resp-≈
  }

private
  module Comparison = Functor Comparison

------------------------------------------------------------------------
-- Full and faithful

private
  -- every map is recovered from its image under L
  recover : ∀ {X Y} (f : X C.⇒ Y) →
            ρ.η Y C.∘ R.F₁ (L.F₁ f) C.∘ unit.η X C.≈ f
  recover f = pullˡ (ρ.commute f) ○ cancelʳ ρ-retraction
    where open C.HomReasoning
          open MR C

Comparison-faithful : Faithful Comparison
Comparison-faithful {X} {Y} {f} {g} Lf≈Lg = begin
  f                                   ≈˘⟨ recover f ⟩
  ρ.η Y ∘ R.F₁ (L.F₁ f) ∘ unit.η X    ≈⟨ refl⟩∘⟨ R.F-resp-≈ Lf≈Lg ⟩∘⟨refl ⟩
  ρ.η Y ∘ R.F₁ (L.F₁ g) ∘ unit.η X    ≈⟨ recover g ⟩
  g                                   ∎
  where open C
        open C.HomReasoning

Comparison-full : Full Comparison
Comparison-full {X} {Y} g =
  ρ.η Y C.∘ R.F₁ g.arr C.∘ unit.η X , (begin
    L.F₁ (ρ.η Y C.∘ R.F₁ g.arr C.∘ unit.η X)            ≈⟨ L.homomorphism ⟩
    L.F₁ (ρ.η Y) ∘ L.F₁ (R.F₁ g.arr C.∘ unit.η X)       ≈⟨ refl⟩∘⟨ L.homomorphism ⟩
    L.F₁ (ρ.η Y) ∘ L.F₁ (R.F₁ g.arr) ∘ L.F₁ (unit.η X)  ≈˘⟨ refl⟩∘⟨ g.commute ⟩
    L.F₁ (ρ.η Y) ∘ L.F₁ (unit.η Y) ∘ g.arr              ≈⟨ cancelˡ ([ L ]-resp-∘ ρ-retraction ○ L.identity) ⟩
    g.arr                                               ∎)
  where module g = Comodule⇒ g
        open D
        open D.HomReasoning
        open MR D

------------------------------------------------------------------------
-- Essential surjectivity

module _ (X : Comodule) where
  private
    module X = Comodule X
    S = X.A
    σ = X.coaction

  -- The descent idempotent on R S.
  idem : R.F₀ S C.⇒ R.F₀ S
  idem = ρ.η (R.F₀ S) C.∘ R.F₁ σ

  private
    fork : R.F₁ σ C.∘ idem C.≈ unit.η (R.F₀ S) C.∘ idem
    fork = begin
      R.F₁ σ ∘ ρ.η (R.F₀ S) ∘ R.F₁ σ                          ≈⟨ pullˡ (ρ.sym-commute (R.F₁ σ)) ⟩
      (ρ.η _ ∘ R.F₁ (L.F₁ (R.F₁ σ))) ∘ R.F₁ σ                 ≈⟨ pullʳ ([ R ]-resp-square X.commute) ⟩
      ρ.η _ ∘ R.F₁ (L.F₁ (unit.η (R.F₀ S))) ∘ R.F₁ σ          ≈⟨ pullˡ (ρ.commute (unit.η (R.F₀ S))) ⟩
      (unit.η (R.F₀ S) ∘ ρ.η (R.F₀ S)) ∘ R.F₁ σ               ≈⟨ assoc ⟩
      unit.η (R.F₀ S) ∘ ρ.η (R.F₀ S) ∘ R.F₁ σ                 ∎
      where open C
            open C.HomReasoning
            open MR C

  idem-idempotent : idem C.∘ idem C.≈ idem
  idem-idempotent = begin
    (ρ.η (R.F₀ S) ∘ R.F₁ σ) ∘ idem            ≈⟨ pullʳ fork ⟩
    ρ.η (R.F₀ S) ∘ unit.η (R.F₀ S) ∘ idem     ≈⟨ cancelˡ ρ-retraction ⟩
    idem                                      ∎
    where open C
          open C.HomReasoning
          open MR C

  module _ (split : Idem.IsSplitIdempotent C idem) where
    private
      module sp = Idem.IsSplitIdempotent split
      K = sp.obj
      i = sp.section
      r = sp.retract

    -- the section of the splitting equalizes R σ and η
    equalizes : R.F₁ σ C.∘ i C.≈ unit.η (R.F₀ S) C.∘ i
    equalizes = begin
      R.F₁ σ ∘ i                      ≈˘⟨ refl⟩∘⟨ sp.section-absorb ⟩
      R.F₁ σ ∘ idem ∘ i               ≈⟨ pullˡ fork ⟩
      (unit.η (R.F₀ S) ∘ idem) ∘ i    ≈⟨ pullʳ sp.section-absorb ⟩
      unit.η (R.F₀ S) ∘ i             ∎
      where open C
            open C.HomReasoning
            open MR C

    φ : L.F₀ K D.⇒ S
    φ = counit.η S D.∘ L.F₁ i

    ψ : S D.⇒ L.F₀ K
    ψ = L.F₁ r D.∘ σ

    private
      open D
      open D.HomReasoning
      open MR D

      σφ : σ ∘ φ ≈ L.F₁ i
      σφ = begin
        σ ∘ counit.η S ∘ L.F₁ i                            ≈⟨ pullˡ (counit.sym-commute σ) ⟩
        (counit.η _ ∘ L.F₁ (R.F₁ σ)) ∘ L.F₁ i              ≈⟨ pullʳ ([ L ]-resp-square equalizes) ⟩
        counit.η _ ∘ L.F₁ (unit.η (R.F₀ S)) ∘ L.F₁ i       ≈⟨ cancelˡ zig ⟩
        L.F₁ i                                             ∎

    φψ : φ D.∘ ψ D.≈ D.id
    φψ = begin
      (counit.η S ∘ L.F₁ i) ∘ L.F₁ r ∘ σ                                   ≈⟨ center ([ L ]-resp-∘ sp.splits) ⟩
      counit.η S ∘ L.F₁ idem ∘ σ                                           ≈⟨ refl⟩∘⟨ L.homomorphism ⟩∘⟨refl ⟩
      counit.η S ∘ (L.F₁ (ρ.η (R.F₀ S)) ∘ L.F₁ (R.F₁ σ)) ∘ σ               ≈⟨ refl⟩∘⟨ pullʳ X.commute ⟩
      counit.η S ∘ L.F₁ (ρ.η (R.F₀ S)) ∘ L.F₁ (unit.η (R.F₀ S)) ∘ σ        ≈⟨ refl⟩∘⟨ cancelˡ ([ L ]-resp-∘ ρ-retraction ○ L.identity) ⟩
      counit.η S ∘ σ                                                       ≈⟨ X.identity ⟩
      D.id                                                                 ∎

    ψφ : ψ D.∘ φ D.≈ D.id
    ψφ = begin
      (L.F₁ r ∘ σ) ∘ φ      ≈⟨ pullʳ σφ ⟩
      L.F₁ r ∘ L.F₁ i       ≈⟨ [ L ]-resp-∘ sp.retracts ⟩
      L.F₁ C.id             ≈⟨ L.identity ⟩
      D.id                  ∎

    φ-hom : Comodule⇒ (Comparison.F₀ K) X
    φ-hom = record
      { arr     = φ
      ; commute = begin
          σ ∘ φ                               ≈⟨ σφ ⟩
          L.F₁ i                              ≈˘⟨ L.F-resp-≈ LRadjunct≈id ⟩
          L.F₁ (R.F₁ φ C.∘ unit.η K)          ≈⟨ L.homomorphism ⟩
          L.F₁ (R.F₁ φ) ∘ L.F₁ (unit.η K)     ∎
      }

    ψ-hom : Comodule⇒ X (Comparison.F₀ K)
    ψ-hom = record
      { arr     = ψ
      ; commute = ⟺ (begin
          L.F₁ (R.F₁ ψ) ∘ σ                                        ≈⟨ refl⟩∘⟨ introʳ φψ ⟩
          L.F₁ (R.F₁ ψ) ∘ σ ∘ φ ∘ ψ                                ≈⟨ refl⟩∘⟨ pullˡ (Comodule⇒.commute φ-hom) ⟩
          L.F₁ (R.F₁ ψ) ∘ (L.F₁ (R.F₁ φ) ∘ L.F₁ (unit.η K)) ∘ ψ    ≈⟨ refl⟩∘⟨ assoc ⟩
          L.F₁ (R.F₁ ψ) ∘ L.F₁ (R.F₁ φ) ∘ L.F₁ (unit.η K) ∘ ψ      ≈⟨ cancelˡ ([ L ]-resp-∘ ([ R ]-resp-∘ ψφ) ○ L.F-resp-≈ R.identity ○ L.identity) ⟩
          L.F₁ (unit.η K) ∘ ψ                                      ∎)
      }

    -- Every coalgebra is cofree-on-the-nose up to isomorphism: X ≅ L K.
    coalgebra-iso : Mor._≅_ CoEilenbergMoore (Comparison.F₀ K) X
    coalgebra-iso = record
      { from = φ-hom
      ; to   = ψ-hom
      ; iso  = record { isoˡ = ψφ ; isoʳ = φψ }
      }

------------------------------------------------------------------------
-- Packaging

-- The only splitting hypothesis the proof uses.
DescentIdempotentsSplit : Set (o ⊔ ℓ ⊔ e ⊔ o′ ⊔ ℓ′ ⊔ e′)
DescentIdempotentsSplit = (X : Comodule) → Idem.IsSplitIdempotent C (idem X)

-- The usual hypothesis: C is idempotent complete.
IdempotentsSplit : Set (o ⊔ ℓ ⊔ e)
IdempotentsSplit = ∀ {A} (f : A C.⇒ A) → f C.∘ f C.≈ f → Idem.IsSplitIdempotent C f

IdempotentsSplit⇒Descent : IdempotentsSplit → DescentIdempotentsSplit
IdempotentsSplit⇒Descent splits X = splits (idem X) (idem-idempotent X)

Comparison-esssurj : DescentIdempotentsSplit → EssentiallySurjective Comparison
Comparison-esssurj split X =
  Idem.IsSplitIdempotent.obj (split X) , coalgebra-iso X (split X)
