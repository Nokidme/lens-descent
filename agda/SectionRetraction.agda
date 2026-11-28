{-# OPTIONS --without-K --safe #-}

-- A section of f gives a retraction of the unit of  f^* ⊣ f_* .
--
-- Abstract base change.  Think of a map of contexts f : X → Y with
--
--     f^* : B_Y → B_X      (pullback / context extension)
--     f_* : B_X → B_Y      (dependent product), f^* ⊣ f_*
--
-- and a section s : Y → X of f (f ∘ s = id), so that pulling back along s
-- undoes pulling back along f:   s^* ∘ f^* ≅ Id.
--
-- Nothing about X, Y, f or s is used except these functors and that
-- isomorphism, so the statement applies to any indexed category with
-- right adjoints to pullback: sets, groupoids, or the contexts of a type
-- theory.
--
-- Result: the unit  K ⇒ f_* f^* K  has a natural retraction
--
--     f_* f^* K  ≅  s^* f^* f_* f^* K  ⇒  s^* f^* K  ≅  K
--
-- ("evaluate at the section"), so by the split-unit descent lemma f^* is
-- comonadic whenever idempotents split in B_Y.  This is the relative form
-- of "necessity-coalgebras along a map with a section are exactly the
-- pulled-back types".

open import Categories.Category using (Category; _[_,_]; _[_≈_]; _[_∘_])
open import Categories.Functor using (Functor; _∘F_) renaming (id to idF)
open import Categories.Adjoint using (Adjoint; _⊣_)
open import Categories.NaturalTransformation using (NaturalTransformation; ntHelper)
open import Categories.NaturalTransformation.NaturalIsomorphism using (NaturalIsomorphism)

module SectionRetraction
  {o ℓ e o′ ℓ′ e′} {B : Category o ℓ e} {E : Category o′ ℓ′ e′}
  {f^* : Functor B E} {f_* : Functor E B}
  (adj : f^* ⊣ f_*)
  (s^* : Functor E B)
  (α : NaturalIsomorphism (s^* ∘F f^*) idF)
  where

open import Categories.Functor.Properties using ([_]-resp-square; [_]-resp-∘)
open import Categories.Morphism.Reasoning B

open Category B
open HomReasoning

private
  module f^* = Functor f^*
  module f_* = Functor f_*
  module s^* = Functor s^*
  module Adj = Adjoint adj
  module α   = NaturalIsomorphism α

  T : Obj → Obj
  T K = f_*.F₀ (f^*.F₀ K)

  r : ∀ K → T K ⇒ K
  r K = α.⇒.η K ∘ s^*.F₁ (Adj.counit.η (f^*.F₀ K)) ∘ α.⇐.η (T K)

  r-natural : ∀ {K K′} (g : K ⇒ K′) → r K′ ∘ f_*.F₁ (f^*.F₁ g) ≈ g ∘ r K
  r-natural {K} {K′} g = begin
    (α.⇒.η K′ ∘ s^*.F₁ (Adj.counit.η _) ∘ α.⇐.η (T K′)) ∘ f_*.F₁ (f^*.F₁ g)
      ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
    α.⇒.η K′ ∘ s^*.F₁ (Adj.counit.η _) ∘ α.⇐.η (T K′) ∘ f_*.F₁ (f^*.F₁ g)
      ≈⟨ refl⟩∘⟨ refl⟩∘⟨ α.⇐.commute (f_*.F₁ (f^*.F₁ g)) ⟩
    α.⇒.η K′ ∘ s^*.F₁ (Adj.counit.η _) ∘ s^*.F₁ (f^*.F₁ (f_*.F₁ (f^*.F₁ g))) ∘ α.⇐.η (T K)
      ≈⟨ refl⟩∘⟨ pullˡ ([ s^* ]-resp-square (Adj.counit.commute (f^*.F₁ g))) ⟩
    α.⇒.η K′ ∘ (s^*.F₁ (f^*.F₁ g) ∘ s^*.F₁ (Adj.counit.η _)) ∘ α.⇐.η (T K)
      ≈⟨ refl⟩∘⟨ assoc ⟩
    α.⇒.η K′ ∘ s^*.F₁ (f^*.F₁ g) ∘ s^*.F₁ (Adj.counit.η _) ∘ α.⇐.η (T K)
      ≈⟨ pullˡ (α.⇒.commute g) ⟩
    (g ∘ α.⇒.η K) ∘ s^*.F₁ (Adj.counit.η _) ∘ α.⇐.η (T K)
      ≈⟨ assoc ⟩
    g ∘ α.⇒.η K ∘ s^*.F₁ (Adj.counit.η _) ∘ α.⇐.η (T K)
      ∎

------------------------------------------------------------------------
-- The retraction and its law

ρ : NaturalTransformation (f_* ∘F f^*) idF
ρ = ntHelper record
  { η       = r
  ; commute = r-natural
  }

ρ-retraction : ∀ {K} → r K ∘ Adj.unit.η K ≈ id
ρ-retraction {K} = begin
  (α.⇒.η K ∘ s^*.F₁ (Adj.counit.η _) ∘ α.⇐.η (T K)) ∘ Adj.unit.η K
    ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
  α.⇒.η K ∘ s^*.F₁ (Adj.counit.η _) ∘ α.⇐.η (T K) ∘ Adj.unit.η K
    ≈⟨ refl⟩∘⟨ refl⟩∘⟨ α.⇐.commute (Adj.unit.η K) ⟩
  α.⇒.η K ∘ s^*.F₁ (Adj.counit.η _) ∘ s^*.F₁ (f^*.F₁ (Adj.unit.η K)) ∘ α.⇐.η K
    ≈⟨ refl⟩∘⟨ pullˡ ([ s^* ]-resp-∘ Adj.zig ○ s^*.identity) ⟩
  α.⇒.η K ∘ id ∘ α.⇐.η K
    ≈⟨ refl⟩∘⟨ identityˡ ⟩
  α.⇒.η K ∘ α.⇐.η K
    ≈⟨ α.iso.isoʳ K ⟩
  id
    ∎

------------------------------------------------------------------------
-- Consequence: f^* is comonadic (given split idempotents in B)

open import SplitUnitComonadicity adj ρ ρ-retraction public
