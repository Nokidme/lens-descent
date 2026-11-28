{-# OPTIONS --without-K --safe #-}

-- Split base change composes.
--
-- For composable maps of contexts  X --f--> Y --g--> Z :
--
--     g^* ⊣ g_*  between the types over Z and over Y, with retraction ρ₁
--     f^* ⊣ f_*  between the types over Y and over X, with retraction ρ₂
--
-- the composite adjunction  (g f)^* = f^* g^*  ⊣  g_* f_* = (g f)_*  has
-- the retraction
--
--     g_* f_* f^* g^* K  ⇒  g_* g^* K  ⇒  K .
--
-- So the hypotheses of the relative lens–modality theorem are stable
-- under composition: if it applies along f and along g, it applies along
-- g ∘ f, with view  Q_{g f} = g_* f_* f^* g^* unit.  This is the
-- functoriality that a six-functor formalism packages.
--
-- (The adjunction is built by hand, with unit and counit given by the
-- evident composites, so that no unitors or associators of functor
-- composition appear in the statements.)

open import Categories.Category using (Category; _[_≈_]; _[_∘_])
open import Categories.Functor using (Functor; _∘F_) renaming (id to idF)
open import Categories.Adjoint using (Adjoint; _⊣_)
open import Categories.NaturalTransformation using (NaturalTransformation; ntHelper)

module SplitComposition
  {o₁ ℓ₁ e₁ o₂ ℓ₂ e₂ o₃ ℓ₃ e₃}
  {C : Category o₁ ℓ₁ e₁} {D : Category o₂ ℓ₂ e₂} {E : Category o₃ ℓ₃ e₃}
  {L₁ : Functor C D} {R₁ : Functor D C}
  {L₂ : Functor D E} {R₂ : Functor E D}
  (adj₁ : L₁ ⊣ R₁)
  (ρ₁ : NaturalTransformation (R₁ ∘F L₁) idF)
  (ρ₁η₁ : ∀ {K} → C [ C [ NaturalTransformation.η ρ₁ K ∘ NaturalTransformation.η (Adjoint.unit adj₁) K ]
                    ≈ Category.id C ])
  (adj₂ : L₂ ⊣ R₂)
  (ρ₂ : NaturalTransformation (R₂ ∘F L₂) idF)
  (ρ₂η₂ : ∀ {K} → D [ D [ NaturalTransformation.η ρ₂ K ∘ NaturalTransformation.η (Adjoint.unit adj₂) K ]
                    ≈ Category.id D ])
  where

open import Categories.Functor.Properties using ([_]-resp-square; [_]-resp-∘)
import Categories.Morphism.Reasoning as MR

private
  module C = Category C
  module D = Category D
  module E = Category E
  module L₁ = Functor L₁
  module R₁ = Functor R₁
  module L₂ = Functor L₂
  module R₂ = Functor R₂
  module A₁ = Adjoint adj₁
  module A₂ = Adjoint adj₂
  module η₁ = A₁.unit
  module ε₁ = A₁.counit
  module η₂ = A₂.unit
  module ε₂ = A₂.counit
  module ρ₁ = NaturalTransformation ρ₁
  module ρ₂ = NaturalTransformation ρ₂
  module MC = MR C
  module MD = MR D
  module ME = MR E

------------------------------------------------------------------------
-- The composite adjunction

private
  L : Functor C E
  L = L₂ ∘F L₁

  R : Functor E C
  R = R₁ ∘F R₂

  u : ∀ K → K C.⇒ R₁.F₀ (R₂.F₀ (L₂.F₀ (L₁.F₀ K)))
  u K = R₁.F₁ (η₂.η (L₁.F₀ K)) C.∘ η₁.η K

  c : ∀ X → L₂.F₀ (L₁.F₀ (R₁.F₀ (R₂.F₀ X))) E.⇒ X
  c X = ε₂.η X E.∘ L₂.F₁ (ε₁.η (R₂.F₀ X))

  u-natural : ∀ {K K′} (g : K C.⇒ K′) →
              u K′ C.∘ g C.≈ R₁.F₁ (R₂.F₁ (L₂.F₁ (L₁.F₁ g))) C.∘ u K
  u-natural {K} {K′} g = begin
    (R₁.F₁ (η₂.η (L₁.F₀ K′)) ∘ η₁.η K′) ∘ g                      ≈⟨ assoc ⟩
    R₁.F₁ (η₂.η (L₁.F₀ K′)) ∘ η₁.η K′ ∘ g                        ≈⟨ refl⟩∘⟨ η₁.commute g ⟩
    R₁.F₁ (η₂.η (L₁.F₀ K′)) ∘ R₁.F₁ (L₁.F₁ g) ∘ η₁.η K           ≈⟨ pullˡ ([ R₁ ]-resp-square (η₂.commute (L₁.F₁ g))) ⟩
    (R₁.F₁ (R₂.F₁ (L₂.F₁ (L₁.F₁ g))) ∘ R₁.F₁ (η₂.η (L₁.F₀ K))) ∘ η₁.η K  ≈⟨ assoc ⟩
    R₁.F₁ (R₂.F₁ (L₂.F₁ (L₁.F₁ g))) ∘ R₁.F₁ (η₂.η (L₁.F₀ K)) ∘ η₁.η K    ∎
    where open C ; open C.HomReasoning ; open MC

  c-natural : ∀ {X X′} (h : X E.⇒ X′) →
              c X′ E.∘ L₂.F₁ (L₁.F₁ (R₁.F₁ (R₂.F₁ h))) E.≈ h E.∘ c X
  c-natural {X} {X′} h = begin
    (ε₂.η X′ ∘ L₂.F₁ (ε₁.η (R₂.F₀ X′))) ∘ L₂.F₁ (L₁.F₁ (R₁.F₁ (R₂.F₁ h)))   ≈⟨ assoc ⟩
    ε₂.η X′ ∘ L₂.F₁ (ε₁.η (R₂.F₀ X′)) ∘ L₂.F₁ (L₁.F₁ (R₁.F₁ (R₂.F₁ h)))     ≈⟨ refl⟩∘⟨ [ L₂ ]-resp-square (ε₁.commute (R₂.F₁ h)) ⟩
    ε₂.η X′ ∘ L₂.F₁ (R₂.F₁ h) ∘ L₂.F₁ (ε₁.η (R₂.F₀ X))                      ≈⟨ pullˡ (ε₂.commute h) ⟩
    (h ∘ ε₂.η X) ∘ L₂.F₁ (ε₁.η (R₂.F₀ X))                                   ≈⟨ assoc ⟩
    h ∘ ε₂.η X ∘ L₂.F₁ (ε₁.η (R₂.F₀ X))                                     ∎
    where open E ; open E.HomReasoning ; open ME

  zig-inner : ∀ K → ε₁.η (R₂.F₀ (L₂.F₀ (L₁.F₀ K))) D.∘ L₁.F₁ (u K) D.≈ η₂.η (L₁.F₀ K)
  zig-inner K = begin
    ε₁.η (R₂.F₀ (L₂.F₀ (L₁.F₀ K))) ∘ L₁.F₁ (R₁.F₁ (η₂.η (L₁.F₀ K)) C.∘ η₁.η K)          ≈⟨ refl⟩∘⟨ L₁.homomorphism ⟩
    ε₁.η (R₂.F₀ (L₂.F₀ (L₁.F₀ K))) ∘ L₁.F₁ (R₁.F₁ (η₂.η (L₁.F₀ K))) ∘ L₁.F₁ (η₁.η K)    ≈⟨ pullˡ (ε₁.commute (η₂.η (L₁.F₀ K))) ⟩
    (η₂.η (L₁.F₀ K) ∘ ε₁.η (L₁.F₀ K)) ∘ L₁.F₁ (η₁.η K)                                  ≈⟨ cancelʳ A₁.zig ⟩
    η₂.η (L₁.F₀ K)                                                                      ∎
    where open D ; open D.HomReasoning ; open MD

  zig′ : ∀ K → c (L₂.F₀ (L₁.F₀ K)) E.∘ L₂.F₁ (L₁.F₁ (u K)) E.≈ E.id
  zig′ K = begin
    (ε₂.η (L₂.F₀ (L₁.F₀ K)) ∘ L₂.F₁ (ε₁.η (R₂.F₀ (L₂.F₀ (L₁.F₀ K))))) ∘ L₂.F₁ (L₁.F₁ (u K))  ≈⟨ assoc ⟩
    ε₂.η (L₂.F₀ (L₁.F₀ K)) ∘ L₂.F₁ (ε₁.η (R₂.F₀ (L₂.F₀ (L₁.F₀ K)))) ∘ L₂.F₁ (L₁.F₁ (u K))    ≈⟨ refl⟩∘⟨ [ L₂ ]-resp-∘ (zig-inner K) ⟩
    ε₂.η (L₂.F₀ (L₁.F₀ K)) ∘ L₂.F₁ (η₂.η (L₁.F₀ K))                                          ≈⟨ A₂.zig ⟩
    E.id                                                                                     ∎
    where open E ; open E.HomReasoning ; open ME

  zag-inner : ∀ X → R₂.F₁ (c X) D.∘ η₂.η (L₁.F₀ (R₁.F₀ (R₂.F₀ X))) D.≈ ε₁.η (R₂.F₀ X)
  zag-inner X = begin
    R₂.F₁ (ε₂.η X E.∘ L₂.F₁ (ε₁.η (R₂.F₀ X))) ∘ η₂.η (L₁.F₀ (R₁.F₀ (R₂.F₀ X)))             ≈⟨ R₂.homomorphism ⟩∘⟨refl ⟩
    (R₂.F₁ (ε₂.η X) ∘ R₂.F₁ (L₂.F₁ (ε₁.η (R₂.F₀ X)))) ∘ η₂.η (L₁.F₀ (R₁.F₀ (R₂.F₀ X)))     ≈⟨ pullʳ (η₂.sym-commute (ε₁.η (R₂.F₀ X))) ⟩
    R₂.F₁ (ε₂.η X) ∘ η₂.η (R₂.F₀ X) ∘ ε₁.η (R₂.F₀ X)                                       ≈⟨ cancelˡ A₂.zag ⟩
    ε₁.η (R₂.F₀ X)                                                                         ∎
    where open D ; open D.HomReasoning ; open MD

  zag′ : ∀ X → R₁.F₁ (R₂.F₁ (c X)) C.∘ u (R₁.F₀ (R₂.F₀ X)) C.≈ C.id
  zag′ X = begin
    R₁.F₁ (R₂.F₁ (c X)) ∘ R₁.F₁ (η₂.η (L₁.F₀ (R₁.F₀ (R₂.F₀ X)))) ∘ η₁.η (R₁.F₀ (R₂.F₀ X))  ≈⟨ pullˡ ([ R₁ ]-resp-∘ (zag-inner X)) ⟩
    R₁.F₁ (ε₁.η (R₂.F₀ X)) ∘ η₁.η (R₁.F₀ (R₂.F₀ X))                                        ≈⟨ A₁.zag ⟩
    C.id                                                                                   ∎
    where open C ; open C.HomReasoning ; open MC

adj : L ⊣ R
adj = record
  { unit   = ntHelper record { η = u ; commute = u-natural }
  ; counit = ntHelper record { η = c ; commute = c-natural }
  ; zig    = λ {K} → zig′ K
  ; zag    = λ {X} → zag′ X
  }

------------------------------------------------------------------------
-- The composite retraction

private
  r : ∀ K → R₁.F₀ (R₂.F₀ (L₂.F₀ (L₁.F₀ K))) C.⇒ K
  r K = ρ₁.η K C.∘ R₁.F₁ (ρ₂.η (L₁.F₀ K))

  r-natural : ∀ {K K′} (g : K C.⇒ K′) →
              r K′ C.∘ R₁.F₁ (R₂.F₁ (L₂.F₁ (L₁.F₁ g))) C.≈ g C.∘ r K
  r-natural {K} {K′} g = begin
    (ρ₁.η K′ ∘ R₁.F₁ (ρ₂.η (L₁.F₀ K′))) ∘ R₁.F₁ (R₂.F₁ (L₂.F₁ (L₁.F₁ g)))   ≈⟨ assoc ⟩
    ρ₁.η K′ ∘ R₁.F₁ (ρ₂.η (L₁.F₀ K′)) ∘ R₁.F₁ (R₂.F₁ (L₂.F₁ (L₁.F₁ g)))     ≈⟨ refl⟩∘⟨ [ R₁ ]-resp-square (ρ₂.commute (L₁.F₁ g)) ⟩
    ρ₁.η K′ ∘ R₁.F₁ (L₁.F₁ g) ∘ R₁.F₁ (ρ₂.η (L₁.F₀ K))                      ≈⟨ pullˡ (ρ₁.commute g) ⟩
    (g ∘ ρ₁.η K) ∘ R₁.F₁ (ρ₂.η (L₁.F₀ K))                                   ≈⟨ assoc ⟩
    g ∘ ρ₁.η K ∘ R₁.F₁ (ρ₂.η (L₁.F₀ K))                                     ∎
    where open C ; open C.HomReasoning ; open MC

ρ : NaturalTransformation (R ∘F L) idF
ρ = ntHelper record { η = r ; commute = r-natural }

ρ-retraction : ∀ {K} → r K C.∘ u K C.≈ C.id
ρ-retraction {K} = begin
  (ρ₁.η K ∘ R₁.F₁ (ρ₂.η (L₁.F₀ K))) ∘ R₁.F₁ (η₂.η (L₁.F₀ K)) ∘ η₁.η K   ≈⟨ center ([ R₁ ]-resp-∘ ρ₂η₂ ○ R₁.identity) ⟩
  ρ₁.η K ∘ C.id ∘ η₁.η K                                                ≈⟨ refl⟩∘⟨ identityˡ ⟩
  ρ₁.η K ∘ η₁.η K                                                       ≈⟨ ρ₁η₁ ⟩
  C.id                                                                  ∎
  where open C ; open C.HomReasoning ; open MC

------------------------------------------------------------------------
-- Consequence: pullback along the composite is comonadic

open import SplitUnitComonadicity adj ρ ρ-retraction public
