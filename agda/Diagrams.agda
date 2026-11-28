{-# OPTIONS --without-K --safe #-}

-- Dependent types over a category of worlds, and the necessity comonad.
--
-- This generalizes Families from a SET W of worlds to a CATEGORY J of
-- worlds.  The case of interest is J a groupoid: a homotopy 1-type, with
-- morphisms read as paths (gauge transformations between configurations).
-- A J-dependent type is then a functor H : J → B (a local system), and
-- H₁ u is transport along the path u.
--
-- Assume B has J-shaped limits.  Then
--
--     Δ   : B → [J , B]        K ↦ constant diagram        (p^*)
--     lim : [J , B] → B                                    (p_*)
--
-- are adjoint, Δ ⊣ lim, and induce the necessity comonad □ = Δ ∘ lim on
-- J-dependent types.  For J = BG and B vector spaces, lim H is the space
-- of invariants and □ H is the invariants with trivial action.
--
-- Results.
--
--   * (Trivial) Any counital coaction  σ : H ⇒ □ H  forces transport in H
--     to be path-independent, and every loop to act as the identity.  No
--     point of J, no idempotent splitting, no coassociativity is needed.
--     This is gauge invariance: a J-dependent type that admits a
--     necessity structure has trivial holonomy.
--
--   * (Pointed) If J has an object j₀, the unit of Δ ⊣ lim has a natural
--     retraction (projection at j₀), so by the split-unit descent lemma
--     □-coalgebras are exactly the constant diagrams, as soon as
--     idempotents split in B.
--
-- Scope: the coefficient category B is an ordinary category.  With such
-- coefficients a context only matters through its fundamental groupoid,
-- so groupoids are as far as this formulation can see.  Higher homotopy
-- of the context needs higher coefficients, which this development does
-- not have.

open import Level
open import Categories.Category using (Category; _[_,_])
open import Categories.Functor using (Functor; _∘F_) renaming (id to idF)
import Categories.Diagram.Limit as Lim

module Diagrams
  {o ℓ e o′ ℓ′ e′} (B : Category o ℓ e) (J : Category o′ ℓ′ e′)
  (lims : ∀ (F : Functor J B) → Lim.Limit F)
  where

open import Categories.Adjoint using (Adjoint; _⊣_)
open import Categories.NaturalTransformation using (NaturalTransformation; ntHelper)
open import Categories.Category.Construction.Functors using (Functors)
import Categories.Diagram.Cone as Co
open import Categories.Morphism.Reasoning B

open Category B
open HomReasoning

private
  module J = Category J
  module L (F : Functor J B) = Lim.Limit (lims F)

------------------------------------------------------------------------
-- Limits: tupling and joint monicity of the projections

private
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

------------------------------------------------------------------------
-- J-dependent types

Diag : Category (o ⊔ ℓ ⊔ e ⊔ o′ ⊔ ℓ′ ⊔ e′) (o′ ⊔ ℓ′ ⊔ ℓ ⊔ e) (o′ ⊔ e)
Diag = Functors J B

constF : Obj → Functor J B
constF K = record
  { F₀           = λ _ → K
  ; F₁           = λ _ → id
  ; identity     = Equiv.refl
  ; homomorphism = ⟺ identity²
  ; F-resp-≈     = λ _ → Equiv.refl
  }

Δ : Functor B Diag
Δ = record
  { F₀           = constF
  ; F₁           = λ f → ntHelper record { η = λ _ → f ; commute = λ _ → id-comm }
  ; identity     = Equiv.refl
  ; homomorphism = Equiv.refl
  ; F-resp-≈     = λ eq → eq
  }

lim : Functor Diag B
lim = record
  { F₀           = L.apex
  ; F₁           = lim₁
  ; identity     = λ {F} → jointly-monic F _ _ (λ j → L.commute F ○ id-comm-sym)
  ; homomorphism = λ {F} {G} {H} → jointly-monic H _ _ (λ j →
      L.commute H ○ assoc ○ ⟺ (pullˡ (L.commute H) ○ pullʳ (L.commute G)))
  ; F-resp-≈     = λ {F} {G} eq → jointly-monic G _ _ (λ j →
      L.commute G ○ ∘-resp-≈ˡ eq ○ ⟺ (L.commute G))
  }
  where
    lim₁ : ∀ {F G : Functor J B} → NaturalTransformation F G → L.apex F ⇒ L.apex G
    lim₁ {F} {G} α =
      tuple G (λ j → α.η j ∘ L.proj F j)
              (λ u → pullˡ (α.sym-commute u) ○ pullʳ (L.limit-commute F u))
      where module α = NaturalTransformation α

private
  module lim = Functor lim

  -- the diagonal K ⇒ lim (Δ K)
  diag : ∀ K → K ⇒ L.apex (constF K)
  diag K = tuple (constF K) (λ _ → id) (λ _ → identity²)

Δ⊣lim : Δ ⊣ lim
Δ⊣lim = record
  { unit   = ntHelper record
      { η       = diag
      ; commute = λ {K} {K′} f → jointly-monic (constF K′) _ _ (λ j →
          (pullˡ (L.commute (constF K′)) ○ identityˡ)
          ○ ⟺ (pullˡ (L.commute (constF K′))
               ○ pullʳ (L.commute (constF K))
               ○ identityʳ))
      }
  ; counit = ntHelper record
      { η       = λ F → ntHelper record
          { η       = L.proj F
          ; commute = λ u → identityʳ ○ ⟺ (L.limit-commute F u)
          }
      ; commute = λ {F} {G} α → L.commute G
      }
  ; zig    = λ {K} → L.commute (constF K)
  ; zag    = λ {F} → jointly-monic F _ _ (λ j →
      pullˡ (L.commute F) ○ pullʳ (L.commute (constF (L.apex F))))
  }

private
  module Adj = Adjoint Δ⊣lim

------------------------------------------------------------------------
-- Gauge invariance: a counital coaction trivializes transport.
--
-- σ : H ⇒ □ H is a family  σ j : H j ⇒ lim H  natural in j; counitality
-- says that projecting back at j recovers the identity.

module Gauge
  (H : Functor J B)
  (σ : ∀ j → Functor.F₀ H j ⇒ L.apex H)
  (σ-natural : ∀ {j j′} (u : J [ j , j′ ]) → σ j′ ∘ Functor.F₁ H u ≈ σ j)
  (counital : ∀ j → L.proj H j ∘ σ j ≈ id)
  where
  private
    module H = Functor H

  -- transport along u depends only on its endpoints
  transport : ∀ {j j′} (u : J [ j , j′ ]) → H.F₁ u ≈ L.proj H j′ ∘ σ j
  transport {j} {j′} u = introˡ (counital j′) ○ pullʳ (σ-natural u)

  path-independent : ∀ {j j′} (u v : J [ j , j′ ]) → H.F₁ u ≈ H.F₁ v
  path-independent u v = transport u ○ ⟺ (transport v)

  -- every loop acts as the identity: trivial holonomy
  loops-trivial : ∀ {j} (u : J [ j , j ]) → H.F₁ u ≈ id
  loops-trivial {j} u = transport u ○ counital j

------------------------------------------------------------------------
-- Measurement-controlled maps are coherent maps on total types

module Deferred {H H′ : Functor J B} where

  coherent : NaturalTransformation (constF (L.apex H)) H′ → L.apex H ⇒ L.apex H′
  coherent = Adj.Ladjunct

  controlled : L.apex H ⇒ L.apex H′ → NaturalTransformation (constF (L.apex H)) H′
  controlled = Adj.Radjunct

------------------------------------------------------------------------
-- With an object of J: necessity-coalgebras are the constant diagrams

module Pointed (j₀ : J.Obj) where

  ρ : NaturalTransformation (lim ∘F Δ) idF
  ρ = ntHelper record
    { η       = λ K → L.proj (constF K) j₀
    ; commute = λ {K} {K′} f → L.commute (constF K′)
    }

  ρ-retraction : ∀ {K} → L.proj (constF K) j₀ ∘ diag K ≈ id
  ρ-retraction {K} = L.commute (constF K)

  open import SplitUnitComonadicity Δ⊣lim ρ ρ-retraction public
    renaming ( G                   to □
             ; Comodule            to □-Coalgebra
             ; Comodule⇒           to □-Hom
             ; CoEilenbergMoore    to □-Coalgebras
             ; Comparison          to Constant
             ; Comparison-faithful to Constant-faithful
             ; Comparison-full     to Constant-full
             ; Comparison-esssurj  to Constant-esssurj
             )

  -- Gauge invariance for □-coalgebras
  module _ (X : □-Coalgebra) where
    private
      module X = □-Coalgebra X
      module σ = NaturalTransformation X.coaction
      module G = Gauge X.A σ.η
                   (λ u → σ.commute u ○ identityˡ)
                   (λ j → X.identity)

    coalgebra-path-independent : ∀ {j j′} (u v : J [ j , j′ ]) →
                                 Functor.F₁ X.A u ≈ Functor.F₁ X.A v
    coalgebra-path-independent = G.path-independent

    coalgebra-loops-trivial : ∀ {j} (u : J [ j , j ]) → Functor.F₁ X.A u ≈ id
    coalgebra-loops-trivial = G.loops-trivial
