{-# OPTIONS --without-K --safe #-}

-- Composition of linear optics.
--
-- Optics  p : S ⇸ A  and  q : A ⇸ B  compose by tensoring residuals:
--
--     ⟨ l′ | r′ ⟩ ⊚ ⟨ l | r ⟩
--       = ⟨ α⁻¹ ∘ (id ⊗ l′) ∘ l  |  r ∘ (id ⊗ r′) ∘ α ⟩
--
-- with residual  P ⊗ N  when p has residual P and q has residual N.
--
-- This file shows:
--
--   * composition is well defined on optics: it respects the coend
--     relation in both arguments (⊚-respˡ, ⊚-respʳ);
--   * complements multiply: if p has constant complement K and q has
--     constant complement K′, then q ⊚ p has constant complement K ⊗ K′
--     (compose-cc).  No hypotheses on the category beyond monoidal closure;
--   * hence, under the hypotheses of the constant-complement theorem
--     (split idempotents, views with the unit as a retract), lawful optics
--     are closed under composition (compose-lawful);
--   * composition is associative and unital up to the coend relation, so
--     linear optics form a category (Optics);
--   * two constant-complement presentations related by a map of
--     complements present the same optic (same-optic);
--   * an isomorphism S ≅ A is an optic with complement the unit, so optics
--     transport along isomorphisms of their state, and constant-complement
--     form (hence lawfulness) is preserved (transport-cc).  This is the
--     1-categorical form of "lenses compose with paths".
--
-- No symmetry is used, and nothing cartesian.

open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)

module OpticComposition
  {o ℓ e} {C : Category o ℓ e} {M : Monoidal C} (Cl : Closed M)
  where

open import Level using (_⊔_)
import Categories.Morphism as Mor
import Categories.Morphism.Idempotent as Idem

open Category C
open Closed Cl
open import Categories.Category.Monoidal.Reasoning M
open import Categories.Morphism.Reasoning C

open import MonoidalCoherence M
  using (id⊗-inverse; pentagon-solved; coherence₁)

import LinearOptic
import OpticComplement

private
  α⇒ : ∀ {X Y Z} → (X ⊗₀ Y) ⊗₀ Z ⇒ X ⊗₀ (Y ⊗₀ Z)
  α⇒ = associator.from

  α⇐ : ∀ {X Y Z} → X ⊗₀ (Y ⊗₀ Z) ⇒ (X ⊗₀ Y) ⊗₀ Z
  α⇐ = associator.to

  -- naturality of the associator, in the shapes used below
  α⇐-natˡ : ∀ {P P′ N B} (f : P ⇒ P′) →
            (f ⊗₁ id {N}) ⊗₁ id {B} ∘ α⇐ ≈ α⇐ ∘ f ⊗₁ id
  α⇐-natˡ f = ⟺ assoc-commute-to ○ (refl⟩∘⟨ (refl⟩⊗⟨ ⊗.identity))

  α⇐-natᵐ : ∀ {P N N′ B} (g : N ⇒ N′) →
            (id {P} ⊗₁ g) ⊗₁ id {B} ∘ α⇐ ≈ α⇐ ∘ id ⊗₁ (g ⊗₁ id)
  α⇐-natᵐ g = ⟺ assoc-commute-to

  α⇒-natˡ : ∀ {P P′ N B} (f : P ⇒ P′) →
            α⇒ ∘ (f ⊗₁ id {N}) ⊗₁ id {B} ≈ f ⊗₁ id ∘ α⇒
  α⇒-natˡ f = assoc-commute-from ○ ((refl⟩⊗⟨ ⊗.identity) ⟩∘⟨refl)

  α⇒-natᵐ : ∀ {P N N′ B} (g : N ⇒ N′) →
            α⇒ ∘ (id {P} ⊗₁ g) ⊗₁ id {B} ≈ id ⊗₁ (g ⊗₁ id) ∘ α⇒
  α⇒-natᵐ g = assoc-commute-from

  -- maps on different tensor factors commute
  swap-factors : ∀ {X X′ Y Y′} {f : X ⇒ X′} {g : Y ⇒ Y′} →
                 id ⊗₁ g ∘ f ⊗₁ id ≈ f ⊗₁ id ∘ id ⊗₁ g
  swap-factors = ⟺ serialize₂₁ ○ serialize₁₂

  -- id ⊗ - on a triple composite
  split₃ : ∀ {P X Y Z V} {a : Z ⇒ V} {b : Y ⇒ Z} {c : X ⇒ Y} →
           id {P} ⊗₁ (a ∘ b ∘ c) ≈ id ⊗₁ a ∘ id ⊗₁ b ∘ id ⊗₁ c
  split₃ = split₂ˡ ○ (refl⟩∘⟨ split₂ˡ)

SplitIdempotents : Set (o ⊔ ℓ ⊔ e)
SplitIdempotents = ∀ {X} (f : X ⇒ X) → f ∘ f ≈ f → Idem.IsSplitIdempotent C f

------------------------------------------------------------------------
-- Composition

module _ {A B : Obj} where
  private
    module OA = LinearOptic Cl A
    module OB = LinearOptic Cl B

  infixr 9 _⊚_

  _⊚_ : ∀ {S} → OB.PreOptic A → OA.PreOptic S → OB.PreOptic S
  OB.optic l′ r′ ⊚ OA.optic l r =
    OB.optic (α⇐ ∘ id ⊗₁ l′ ∘ l) (r ∘ id ⊗₁ r′ ∘ α⇒)

  -- well defined in the first optic
  ⊚-respʳ : ∀ {S} (q : OB.PreOptic A) {p p′ : OA.PreOptic S} →
            p OA.∼ p′ → (q ⊚ p) OB.∼ (q ⊚ p′)
  ⊚-respʳ (OB.optic l′ r′) (OA.∼-slide f l r) =
    OB.∼-trans (OB.∼-cong eqL Equiv.refl)
   (OB.∼-trans (OB.∼-slide (f ⊗₁ id) (α⇐ ∘ id ⊗₁ l′ ∘ l) (r ∘ id ⊗₁ r′ ∘ α⇒))
               (OB.∼-cong Equiv.refl eqR))
    where
      eqL : α⇐ ∘ id ⊗₁ l′ ∘ f ⊗₁ id ∘ l ≈ (f ⊗₁ id) ⊗₁ id ∘ α⇐ ∘ id ⊗₁ l′ ∘ l
      eqL = begin
        α⇐ ∘ id ⊗₁ l′ ∘ f ⊗₁ id ∘ l             ≈⟨ refl⟩∘⟨ pullˡ swap-factors ⟩
        α⇐ ∘ (f ⊗₁ id ∘ id ⊗₁ l′) ∘ l           ≈⟨ refl⟩∘⟨ assoc ⟩
        α⇐ ∘ f ⊗₁ id ∘ id ⊗₁ l′ ∘ l             ≈⟨ pullˡ (⟺ (α⇐-natˡ f)) ⟩
        ((f ⊗₁ id) ⊗₁ id ∘ α⇐) ∘ id ⊗₁ l′ ∘ l   ≈⟨ assoc ⟩
        (f ⊗₁ id) ⊗₁ id ∘ α⇐ ∘ id ⊗₁ l′ ∘ l     ∎

      eqR : (r ∘ id ⊗₁ r′ ∘ α⇒) ∘ (f ⊗₁ id) ⊗₁ id ≈ (r ∘ f ⊗₁ id) ∘ id ⊗₁ r′ ∘ α⇒
      eqR = begin
        (r ∘ id ⊗₁ r′ ∘ α⇒) ∘ (f ⊗₁ id) ⊗₁ id   ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
        r ∘ id ⊗₁ r′ ∘ α⇒ ∘ (f ⊗₁ id) ⊗₁ id     ≈⟨ refl⟩∘⟨ refl⟩∘⟨ α⇒-natˡ f ⟩
        r ∘ id ⊗₁ r′ ∘ f ⊗₁ id ∘ α⇒             ≈⟨ refl⟩∘⟨ pullˡ swap-factors ⟩
        r ∘ (f ⊗₁ id ∘ id ⊗₁ r′) ∘ α⇒           ≈⟨ refl⟩∘⟨ assoc ⟩
        r ∘ f ⊗₁ id ∘ id ⊗₁ r′ ∘ α⇒             ≈⟨ sym-assoc ⟩
        (r ∘ f ⊗₁ id) ∘ id ⊗₁ r′ ∘ α⇒           ∎
  ⊚-respʳ (OB.optic l′ r′) (OA.∼-cong l≈ r≈) =
    OB.∼-cong (refl⟩∘⟨ refl⟩∘⟨ l≈) (r≈ ⟩∘⟨refl)
  ⊚-respʳ q (OA.∼-sym e)      = OB.∼-sym (⊚-respʳ q e)
  ⊚-respʳ q (OA.∼-trans e e′) = OB.∼-trans (⊚-respʳ q e) (⊚-respʳ q e′)

  -- well defined in the second optic
  ⊚-respˡ : ∀ {S} {q q′ : OB.PreOptic A} → q OB.∼ q′ → (p : OA.PreOptic S) →
            (q ⊚ p) OB.∼ (q′ ⊚ p)
  ⊚-respˡ (OB.∼-slide g l′ r′) (OA.optic l r) =
    OB.∼-trans (OB.∼-cong eqL Equiv.refl)
   (OB.∼-trans (OB.∼-slide (id ⊗₁ g) (α⇐ ∘ id ⊗₁ l′ ∘ l) (r ∘ id ⊗₁ r′ ∘ α⇒))
               (OB.∼-cong Equiv.refl eqR))
    where
      eqL : α⇐ ∘ id ⊗₁ (g ⊗₁ id ∘ l′) ∘ l ≈ (id ⊗₁ g) ⊗₁ id ∘ α⇐ ∘ id ⊗₁ l′ ∘ l
      eqL = begin
        α⇐ ∘ id ⊗₁ (g ⊗₁ id ∘ l′) ∘ l                 ≈⟨ refl⟩∘⟨ (split₂ˡ ⟩∘⟨refl) ⟩
        α⇐ ∘ (id ⊗₁ (g ⊗₁ id) ∘ id ⊗₁ l′) ∘ l         ≈⟨ refl⟩∘⟨ assoc ⟩
        α⇐ ∘ id ⊗₁ (g ⊗₁ id) ∘ id ⊗₁ l′ ∘ l           ≈⟨ pullˡ (⟺ (α⇐-natᵐ g)) ⟩
        ((id ⊗₁ g) ⊗₁ id ∘ α⇐) ∘ id ⊗₁ l′ ∘ l         ≈⟨ assoc ⟩
        (id ⊗₁ g) ⊗₁ id ∘ α⇐ ∘ id ⊗₁ l′ ∘ l           ∎

      eqR : (r ∘ id ⊗₁ r′ ∘ α⇒) ∘ (id ⊗₁ g) ⊗₁ id ≈ r ∘ id ⊗₁ (r′ ∘ g ⊗₁ id) ∘ α⇒
      eqR = begin
        (r ∘ id ⊗₁ r′ ∘ α⇒) ∘ (id ⊗₁ g) ⊗₁ id         ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
        r ∘ id ⊗₁ r′ ∘ α⇒ ∘ (id ⊗₁ g) ⊗₁ id           ≈⟨ refl⟩∘⟨ refl⟩∘⟨ α⇒-natᵐ g ⟩
        r ∘ id ⊗₁ r′ ∘ id ⊗₁ (g ⊗₁ id) ∘ α⇒           ≈⟨ refl⟩∘⟨ pullˡ (⟺ split₂ˡ) ⟩
        r ∘ id ⊗₁ (r′ ∘ g ⊗₁ id) ∘ α⇒                 ∎
  ⊚-respˡ (OB.∼-cong l≈ r≈) (OA.optic l r) =
    OB.∼-cong (refl⟩∘⟨ (refl⟩⊗⟨ l≈) ⟩∘⟨refl) (refl⟩∘⟨ (refl⟩⊗⟨ r≈) ⟩∘⟨refl)
  ⊚-respˡ (OB.∼-sym e) p      = OB.∼-sym (⊚-respˡ e p)
  ⊚-respˡ (OB.∼-trans e e′) p = OB.∼-trans (⊚-respˡ e p) (⊚-respˡ e′ p)

  ----------------------------------------------------------------------
  -- Complements multiply

  compose-cc : ∀ {S} {p : OA.PreOptic S} {q : OB.PreOptic A} →
               OA.ConstantComplement p → OB.ConstantComplement q →
               OB.ConstantComplement (q ⊚ p)
  compose-cc {S} {p} {q} ccp ccq = record
    { complement = P.complement ⊗₀ Q.complement
    ; l          = α⇐ ∘ id ⊗₁ Q.l ∘ P.l
    ; r          = P.r ∘ id ⊗₁ Q.r ∘ α⇒
    ; r∘l        = begin
        (P.r ∘ id ⊗₁ Q.r ∘ α⇒) ∘ α⇐ ∘ id ⊗₁ Q.l ∘ P.l   ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
        P.r ∘ id ⊗₁ Q.r ∘ α⇒ ∘ α⇐ ∘ id ⊗₁ Q.l ∘ P.l     ≈⟨ refl⟩∘⟨ refl⟩∘⟨ cancelˡ associator.isoʳ ⟩
        P.r ∘ id ⊗₁ Q.r ∘ id ⊗₁ Q.l ∘ P.l               ≈⟨ refl⟩∘⟨ cancelˡ (id⊗-inverse Q.r∘l) ⟩
        P.r ∘ P.l                                       ≈⟨ P.r∘l ⟩
        id                                              ∎
    ; l∘r        = begin
        (α⇐ ∘ id ⊗₁ Q.l ∘ P.l) ∘ P.r ∘ id ⊗₁ Q.r ∘ α⇒   ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
        α⇐ ∘ id ⊗₁ Q.l ∘ P.l ∘ P.r ∘ id ⊗₁ Q.r ∘ α⇒     ≈⟨ refl⟩∘⟨ refl⟩∘⟨ cancelˡ P.l∘r ⟩
        α⇐ ∘ id ⊗₁ Q.l ∘ id ⊗₁ Q.r ∘ α⇒                 ≈⟨ refl⟩∘⟨ cancelˡ (id⊗-inverse Q.l∘r) ⟩
        α⇐ ∘ α⇒                                         ≈⟨ associator.isoˡ ⟩
        id                                              ∎
    ; represents = OB.∼-trans (⊚-respˡ Q.represents p)
                              (⊚-respʳ (OB.optic Q.l Q.r) P.represents)
    }
    where
      module P = OA.ConstantComplement ccp
      module Q = OB.ConstantComplement ccq

  ----------------------------------------------------------------------
  -- Lawful optics are closed under composition

  module _
    (ptA : unit ⇒ A) (coptA : A ⇒ unit) (retA : coptA ∘ ptA ≈ id)
    (ptB : unit ⇒ B) (coptB : B ⇒ unit) (retB : coptB ∘ ptB ≈ id)
    (splits : SplitIdempotents)
    where
    private
      module CA = OpticComplement Cl A ptA coptA retA
      module CB = OpticComplement Cl B ptB coptB retB

    compose-lawful : ∀ {S} (p : OA.PreOptic S) (q : OB.PreOptic A) →
                     OA.Lawful p → OB.Lawful q → OB.Lawful (q ⊚ p)
    compose-lawful p q lawp lawq =
      OB.constant-complement⇒lawful
        (compose-cc (CA.lawful⇒constant-complement splits p lawp)
                    (CB.lawful⇒constant-complement splits q lawq))

------------------------------------------------------------------------
-- Isomorphisms are optics; transport along them

module _ {A : Obj} where
  private
    module OA = LinearOptic Cl A
    module M = Mor C

  identity : OA.PreOptic A
  identity = OA.optic unitorˡ.to unitorˡ.from

  module _ {S : Obj} (i : S M.≅ A) where
    private module i = M._≅_ i

    iso-optic : OA.PreOptic S
    iso-optic = OA.optic (unitorˡ.to ∘ i.from) (i.to ∘ unitorˡ.from)

    iso-cc : OA.ConstantComplement iso-optic
    iso-cc = record
      { complement = unit
      ; l          = unitorˡ.to ∘ i.from
      ; r          = i.to ∘ unitorˡ.from
      ; r∘l        = begin
          (i.to ∘ unitorˡ.from) ∘ unitorˡ.to ∘ i.from   ≈⟨ cancelInner unitorˡ.isoʳ ⟩
          i.to ∘ i.from                                 ≈⟨ i.isoˡ ⟩
          id                                            ∎
      ; l∘r        = begin
          (unitorˡ.to ∘ i.from) ∘ i.to ∘ unitorˡ.from   ≈⟨ cancelInner i.isoʳ ⟩
          unitorˡ.to ∘ unitorˡ.from                     ≈⟨ unitorˡ.isoˡ ⟩
          id                                            ∎
      ; represents = OA.∼-refl
      }

module _ {A B : Obj} {S : Obj} (i : Mor._≅_ C S A) where
  private
    module OB = LinearOptic Cl B

  -- an optic with state A, transported to the isomorphic state S
  transport : OB.PreOptic A → OB.PreOptic S
  transport q = q ⊚ iso-optic i

  transport-resp : ∀ {q q′ : OB.PreOptic A} → q OB.∼ q′ → transport q OB.∼ transport q′
  transport-resp e = ⊚-respˡ e (iso-optic i)

  transport-cc : ∀ {q : OB.PreOptic A} → OB.ConstantComplement q →
                 OB.ConstantComplement (transport q)
  transport-cc ccq = compose-cc (iso-cc i) ccq

------------------------------------------------------------------------
-- Two constant-complement presentations related by a map of complements
-- present the same optic

module _ {A : Obj} where
  private
    module OA = LinearOptic Cl A

  same-optic : ∀ {S K K′}
    {l : S ⇒ K ⊗₀ A} {r : K ⊗₀ A ⇒ S} {l′ : S ⇒ K′ ⊗₀ A} {r′ : K′ ⊗₀ A ⇒ S}
    (m : K ⇒ K′) →
    l ∘ r ≈ id → r′ ∘ l′ ≈ id → m ⊗₁ id ∘ l ≈ l′ →
    OA.optic l′ r′ OA.∼ OA.optic l r
  same-optic {l = l} {r} {l′} {r′} m lr r′l′ ml =
    OA.∼-trans (OA.∼-cong (⟺ ml) Equiv.refl)
   (OA.∼-trans (OA.∼-slide m l r′)
               (OA.∼-cong Equiv.refl eqR))
    where
      eqR : r′ ∘ m ⊗₁ id ≈ r
      eqR = begin
        r′ ∘ m ⊗₁ id               ≈⟨ introʳ lr ⟩
        (r′ ∘ m ⊗₁ id) ∘ l ∘ r     ≈⟨ assoc ○ (refl⟩∘⟨ sym-assoc) ⟩
        r′ ∘ (m ⊗₁ id ∘ l) ∘ r     ≈⟨ refl⟩∘⟨ (ml ⟩∘⟨refl) ⟩
        r′ ∘ l′ ∘ r                ≈⟨ cancelˡ r′l′ ⟩
        r                          ∎

------------------------------------------------------------------------
-- Unit laws

module _ {A : Obj} where
  private
    module OA = LinearOptic Cl A

  ⊚-identityˡ : ∀ {S} (p : OA.PreOptic S) → (identity ⊚ p) OA.∼ p
  ⊚-identityˡ (OA.optic l r) =
    OA.∼-trans (OA.∼-cong Equiv.refl (refl⟩∘⟨ triangle))
   (OA.∼-trans (OA.∼-sym (OA.∼-slide unitorʳ.from (α⇐ ∘ id ⊗₁ unitorˡ.to ∘ l) r))
               (OA.∼-cong eqL Equiv.refl))
    where
      eqL : unitorʳ.from ⊗₁ id ∘ α⇐ ∘ id ⊗₁ unitorˡ.to ∘ l ≈ l
      eqL = begin
        unitorʳ.from ⊗₁ id ∘ α⇐ ∘ id ⊗₁ unitorˡ.to ∘ l
          ≈⟨ pullˡ ((⟺ triangle ⟩∘⟨refl) ○ cancelʳ associator.isoʳ) ⟩
        id ⊗₁ unitorˡ.from ∘ id ⊗₁ unitorˡ.to ∘ l
          ≈⟨ cancelˡ (id⊗-inverse unitorˡ.isoʳ) ⟩
        l ∎

module _ {A B : Obj} where
  private
    module OB = LinearOptic Cl B

  ⊚-identityʳ : ∀ (q : OB.PreOptic A) → (q ⊚ identity) OB.∼ q
  ⊚-identityʳ (OB.optic l′ r′) =
    OB.∼-trans (OB.∼-cong Equiv.refl eqR)
   (OB.∼-trans (OB.∼-sym (OB.∼-slide unitorˡ.from (α⇐ ∘ id ⊗₁ l′ ∘ unitorˡ.to) r′))
               (OB.∼-cong eqL Equiv.refl))
    where
      eqR : unitorˡ.from ∘ id ⊗₁ r′ ∘ α⇒ ≈ r′ ∘ unitorˡ.from ⊗₁ id
      eqR = begin
        unitorˡ.from ∘ id ⊗₁ r′ ∘ α⇒     ≈⟨ pullˡ unitorˡ-commute-from ⟩
        (r′ ∘ unitorˡ.from) ∘ α⇒         ≈⟨ pullʳ coherence₁ ⟩
        r′ ∘ unitorˡ.from ⊗₁ id          ∎

      eqL : unitorˡ.from ⊗₁ id ∘ α⇐ ∘ id ⊗₁ l′ ∘ unitorˡ.to ≈ l′
      eqL = begin
        unitorˡ.from ⊗₁ id ∘ α⇐ ∘ id ⊗₁ l′ ∘ unitorˡ.to
          ≈⟨ pullˡ ((⟺ coherence₁ ⟩∘⟨refl) ○ cancelʳ associator.isoʳ) ⟩
        unitorˡ.from ∘ id ⊗₁ l′ ∘ unitorˡ.to
          ≈⟨ pullˡ unitorˡ-commute-from ⟩
        (l′ ∘ unitorˡ.from) ∘ unitorˡ.to
          ≈⟨ cancelʳ unitorˡ.isoʳ ⟩
        l′ ∎

------------------------------------------------------------------------
-- Associativity

module _ {A B D : Obj} where
  private
    module OA = LinearOptic Cl A
    module OB = LinearOptic Cl B
    module OD = LinearOptic Cl D

  ⊚-assoc : ∀ {S} (t : OD.PreOptic B) (q : OB.PreOptic A) (p : OA.PreOptic S) →
            ((t ⊚ q) ⊚ p) OD.∼ (t ⊚ (q ⊚ p))
  ⊚-assoc (OD.optic l″ r″) (OB.optic l′ r′) (OA.optic l r) =
    OD.∼-trans (OD.∼-cong eqL Equiv.refl)
   (OD.∼-trans (OD.∼-slide α⇒ (α⇐ ∘ id ⊗₁ l″ ∘ α⇐ ∘ id ⊗₁ l′ ∘ l)
                              (r ∘ id ⊗₁ (r′ ∘ id ⊗₁ r″ ∘ α⇒) ∘ α⇒))
               (OD.∼-cong Equiv.refl eqR))
    where
      eqL : α⇐ ∘ id ⊗₁ (α⇐ ∘ id ⊗₁ l″ ∘ l′) ∘ l
          ≈ α⇒ ⊗₁ id ∘ α⇐ ∘ id ⊗₁ l″ ∘ α⇐ ∘ id ⊗₁ l′ ∘ l
      eqL = begin
        α⇐ ∘ id ⊗₁ (α⇐ ∘ id ⊗₁ l″ ∘ l′) ∘ l
          ≈⟨ refl⟩∘⟨ (split₃ ⟩∘⟨refl) ⟩
        α⇐ ∘ (id ⊗₁ α⇐ ∘ id ⊗₁ (id ⊗₁ l″) ∘ id ⊗₁ l′) ∘ l
          ≈⟨ refl⟩∘⟨ (assoc ○ (refl⟩∘⟨ assoc)) ⟩
        α⇐ ∘ id ⊗₁ α⇐ ∘ id ⊗₁ (id ⊗₁ l″) ∘ id ⊗₁ l′ ∘ l
          ≈⟨ pullˡ pentagon-solved ⟩
        (α⇒ ⊗₁ id ∘ α⇐ ∘ α⇐) ∘ id ⊗₁ (id ⊗₁ l″) ∘ id ⊗₁ l′ ∘ l
          ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
        α⇒ ⊗₁ id ∘ α⇐ ∘ α⇐ ∘ id ⊗₁ (id ⊗₁ l″) ∘ id ⊗₁ l′ ∘ l
          ≈⟨ refl⟩∘⟨ refl⟩∘⟨ pullˡ (assoc-commute-to ○ ((⊗.identity ⟩⊗⟨refl) ⟩∘⟨refl)) ⟩
        α⇒ ⊗₁ id ∘ α⇐ ∘ (id ⊗₁ l″ ∘ α⇐) ∘ id ⊗₁ l′ ∘ l
          ≈⟨ refl⟩∘⟨ refl⟩∘⟨ assoc ⟩
        α⇒ ⊗₁ id ∘ α⇐ ∘ id ⊗₁ l″ ∘ α⇐ ∘ id ⊗₁ l′ ∘ l ∎

      eqR : (r ∘ id ⊗₁ (r′ ∘ id ⊗₁ r″ ∘ α⇒) ∘ α⇒) ∘ α⇒ ⊗₁ id
          ≈ (r ∘ id ⊗₁ r′ ∘ α⇒) ∘ id ⊗₁ r″ ∘ α⇒
      eqR = begin
        (r ∘ id ⊗₁ (r′ ∘ id ⊗₁ r″ ∘ α⇒) ∘ α⇒) ∘ α⇒ ⊗₁ id
          ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
        r ∘ id ⊗₁ (r′ ∘ id ⊗₁ r″ ∘ α⇒) ∘ α⇒ ∘ α⇒ ⊗₁ id
          ≈⟨ refl⟩∘⟨ (split₃ ⟩∘⟨refl) ⟩
        r ∘ (id ⊗₁ r′ ∘ id ⊗₁ (id ⊗₁ r″) ∘ id ⊗₁ α⇒) ∘ α⇒ ∘ α⇒ ⊗₁ id
          ≈⟨ refl⟩∘⟨ (assoc ○ (refl⟩∘⟨ assoc)) ⟩
        r ∘ id ⊗₁ r′ ∘ id ⊗₁ (id ⊗₁ r″) ∘ id ⊗₁ α⇒ ∘ α⇒ ∘ α⇒ ⊗₁ id
          ≈⟨ refl⟩∘⟨ refl⟩∘⟨ refl⟩∘⟨ pentagon ⟩
        r ∘ id ⊗₁ r′ ∘ id ⊗₁ (id ⊗₁ r″) ∘ α⇒ ∘ α⇒
          ≈⟨ refl⟩∘⟨ refl⟩∘⟨ pullˡ (⟺ assoc-commute-from ○ (refl⟩∘⟨ (⊗.identity ⟩⊗⟨refl))) ⟩
        r ∘ id ⊗₁ r′ ∘ (α⇒ ∘ id ⊗₁ r″) ∘ α⇒
          ≈⟨ refl⟩∘⟨ refl⟩∘⟨ assoc ⟩
        r ∘ id ⊗₁ r′ ∘ α⇒ ∘ id ⊗₁ r″ ∘ α⇒
          ≈⟨ ⟺ (assoc ○ (refl⟩∘⟨ assoc)) ⟩
        (r ∘ id ⊗₁ r′ ∘ α⇒) ∘ id ⊗₁ r″ ∘ α⇒ ∎

------------------------------------------------------------------------
-- The category of linear optics
--
-- Objects are those of C; a morphism S → A is an optic S ⇸ A, up to the
-- coend relation.  (These are the optics of shape (S , S) → (A , A) in
-- Riley's notation.)

Optics : Category o (o ⊔ ℓ) (o ⊔ ℓ ⊔ e)
Optics = record
  { Obj       = Obj
  ; _⇒_       = λ S A → LinearOptic.PreOptic Cl A S
  ; _≈_       = λ {S} {A} → LinearOptic._∼_ Cl A
  ; id        = identity
  ; _∘_       = _⊚_
  ; assoc     = λ {_} {_} {_} {_} {p} {q} {t} → ⊚-assoc t q p
  ; sym-assoc = λ {_} {_} {_} {_} {p} {q} {t} → LinearOptic.∼-sym (⊚-assoc t q p)
  ; identityˡ = λ {_} {_} {p} → ⊚-identityˡ p
  ; identityʳ = λ {_} {_} {q} → ⊚-identityʳ q
  ; identity² = ⊚-identityˡ identity
  ; equiv     = record
    { refl  = LinearOptic.∼-refl Cl _
    ; sym   = LinearOptic.∼-sym
    ; trans = LinearOptic.∼-trans
    }
  ; ∘-resp-≈  = λ {_} {_} {_} {q} {q′} {p} {p′} q∼ p∼ →
      LinearOptic.∼-trans (⊚-respˡ q∼ p) (⊚-respʳ q′ p∼)
  }
