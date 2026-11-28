{-# OPTIONS --without-K --safe #-}

-- Lawful linear lenses are constant-complement.
--
-- Setting: a closed monoidal category (C, ⊗, unit, [-,-]).  No symmetry,
-- no diagonals, no projections: nothing cartesian is assumed.
--
-- Fix a "view" object Q.  The adjunction (- ⊗ Q) ⊣ [Q , -] induces the
-- costate comonad
--
--     S ↦ [Q , S] ⊗ Q
--
-- on C.  A coalgebra  σ : S ⇒ [Q , S] ⊗ Q  is a linear lens with view Q
-- (in the closed form: one map carrying both the view and the update)
-- that satisfies the counit and coassociativity laws.  Classically, in a
-- cartesian closed category, these coalgebras are exactly the lawful
-- (very well-behaved) lenses.
--
-- Theorem.  Suppose the monoidal unit is a retract of Q
-- (pt : unit ⇒ Q, copt : Q ⇒ unit, copt ∘ pt ≈ id).  Then
--
--   * K ↦ (K ⊗ Q , η ⊗ id) is a full and faithful functor from C into
--     costate coalgebras;
--   * if idempotents split in C, it is essentially surjective: every
--     lawful linear lens S with view Q is isomorphic, as a coalgebra,
--     to K ⊗ Q for a complement K.
--
-- In finite-dimensional vector spaces this says: a lawful linear lens on
-- S with view Q ≠ 0 is a tensor factorization S ≅ K ⊗ Q.

open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)

module LinearCostate
  {o ℓ e} {C : Category o ℓ e} {M : Monoidal C} (Cl : Closed M)
  (Q : Category.Obj C)
  (pt   : Category._⇒_ C (Monoidal.unit M) Q)
  (copt : Category._⇒_ C Q (Monoidal.unit M))
  (copt∘pt : Category._≈_ C (Category._∘_ C copt pt) (Category.id C))
  where

open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Categories.Adjoint using (Adjoint)
open import Categories.Functor using (Functor; _∘F_) renaming (id to idF)
open import Categories.NaturalTransformation using (NaturalTransformation; ntHelper)
import Categories.Morphism as Mor
import Categories.Morphism.Idempotent as Idem

open Category C
open Closed Cl
open import Categories.Category.Monoidal.Reasoning M
open import Categories.Morphism.Reasoning C

private
  L : Functor C C
  L = -⊗ Q

  R : Functor C C
  R = [ Q ,-]

  module L = Functor L
  module R = Functor R
  module A = Adjoint (adjoint {Q})

------------------------------------------------------------------------
-- The retraction of the unit  K ⇒ [Q , K ⊗ Q]

private
  -- interchange for maps acting on different tensor factors
  swap : ∀ {X X′ Y Y′} {a : Y ⇒ Y′} {b : X ⇒ X′} →
         id ⊗₁ a ∘ b ⊗₁ id ≈ b ⊗₁ id ∘ id ⊗₁ a
  swap = ⟺ serialize₂₁ ○ serialize₁₂

  -- X ⇒ X ⊗ Q, using the point of Q
  inj : ∀ X → X ⇒ X ⊗₀ Q
  inj X = id ⊗₁ pt ∘ unitorʳ.to

  -- K ⊗ Q ⇒ K, using the copoint of Q
  prj : ∀ K → K ⊗₀ Q ⇒ K
  prj K = unitorʳ.from ∘ id ⊗₁ copt

  inj-natural : ∀ {X Y} (g : X ⇒ Y) → inj Y ∘ g ≈ g ⊗₁ id ∘ inj X
  inj-natural g = begin
    (id ⊗₁ pt ∘ unitorʳ.to) ∘ g       ≈⟨ pullʳ unitorʳ-commute-to ⟩
    id ⊗₁ pt ∘ g ⊗₁ id ∘ unitorʳ.to   ≈⟨ pullˡ swap ⟩
    (g ⊗₁ id ∘ id ⊗₁ pt) ∘ unitorʳ.to ≈⟨ assoc ⟩
    g ⊗₁ id ∘ id ⊗₁ pt ∘ unitorʳ.to   ∎

  prj-natural : ∀ {K K′} (f : K ⇒ K′) → prj K′ ∘ f ⊗₁ id ≈ f ∘ prj K
  prj-natural f = begin
    (unitorʳ.from ∘ id ⊗₁ copt) ∘ f ⊗₁ id   ≈⟨ pullʳ swap ⟩
    unitorʳ.from ∘ f ⊗₁ id ∘ id ⊗₁ copt     ≈⟨ pullˡ unitorʳ-commute-from ⟩
    (f ∘ unitorʳ.from) ∘ id ⊗₁ copt         ≈⟨ assoc ⟩
    f ∘ unitorʳ.from ∘ id ⊗₁ copt           ∎

  prj∘inj : ∀ K → prj K ∘ inj K ≈ id
  prj∘inj K = begin
    (unitorʳ.from ∘ id ⊗₁ copt) ∘ id ⊗₁ pt ∘ unitorʳ.to
      ≈⟨ center (⟺ ⊗-distrib-over-∘ ○ (identity² ⟩⊗⟨ copt∘pt) ○ ⊗.identity) ⟩
    unitorʳ.from ∘ id ∘ unitorʳ.to
      ≈⟨ refl⟩∘⟨ identityˡ ⟩
    unitorʳ.from ∘ unitorʳ.to
      ≈⟨ unitorʳ.isoʳ ⟩
    id ∎

  -- evaluation at K ⊗ Q
  ev : ∀ K → R.F₀ (L.F₀ K) ⊗₀ Q ⇒ K ⊗₀ Q
  ev K = A.counit.η (K ⊗₀ Q)

  -- "evaluate at the point, then discard the view along the copoint"
  r : ∀ K → R.F₀ (L.F₀ K) ⇒ K
  r K = prj K ∘ ev K ∘ inj (R.F₀ (L.F₀ K))

  r-natural : ∀ {K K′} (f : K ⇒ K′) → r K′ ∘ R.F₁ (L.F₁ f) ≈ f ∘ r K
  r-natural {K} {K′} f = begin
    (prj K′ ∘ ev K′ ∘ inj _) ∘ R.F₁ (L.F₁ f)      ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
    prj K′ ∘ ev K′ ∘ inj _ ∘ R.F₁ (L.F₁ f)        ≈⟨ refl⟩∘⟨ refl⟩∘⟨ inj-natural (R.F₁ (L.F₁ f)) ⟩
    prj K′ ∘ ev K′ ∘ R.F₁ (L.F₁ f) ⊗₁ id ∘ inj _  ≈⟨ refl⟩∘⟨ pullˡ (A.counit.commute (L.F₁ f)) ⟩
    prj K′ ∘ (f ⊗₁ id ∘ ev K) ∘ inj _             ≈⟨ refl⟩∘⟨ assoc ⟩
    prj K′ ∘ f ⊗₁ id ∘ ev K ∘ inj _               ≈⟨ pullˡ (prj-natural f) ⟩
    (f ∘ prj K) ∘ ev K ∘ inj _                    ≈⟨ assoc ⟩
    f ∘ prj K ∘ ev K ∘ inj _                      ∎

  r-retraction : ∀ K → r K ∘ A.unit.η K ≈ id
  r-retraction K = begin
    (prj K ∘ ev K ∘ inj _) ∘ A.unit.η K           ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
    prj K ∘ ev K ∘ inj _ ∘ A.unit.η K             ≈⟨ refl⟩∘⟨ refl⟩∘⟨ inj-natural (A.unit.η K) ⟩
    prj K ∘ ev K ∘ A.unit.η K ⊗₁ id ∘ inj K       ≈⟨ refl⟩∘⟨ cancelˡ A.zig ⟩
    prj K ∘ inj K                                 ≈⟨ prj∘inj K ⟩
    id                                            ∎

  ρ : NaturalTransformation (R ∘F L) idF
  ρ = ntHelper record
    { η       = r
    ; commute = r-natural
    }

------------------------------------------------------------------------
-- The theorem: instantiate the split-unit descent lemma

open import SplitUnitComonadicity (adjoint {Q}) ρ (λ {K} → r-retraction K) public
  renaming ( G                   to Costate
           ; Comodule            to LawfulLinearLens
           ; Comodule⇒           to LensHom
           ; CoEilenbergMoore    to LawfulLinearLenses
           ; Comparison          to ConstantComplement
           ; Comparison-faithful to ConstantComplement-faithful
           ; Comparison-full     to ConstantComplement-full
           ; Comparison-esssurj  to ConstantComplement-esssurj
           )

open import Categories.Functor.Properties using (EssentiallySurjective)

-- Every lawful linear lens is a constant-complement lens, when C is
-- idempotent complete.
lawful⇒constant-complement : IdempotentsSplit → EssentiallySurjective ConstantComplement
lawful⇒constant-complement splits =
  ConstantComplement-esssurj (IdempotentsSplit⇒Descent splits)

-- Unpacked: the state object itself factors as  K ⊗ Q.
module _ (splits : IdempotentsSplit) (X : LawfulLinearLens) where
  private
    module X = LawfulLinearLens X
    fact = lawful⇒constant-complement splits X

  complement : Obj
  complement = proj₁ fact

  factorization : Mor._≅_ C (complement ⊗₀ Q) X.A
  factorization = record
    { from = LensHom.arr (Mor._≅_.from (proj₂ fact))
    ; to   = LensHom.arr (Mor._≅_.to (proj₂ fact))
    ; iso  = record
        { isoˡ = Mor._≅_.isoˡ (proj₂ fact)
        ; isoʳ = Mor._≅_.isoʳ (proj₂ fact)
        }
    }
