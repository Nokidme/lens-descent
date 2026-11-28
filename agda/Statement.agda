{-# OPTIONS --without-K --safe #-}

-- The statement of the theorem, spelled out with no library shorthand,
-- so that what has been checked can be read off directly.

open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)

module Statement
  {o ℓ e} {C : Category o ℓ e} {M : Monoidal C} (Cl : Closed M)
  (Q : Category.Obj C)
  (pt   : Category._⇒_ C (Monoidal.unit M) Q)
  (copt : Category._⇒_ C Q (Monoidal.unit M))
  (copt∘pt : Category._≈_ C (Category._∘_ C copt pt) (Category.id C))
  where

open import Level using (_⊔_)
open import Data.Product using (Σ; Σ-syntax; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Categories.Adjoint using (Adjoint)
open import Categories.Comonad using (Comonad)
open import Categories.Functor using (Functor)
import Categories.Morphism as Mor
import Categories.Morphism.Idempotent as Idem

open Category C
open Closed Cl
import LinearCostate Cl Q pt copt copt∘pt as Thm

private
  module η = Adjoint.unit (adjoint {Q})
  module ε = Adjoint.counit (adjoint {Q})

-- 1. The comonad is S ↦ [Q , S] ⊗ Q, with counit evaluation.
costate-on-objects : ∀ S → Functor.F₀ (Comonad.F Thm.Costate) S ≡ [ Q , S ]₀ ⊗₀ Q
costate-on-objects S = refl

-- 2. A lawful linear lens is a map σ : S ⇒ [Q , S] ⊗ Q satisfying the
--    two coalgebra laws.
record Lens-unpacked : Set (o ⊔ ℓ ⊔ e) where
  field
    S        : Obj
    σ        : S ⇒ [ Q , S ]₀ ⊗₀ Q
    counit   : ε.η S ∘ σ ≈ id
    coassoc  : ([ id , σ ]₁ ⊗₁ id) ∘ σ ≈ (η.η [ Q , S ]₀ ⊗₁ id) ∘ σ

pack : Lens-unpacked → Thm.LawfulLinearLens
pack l = record { A = S ; coaction = σ ; commute = coassoc ; identity = counit }
  where open Lens-unpacked l

-- 3. The constant-complement lens on K has state K ⊗ Q and structure η ⊗ id.
cc-state : ∀ K → Thm.LawfulLinearLens.A (Functor.F₀ Thm.ConstantComplement K) ≡ K ⊗₀ Q
cc-state K = refl

cc-structure : ∀ K → Thm.LawfulLinearLens.coaction (Functor.F₀ Thm.ConstantComplement K)
                     ≡ η.η K ⊗₁ id
cc-structure K = refl

-- 4. Main theorem, unpacked: if idempotents split in C, every lawful
--    linear lens with view Q has S ≅ K ⊗ Q, by maps that commute with
--    the lens structure.
theorem :
  (∀ {A} (f : A ⇒ A) → f ∘ f ≈ f → Idem.IsSplitIdempotent C f) →
  (l : Lens-unpacked) →
  let open Lens-unpacked l in
  Σ[ K ∈ Obj ] Σ[ φ ∈ (K ⊗₀ Q ⇒ S) ] Σ[ ψ ∈ (S ⇒ K ⊗₀ Q) ]
    ( (ψ ∘ φ ≈ id)
    × (φ ∘ ψ ≈ id)
    × (σ ∘ φ ≈ ([ id , φ ]₁ ⊗₁ id) ∘ (η.η K ⊗₁ id)) )
theorem splits l =
  let X     = pack l
      K     = Thm.complement splits X
      iso   = Data.Product.proj₂ (Thm.lawful⇒constant-complement splits X)
      module iso = Mor._≅_ iso
  in K , Thm.LensHom.arr iso.from , Thm.LensHom.arr iso.to
       , iso.isoˡ , iso.isoʳ , Thm.LensHom.commute iso.from
