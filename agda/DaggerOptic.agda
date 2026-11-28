{-# OPTIONS --without-K --safe #-}

-- Unitarity of lawful observers.
--
-- Setting: a closed monoidal category with a dagger (DaggerMonoidal), a
-- view A.
--
-- The dagger of an optic swaps and daggers its two halves,
--
--     ⟨ l | r ⟩†  =  ⟨ r† | l† ⟩ ,
--
-- and is well defined on the coend.  An optic is self-adjoint if it is
-- its own dagger: its put is the adjoint of its get.
--
-- Theorem (lawful+self-adjoint⇒unitary, unitary⇒lawful,
-- unitary⇒self-adjoint).  Assume idempotents split, projections
-- dagger-split, and A has an isometric point pt (a normalised state).
-- For an optic p : S ⇸ A the following are equivalent:
--
--   (1) p is lawful and self-adjoint;
--   (2) p = ⟨ u | u† ⟩ in the coend for a unitary  u : S ⇒ K ⊗ A.
--
-- So a lawful observer whose put is adjoint to its get reads a tensor
-- factor up to a unitary: a subsystem in the Hilbert-space sense.
-- Lawfulness alone gives an invertible u (OpticComplement); it does not
-- give a unitary one, and self-adjointness is exactly what is missing.
--
-- Proof of (1) ⇒ (2).  Lawfulness gives S ≅ K ⊗ A by some ψ with inverse
-- φ.  Self-adjointness makes ⟨ φ† | ψ† ⟩ a second presentation of the same
-- optic, so by uniqueness of the complement  φ† ∘ φ = m ⊗ id.  The
-- idempotent E on S cutting out the slice K ⊗ pt is then self-adjoint;
-- dagger-split it by an isometry j : K′ ⇒ S.  Comparing K with K′ gives
-- an isomorphism n with n† ∘ n = m, and u = (n ⊗ id) ∘ ψ is an isometry
-- with an inverse, hence unitary.

open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)
import DaggerMonoidal as DM

module DaggerOptic
  {o ℓ e} {C : Category o ℓ e} {M : Monoidal C} (Cl : Closed M)
  (D : DM.DaggerMonoidal M)
  (A : Category.Obj C)
  where

open import Level using (_⊔_)
open import Data.Product using (_,_; proj₁; proj₂)

open Category C
open Closed Cl
open import Categories.Category.Monoidal.Reasoning M
open import Categories.Morphism.Reasoning C
open import MonoidalCoherence M using (id⊗-inverse; ⊗id-inverse)
open DM.Derived M D

import LinearOptic Cl A as Opt
open Opt using (PreOptic; optic; _∼_; ∼-slide; ∼-cong; ∼-sym; ∼-trans;
                Lawful; ConstantComplement)
import OpticComposition Cl as OC
import OpticComplement
import ComplementUnique

private
  ρ⇒ : ∀ {X} → X ⊗₀ unit ⇒ X
  ρ⇒ = unitorʳ.from

  ρ⇐ : ∀ {X} → X ⇒ X ⊗₀ unit
  ρ⇐ = unitorʳ.to

------------------------------------------------------------------------
-- The dagger of an optic

infix 10 _†ᵒ

_†ᵒ : ∀ {S} → PreOptic S → PreOptic S
(optic l r) †ᵒ = optic (r †) (l †)

†ᵒ-resp : ∀ {S} {p q : PreOptic S} → p ∼ q → p †ᵒ ∼ q †ᵒ
†ᵒ-resp (∼-slide f l r) =
  ∼-sym (∼-trans (∼-cong eq₁ Equiv.refl)
        (∼-trans (∼-slide (f †) (r †) (l †))
                 (∼-cong Equiv.refl eq₂)))
  where
    eq₁ : (r ∘ f ⊗₁ id) † ≈ (f †) ⊗₁ id ∘ r †
    eq₁ = †-homomorphism ○ (†-⊗id ⟩∘⟨refl)

    eq₂ : l † ∘ (f †) ⊗₁ id ≈ (f ⊗₁ id ∘ l) †
    eq₂ = ⟺ (†-homomorphism ○ (refl⟩∘⟨ †-⊗id))
†ᵒ-resp (∼-cong l≈ r≈)    = ∼-cong (†-resp-≈ r≈) (†-resp-≈ l≈)
†ᵒ-resp (∼-sym e)         = ∼-sym (†ᵒ-resp e)
†ᵒ-resp (∼-trans e e′)    = ∼-trans (†ᵒ-resp e) (†ᵒ-resp e′)

-- put is adjoint to get
SelfAdjoint : ∀ {S} → PreOptic S → Set (o ⊔ ℓ ⊔ e)
SelfAdjoint p = p †ᵒ ∼ p

------------------------------------------------------------------------
-- Unitary constant complement

record UnitaryComplement {S : Obj} (p : PreOptic S) : Set (o ⊔ ℓ ⊔ e) where
  field
    complement : Obj
    u          : S ⇒ complement ⊗₀ A
    u†u        : u † ∘ u ≈ id
    uu†        : u ∘ u † ≈ id
    represents : p ∼ optic u (u †)

module _ {S : Obj} {p : PreOptic S} (uc : UnitaryComplement p) where
  open UnitaryComplement uc

  unitary⇒cc : ConstantComplement p
  unitary⇒cc = record
    { complement = complement
    ; l          = u
    ; r          = u †
    ; r∘l        = u†u
    ; l∘r        = uu†
    ; represents = represents
    }

  unitary⇒lawful : Lawful p
  unitary⇒lawful = Opt.constant-complement⇒lawful unitary⇒cc

  unitary⇒self-adjoint : SelfAdjoint p
  unitary⇒self-adjoint =
    ∼-trans (†ᵒ-resp represents)
   (∼-trans (∼-cong (†-involutive u) Equiv.refl)
            (∼-sym represents))

-- a unitary S ≅ A is an optic with trivial unitary complement
unitary-optic : ∀ {S} (w : S ⇒ A) → w † ∘ w ≈ id → w ∘ w † ≈ id →
                UnitaryComplement (optic (unitorˡ.to ∘ w) (w † ∘ unitorˡ.from))
unitary-optic w w†w ww† = record
  { complement = unit
  ; u          = unitorˡ.to ∘ w
  ; u†u        = (u†≈ ⟩∘⟨refl) ○ cancelInner unitorˡ.isoʳ ○ w†w
  ; uu†        = (refl⟩∘⟨ u†≈) ○ cancelInner ww† ○ unitorˡ.isoˡ
  ; represents = ∼-cong Equiv.refl (⟺ u†≈)
  }
  where
    u†≈ : (unitorˡ.to ∘ w) † ≈ w † ∘ unitorˡ.from
    u†≈ = †-homomorphism ○ (refl⟩∘⟨ λ⇐-†)

------------------------------------------------------------------------
-- Lawful and self-adjoint implies unitary

module Pointed (pt : unit ⇒ A) (pt-isometry : pt † ∘ pt ≈ id) where
  private
    module Thm1 = OpticComplement Cl A pt (pt †) pt-isometry
    module Uniq = ComplementUnique Cl A pt (pt †) pt-isometry

  module _ (splits : OC.SplitIdempotents) (†-splits : ProjectionsSplit)
           {S : Obj} (p : PreOptic S) (law : Lawful p) (sa : SelfAdjoint p)
           where
    private
      cc = Thm1.lawful⇒constant-complement splits p law

      open ConstantComplement cc
        renaming ( complement to K ; l to ψ ; r to φ
                 ; r∘l to φψ ; l∘r to ψφ ; represents to rep )

      -- the dagger presentation presents the same optic
      e₁ : optic ψ φ ∼ optic (φ †) (ψ †)
      e₁ = ∼-trans (∼-sym rep) (∼-trans (∼-sym sa) (†ᵒ-resp rep))

      φ†ψ† : φ † ∘ ψ † ≈ id
      φ†ψ† = ⟺ †-homomorphism ○ †-resp-≈ ψφ ○ †-identity

      ψ†φ† : ψ † ∘ φ † ≈ id
      ψ†φ† = ⟺ †-homomorphism ○ †-resp-≈ φψ ○ †-identity

      uniq = Uniq.complement-unique ψφ φ†ψ† e₁

      m : K ⇒ K
      m = proj₁ uniq

      m-eq : m ⊗₁ id ≈ φ † ∘ φ
      m-eq = proj₂ uniq

      φ†≈ : φ † ≈ m ⊗₁ id ∘ ψ
      φ†≈ = begin
        φ †              ≈⟨ introʳ φψ ⟩
        φ † ∘ φ ∘ ψ      ≈⟨ pullˡ (⟺ m-eq) ⟩
        m ⊗₁ id ∘ ψ      ∎

      m-sa : (m ⊗₁ id) † ≈ m ⊗₁ id
      m-sa = †-resp-≈ m-eq ○ †-homomorphism ○ (refl⟩∘⟨ †-involutive φ) ○ ⟺ m-eq

      φ≈ : φ ≈ ψ † ∘ m ⊗₁ id
      φ≈ = begin
        φ                     ≈⟨ ⟺ (†-involutive φ) ⟩
        (φ †) †               ≈⟨ †-resp-≈ φ†≈ ⟩
        (m ⊗₁ id ∘ ψ) †       ≈⟨ †-homomorphism ⟩
        ψ † ∘ (m ⊗₁ id) †     ≈⟨ refl⟩∘⟨ m-sa ⟩
        ψ † ∘ m ⊗₁ id         ∎

      -- the slice K ⊗ pt of S
      i₀ : K ⇒ S
      i₀ = φ ∘ id ⊗₁ pt ∘ ρ⇐

      q₀ : S ⇒ K
      q₀ = ρ⇒ ∘ id ⊗₁ (pt †) ∘ ψ

      q₀i₀ : q₀ ∘ i₀ ≈ id
      q₀i₀ = begin
        (ρ⇒ ∘ id ⊗₁ (pt †) ∘ ψ) ∘ φ ∘ id ⊗₁ pt ∘ ρ⇐   ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
        ρ⇒ ∘ id ⊗₁ (pt †) ∘ ψ ∘ φ ∘ id ⊗₁ pt ∘ ρ⇐     ≈⟨ refl⟩∘⟨ refl⟩∘⟨ cancelˡ ψφ ⟩
        ρ⇒ ∘ id ⊗₁ (pt †) ∘ id ⊗₁ pt ∘ ρ⇐             ≈⟨ refl⟩∘⟨ cancelˡ (id⊗-inverse pt-isometry) ⟩
        ρ⇒ ∘ ρ⇐                                       ≈⟨ unitorʳ.isoʳ ⟩
        id                                            ∎

      P : K ⊗₀ A ⇒ K ⊗₀ A
      P = id ⊗₁ (pt ∘ pt †)

      E : S ⇒ S
      E = i₀ ∘ q₀

      E≈ : E ≈ φ ∘ P ∘ ψ
      E≈ = begin
        (φ ∘ id ⊗₁ pt ∘ ρ⇐) ∘ ρ⇒ ∘ id ⊗₁ (pt †) ∘ ψ   ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
        φ ∘ id ⊗₁ pt ∘ ρ⇐ ∘ ρ⇒ ∘ id ⊗₁ (pt †) ∘ ψ     ≈⟨ refl⟩∘⟨ refl⟩∘⟨ cancelˡ unitorʳ.isoˡ ⟩
        φ ∘ id ⊗₁ pt ∘ id ⊗₁ (pt †) ∘ ψ               ≈⟨ refl⟩∘⟨ pullˡ (⟺ split₂ˡ) ⟩
        φ ∘ P ∘ ψ                                     ∎

      E-idem : E ∘ E ≈ E
      E-idem = cancelInner q₀i₀

      i₀† : i₀ † ≈ ρ⇒ ∘ id ⊗₁ (pt †) ∘ φ †
      i₀† = †-∘₃ ○ (ρ⇐-† ⟩∘⟨ (†-id⊗ ⟩∘⟨refl))

      q₀† : q₀ † ≈ ψ † ∘ id ⊗₁ pt ∘ ρ⇐
      q₀† = †-∘₃ ○ (refl⟩∘⟨ ((†-id⊗ ○ (refl⟩⊗⟨ †-involutive pt)) ⟩∘⟨ ρ-unitary))

      swap : ∀ {x : A ⇒ A} → id ⊗₁ x ∘ m ⊗₁ id ≈ m ⊗₁ id ∘ id ⊗₁ x
      swap = ⟺ serialize₂₁ ○ serialize₁₂

      -- the slice is cut out by a projection
      E-sa : E † ≈ E
      E-sa = begin
        (i₀ ∘ q₀) †                                       ≈⟨ †-homomorphism ⟩
        q₀ † ∘ i₀ †                                       ≈⟨ q₀† ⟩∘⟨ i₀† ⟩
        (ψ † ∘ id ⊗₁ pt ∘ ρ⇐) ∘ ρ⇒ ∘ id ⊗₁ (pt †) ∘ φ †   ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
        ψ † ∘ id ⊗₁ pt ∘ ρ⇐ ∘ ρ⇒ ∘ id ⊗₁ (pt †) ∘ φ †     ≈⟨ refl⟩∘⟨ refl⟩∘⟨ cancelˡ unitorʳ.isoˡ ⟩
        ψ † ∘ id ⊗₁ pt ∘ id ⊗₁ (pt †) ∘ φ †               ≈⟨ refl⟩∘⟨ pullˡ (⟺ split₂ˡ) ⟩
        ψ † ∘ P ∘ φ †                                     ≈⟨ refl⟩∘⟨ refl⟩∘⟨ φ†≈ ⟩
        ψ † ∘ P ∘ m ⊗₁ id ∘ ψ                             ≈⟨ refl⟩∘⟨ pullˡ swap ⟩
        ψ † ∘ (m ⊗₁ id ∘ P) ∘ ψ                           ≈⟨ refl⟩∘⟨ assoc ⟩
        ψ † ∘ m ⊗₁ id ∘ P ∘ ψ                             ≈⟨ pullˡ (⟺ φ≈) ⟩
        φ ∘ P ∘ ψ                                         ≈⟨ ⟺ E≈ ⟩
        E                                                 ∎

      module sp = DaggerSplitting (†-splits E E-idem E-sa)

      K′ : Obj
      K′ = sp.obj

      j : K′ ⇒ S
      j = sp.incl

      -- comparing the two complements
      n : K ⇒ K′
      n = j † ∘ i₀

      n⁻ : K′ ⇒ K
      n⁻ = q₀ ∘ j

      n⁻n : n⁻ ∘ n ≈ id
      n⁻n = begin
        (q₀ ∘ j) ∘ j † ∘ i₀       ≈⟨ assoc ○ (refl⟩∘⟨ pullˡ sp.splits) ⟩
        q₀ ∘ (i₀ ∘ q₀) ∘ i₀       ≈⟨ refl⟩∘⟨ cancelʳ q₀i₀ ⟩
        q₀ ∘ i₀                   ≈⟨ q₀i₀ ⟩
        id                        ∎

      nn⁻ : n ∘ n⁻ ≈ id
      nn⁻ = begin
        (j † ∘ i₀) ∘ q₀ ∘ j       ≈⟨ assoc ○ (refl⟩∘⟨ sym-assoc) ⟩
        j † ∘ (i₀ ∘ q₀) ∘ j       ≈⟨ refl⟩∘⟨ (⟺ sp.splits ⟩∘⟨refl) ⟩
        j † ∘ (j ∘ j †) ∘ j       ≈⟨ refl⟩∘⟨ cancelʳ sp.isometry ⟩
        j † ∘ j                   ≈⟨ sp.isometry ⟩
        id                        ∎

      n† : n † ≈ i₀ † ∘ j
      n† = †-homomorphism ○ (refl⟩∘⟨ †-involutive j)

      i₀†i₀ : i₀ † ∘ i₀ ≈ m
      i₀†i₀ = begin
        i₀ † ∘ i₀
          ≈⟨ i₀† ⟩∘⟨refl ⟩
        (ρ⇒ ∘ id ⊗₁ (pt †) ∘ φ †) ∘ φ ∘ id ⊗₁ pt ∘ ρ⇐
          ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
        ρ⇒ ∘ id ⊗₁ (pt †) ∘ φ † ∘ φ ∘ id ⊗₁ pt ∘ ρ⇐
          ≈⟨ refl⟩∘⟨ refl⟩∘⟨ pullˡ (⟺ m-eq) ⟩
        ρ⇒ ∘ id ⊗₁ (pt †) ∘ m ⊗₁ id ∘ id ⊗₁ pt ∘ ρ⇐
          ≈⟨ refl⟩∘⟨ refl⟩∘⟨ pullˡ (⟺ serialize₁₂) ⟩
        ρ⇒ ∘ id ⊗₁ (pt †) ∘ m ⊗₁ pt ∘ ρ⇐
          ≈⟨ refl⟩∘⟨ pullˡ (⟺ ⊗-distrib-over-∘ ○ (identityˡ ⟩⊗⟨ pt-isometry)) ⟩
        ρ⇒ ∘ m ⊗₁ id ∘ ρ⇐
          ≈⟨ pullˡ unitorʳ-commute-from ⟩
        (m ∘ ρ⇒) ∘ ρ⇐
          ≈⟨ cancelʳ unitorʳ.isoʳ ⟩
        m ∎

      n†n : n † ∘ n ≈ m
      n†n = begin
        n † ∘ j † ∘ i₀            ≈⟨ n† ⟩∘⟨refl ⟩
        (i₀ † ∘ j) ∘ j † ∘ i₀     ≈⟨ assoc ○ (refl⟩∘⟨ pullˡ sp.splits) ⟩
        i₀ † ∘ (i₀ ∘ q₀) ∘ i₀     ≈⟨ refl⟩∘⟨ cancelʳ q₀i₀ ⟩
        i₀ † ∘ i₀                 ≈⟨ i₀†i₀ ⟩
        m                         ∎

      -- the unitary
      u : S ⇒ K′ ⊗₀ A
      u = n ⊗₁ id ∘ ψ

      v : K′ ⊗₀ A ⇒ S
      v = φ ∘ n⁻ ⊗₁ id

      vu : v ∘ u ≈ id
      vu = cancelInner (⊗id-inverse n⁻n) ○ φψ

      uv : u ∘ v ≈ id
      uv = cancelInner ψφ ○ ⊗id-inverse nn⁻

      u†u : u † ∘ u ≈ id
      u†u = begin
        (n ⊗₁ id ∘ ψ) † ∘ n ⊗₁ id ∘ ψ         ≈⟨ (†-homomorphism ○ (refl⟩∘⟨ †-⊗id)) ⟩∘⟨refl ⟩
        (ψ † ∘ (n †) ⊗₁ id) ∘ n ⊗₁ id ∘ ψ     ≈⟨ assoc ○ (refl⟩∘⟨ pullˡ (⟺ split₁ˡ ○ (n†n ⟩⊗⟨refl))) ⟩
        ψ † ∘ m ⊗₁ id ∘ ψ                     ≈⟨ refl⟩∘⟨ ⟺ φ†≈ ⟩
        ψ † ∘ φ †                             ≈⟨ ψ†φ† ⟩
        id                                    ∎

      u†≈v : u † ≈ v
      u†≈v = isometric-iso⇒unitary u†u uv

    lawful+self-adjoint⇒unitary : UnitaryComplement p
    lawful+self-adjoint⇒unitary = record
      { complement = K′
      ; u          = u
      ; u†u        = u†u
      ; uu†        = (refl⟩∘⟨ u†≈v) ○ uv
      ; represents =
          ∼-trans rep
         (∼-trans (∼-sym (OC.same-optic n ψφ vu Equiv.refl))
                  (∼-cong Equiv.refl (⟺ u†≈v)))
      }
