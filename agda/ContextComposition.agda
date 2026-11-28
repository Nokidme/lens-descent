{-# OPTIONS --without-K --safe #-}

-- Composition of lenses is composition of context extensions.
--
-- Setting: a closed monoidal category B with coproducts indexed by the
-- sets of some universe level.  For a set W (a classical context) put
--
--     F W = ∐_W unit          (the view object of W; p_! p^* unit)
--
-- This file shows:
--
--   * Fubini: ∐_{W × V} H ≅ ∐_W ∐_V H.  This is functoriality of the left
--     push-forward, (p_W)_! ∘ π_! ≅ (p_{W × V})_!.  (In this model the
--     Beck–Chevalley isomorphism for the product square holds on the nose:
--     π_! π_V^* G and p_W^* (p_V)_! G are the same family.)
--   * the view of a product context is the tensor of the views,
--         F (W × V) ≅ F W ⊗ F V ,      F ⊤ ≅ unit ,
--     by Fubini and the projection formula, and the isomorphism is the
--     canonical one: on the summand (w , v) it is ι w ⊗ ι v (view-product-ι);
--   * so forgetting part of a context is a lawful optic
--         extension W V : F (W × V) ⇸ F V      with complement F W ;
--   * composing a constant-complement optic S ⇸ F (W × V), complement K,
--     with the extension gives a constant-complement optic S ⇸ F V with
--     complement K ⊗ F W (push-cc), which with a symmetry is the total
--     type ∐_W K of the constant family: the push-forward of the complement
--     along the projection of contexts;
--   * extending by W and then by W′ has complement F W ⊗ F W′ ≅ F (W × W′);
--   * the associativity hexagon for view-product (hexagon), and with it
--     functoriality: the extension by W × W′, transported along the
--     reassociation of the context, is the same optic as the extension by
--     W followed by the extension by W′ (extension-compose).
--
-- So on product contexts the assignment  W ↦ (F (W × V) ⇸ F V)  takes
-- products of contexts to composites of lenses, and F is strong monoidal
-- with respect to products as far as the unit and associativity
-- comparisons go.
--
-- Not shown here: F on arbitrary maps of contexts and its naturality; the
-- unit hexagons; extensions that are not products (dependent contexts).

open import Level
open import Categories.Category.Core using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Category.Monoidal.Closed using (Closed)
import Categories.Object.Product.Indexed as IP

module ContextComposition
  {o ℓ e i} {B : Category o ℓ e} {M : Monoidal B} (Cl : Closed M)
  (coprod : ∀ (W : Set i) (H : W → Category.Obj B) →
            IP.IndexedProductOf (Category.op B) H)
  where

open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Categories.Category.Monoidal.Symmetric M using (Symmetric)
import Categories.Morphism as Mor

open Category B
open Closed Cl
open import Categories.Category.Monoidal.Reasoning M
open import Categories.Morphism.Reasoning B

open import MonoidalCoherence M using (coherence₁; unit-split)

import Projection
import LinearOptic
import OpticComposition Cl as OC

private
  module MB = Mor B
  module P (W : Set i) = Projection Cl W (coprod W)

------------------------------------------------------------------------
-- Views

F : Set i → Obj
F W = P.Q W

------------------------------------------------------------------------
-- Fubini

module _ {W V : Set i} (H : W × V → Obj) where
  private
    row : W → V → Obj
    row w v = H (w , v)

    inner : W → Obj
    inner w = P.∐ V (row w)

  fubini-from : P.∐ (W × V) H ⇒ P.∐ W inner
  fubini-from = P.copair (W × V) H
    (λ x → P.ι W inner (proj₁ x) ∘ P.ι V (row (proj₁ x)) (proj₂ x))

  fubini-to : P.∐ W inner ⇒ P.∐ (W × V) H
  fubini-to = P.copair W inner
    (λ w → P.copair V (row w) (λ v → P.ι (W × V) H (w , v)))

  private
    to∘from : fubini-to ∘ fubini-from ≈ id
    to∘from = P.jointly-epic (W × V) H _ _ (λ x → begin
      (fubini-to ∘ fubini-from) ∘ P.ι (W × V) H x
        ≈⟨ pullʳ (P.copair-ι (W × V) H _ x) ⟩
      fubini-to ∘ P.ι W inner (proj₁ x) ∘ P.ι V (row (proj₁ x)) (proj₂ x)
        ≈⟨ pullˡ (P.copair-ι W inner _ (proj₁ x)) ⟩
      P.copair V (row (proj₁ x)) (λ v → P.ι (W × V) H (proj₁ x , v)) ∘ P.ι V (row (proj₁ x)) (proj₂ x)
        ≈⟨ P.copair-ι V (row (proj₁ x)) _ (proj₂ x) ⟩
      P.ι (W × V) H x
        ≈˘⟨ identityˡ ⟩
      id ∘ P.ι (W × V) H x ∎)

    from∘to : fubini-from ∘ fubini-to ≈ id
    from∘to = P.jointly-epic W inner _ _ (λ w →
      P.jointly-epic V (row w) _ _ (λ v → begin
        ((fubini-from ∘ fubini-to) ∘ P.ι W inner w) ∘ P.ι V (row w) v
          ≈⟨ pullʳ (P.copair-ι W inner _ w) ⟩∘⟨refl ⟩
        (fubini-from ∘ P.copair V (row w) (λ v′ → P.ι (W × V) H (w , v′))) ∘ P.ι V (row w) v
          ≈⟨ pullʳ (P.copair-ι V (row w) _ v) ⟩
        fubini-from ∘ P.ι (W × V) H (w , v)
          ≈⟨ P.copair-ι (W × V) H _ (w , v) ⟩
        P.ι W inner w ∘ P.ι V (row w) v
          ≈˘⟨ identityˡ ⟩∘⟨refl ⟩
        (id ∘ P.ι W inner w) ∘ P.ι V (row w) v ∎))

  fubini : P.∐ (W × V) H MB.≅ P.∐ W inner
  fubini = record
    { from = fubini-from
    ; to   = fubini-to
    ; iso  = record { isoˡ = to∘from ; isoʳ = from∘to }
    }

------------------------------------------------------------------------
-- The view of a product context

view-product : ∀ (W V : Set i) → F (W × V) MB.≅ F W ⊗₀ F V
view-product W V =
  MB.≅.trans (fubini {W} {V} (λ _ → unit)) (P.projection W (F V))

-- the isomorphism is the canonical one
view-product-ι : ∀ (W V : Set i) (w : W) (v : V) →
  MB._≅_.from (view-product W V) ∘ P.ι (W × V) (λ _ → unit) (w , v)
    ≈ P.ι W (λ _ → unit) w ⊗₁ P.ι V (λ _ → unit) v ∘ unitorˡ.to
view-product-ι W V w v = begin
  (P.to-tensor W (F V) ∘ fubini-from (λ _ → unit)) ∘ P.ι (W × V) (λ _ → unit) (w , v)
    ≈⟨ pullʳ (P.copair-ι (W × V) (λ _ → unit) _ (w , v)) ⟩
  P.to-tensor W (F V) ∘ P.ι W (λ _ → F V) w ∘ P.ι V (λ _ → unit) v
    ≈⟨ pullˡ (P.copair-ι W (λ _ → F V) _ w) ⟩
  (P.ι W (λ _ → unit) w ⊗₁ id ∘ unitorˡ.to) ∘ P.ι V (λ _ → unit) v
    ≈⟨ pullʳ unitorˡ-commute-to ⟩
  P.ι W (λ _ → unit) w ⊗₁ id ∘ id ⊗₁ P.ι V (λ _ → unit) v ∘ unitorˡ.to
    ≈⟨ pullˡ (⟺ serialize₁₂) ⟩
  P.ι W (λ _ → unit) w ⊗₁ P.ι V (λ _ → unit) v ∘ unitorˡ.to ∎

-- the view of the one-point context is the unit
view-unit : F ⊤ MB.≅ unit
view-unit = record
  { from = P.copair ⊤ (λ _ → unit) (λ _ → id)
  ; to   = P.ι ⊤ (λ _ → unit) tt
  ; iso  = record
    { isoˡ = P.jointly-epic ⊤ (λ _ → unit) _ _ (λ x → begin
        (P.ι ⊤ (λ _ → unit) tt ∘ P.copair ⊤ (λ _ → unit) (λ _ → id)) ∘ P.ι ⊤ (λ _ → unit) x
          ≈⟨ cancelʳ (P.copair-ι ⊤ (λ _ → unit) _ x) ⟩
        P.ι ⊤ (λ _ → unit) x
          ≈˘⟨ identityˡ ⟩
        id ∘ P.ι ⊤ (λ _ → unit) x ∎)
    ; isoʳ = P.copair-ι ⊤ (λ _ → unit) _ tt
    }
  }

------------------------------------------------------------------------
-- Forgetting part of a context is a lawful optic

module _ (W V : Set i) where
  private
    module OV = LinearOptic Cl (F V)
    module κ = MB._≅_ (view-product W V)

  extension : OV.PreOptic (F (W × V))
  extension = OV.optic κ.from κ.to

  extension-cc : OV.ConstantComplement extension
  extension-cc = record
    { complement = F W
    ; l          = κ.from
    ; r          = κ.to
    ; r∘l        = κ.isoˡ
    ; l∘r        = κ.isoʳ
    ; represents = OV.∼-refl
    }

  extension-lawful : OV.Lawful extension
  extension-lawful = OV.constant-complement⇒lawful extension-cc

------------------------------------------------------------------------
-- Lens composition with an extension is push-forward of the complement

module _ (W V : Set i) {S : Obj} where
  private
    module OV  = LinearOptic Cl (F V)
    module OWV = LinearOptic Cl (F (W × V))

  push : OWV.PreOptic S → OV.PreOptic S
  push p = extension W V OC.⊚ p

  push-resp : ∀ {p p′ : OWV.PreOptic S} → p OWV.∼ p′ → push p OV.∼ push p′
  push-resp = OC.⊚-respʳ (extension W V)

  push-cc : ∀ {p : OWV.PreOptic S} →
            OWV.ConstantComplement p → OV.ConstantComplement (push p)
  push-cc cc = OC.compose-cc cc (extension-cc W V)

  -- the complement of the composite is  K ⊗ F W ...
  push-complement : ∀ {p : OWV.PreOptic S} (cc : OWV.ConstantComplement p) →
    OV.ConstantComplement.complement (push-cc cc)
      ≡ OWV.ConstantComplement.complement cc ⊗₀ F W
  push-complement cc = refl

  -- ... which, with a symmetry, is the total type of the constant family
  -- on K over W: the push-forward of K along the projection W × V → V
  push-complement≅total : Symmetric →
    ∀ {p : OWV.PreOptic S} (cc : OWV.ConstantComplement p) →
    OV.ConstantComplement.complement (push-cc cc)
      MB.≅ P.∐ W (λ _ → OWV.ConstantComplement.complement cc)
  push-complement≅total Sym cc =
    MB.≅.sym (P.total≅lens-state W Sym (OWV.ConstantComplement.complement cc))

  -- lawful version, for inhabited contexts in an idempotent-complete B
  module _ (w₀ : W) (v₀ : V) (splits : OC.SplitIdempotents) where

    push-lawful : ∀ (p : OWV.PreOptic S) → OWV.Lawful p → OV.Lawful (push p)
    push-lawful p law =
      OC.compose-lawful
        (P.ι (W × V) (λ _ → unit) (w₀ , v₀))
        (P.copair (W × V) (λ _ → unit) (λ _ → id))
        (P.copair-ι (W × V) (λ _ → unit) _ (w₀ , v₀))
        (P.ι V (λ _ → unit) v₀)
        (P.copair V (λ _ → unit) (λ _ → id))
        (P.copair-ι V (λ _ → unit) _ v₀)
        splits p (extension W V) law (extension-lawful W V)

------------------------------------------------------------------------
-- Two extensions in a row

module _ (W W′ V : Set i) where
  private
    module OV = LinearOptic Cl (F V)

  two-step : OV.PreOptic (F (W × (W′ × V)))
  two-step = extension W′ V OC.⊚ extension W (W′ × V)

  two-step-cc : OV.ConstantComplement two-step
  two-step-cc = OC.compose-cc (extension-cc W (W′ × V)) (extension-cc W′ V)

  two-step-complement :
    OV.ConstantComplement.complement two-step-cc ≡ F W ⊗₀ F W′
  two-step-complement = refl

  -- the same complement as the extension by the product context
  complements-agree :
    OV.ConstantComplement.complement two-step-cc
      MB.≅ LinearOptic.ConstantComplement.complement (extension-cc (W × W′) V)
  complements-agree = MB.≅.sym (view-product W W′)

------------------------------------------------------------------------
-- The associativity hexagon, and functoriality of extension

private
  i₁ : ∀ {X : Set i} → X → unit ⇒ F X
  i₁ {X} x = P.ι X (λ _ → unit) x

  κ⇒ : ∀ (W V : Set i) → F (W × V) ⇒ F W ⊗₀ F V
  κ⇒ W V = MB._≅_.from (view-product W V)

  α⇐ : ∀ {X Y Z} → X ⊗₀ (Y ⊗₀ Z) ⇒ (X ⊗₀ Y) ⊗₀ Z
  α⇐ = associator.to

module _ (W W′ V : Set i) where
  private
    module OV = LinearOptic Cl (F V)

    cu₁ : W × (W′ × V) → Obj
    cu₁ _ = unit

    cu₂ : (W × W′) × V → Obj
    cu₂ _ = unit

    shl : W × (W′ × V) → (W × W′) × V
    shl x = (proj₁ x , proj₁ (proj₂ x)) , proj₂ (proj₂ x)

    shr : (W × W′) × V → W × (W′ × V)
    shr y = proj₁ (proj₁ y) , (proj₂ (proj₁ y) , proj₂ y)

  reassoc-from : F (W × (W′ × V)) ⇒ F ((W × W′) × V)
  reassoc-from = P.copair (W × (W′ × V)) cu₁ (λ x → i₁ (shl x))

  reassoc-to : F ((W × W′) × V) ⇒ F (W × (W′ × V))
  reassoc-to = P.copair ((W × W′) × V) cu₂ (λ y → i₁ (shr y))

  -- reassociating the context
  reassoc : F (W × (W′ × V)) MB.≅ F ((W × W′) × V)
  reassoc = record
    { from = reassoc-from
    ; to   = reassoc-to
    ; iso  = record
      { isoˡ = P.jointly-epic (W × (W′ × V)) cu₁ _ _ (λ x → begin
          (reassoc-to ∘ reassoc-from) ∘ i₁ x   ≈⟨ pullʳ (P.copair-ι (W × (W′ × V)) cu₁ _ x) ⟩
          reassoc-to ∘ i₁ (shl x)              ≈⟨ P.copair-ι ((W × W′) × V) cu₂ _ (shl x) ⟩
          i₁ x                                 ≈˘⟨ identityˡ ⟩
          id ∘ i₁ x                            ∎)
      ; isoʳ = P.jointly-epic ((W × W′) × V) cu₂ _ _ (λ y → begin
          (reassoc-from ∘ reassoc-to) ∘ i₁ y   ≈⟨ pullʳ (P.copair-ι ((W × W′) × V) cu₂ _ y) ⟩
          reassoc-from ∘ i₁ (shr y)            ≈⟨ P.copair-ι (W × (W′ × V)) cu₁ _ (shr y) ⟩
          i₁ y                                 ≈˘⟨ identityˡ ⟩
          id ∘ i₁ y                            ∎)
      }
    }

  private
    on-summand : ∀ w w′ v →
      (κ⇒ W W′ ⊗₁ id ∘ κ⇒ (W × W′) V ∘ reassoc-from) ∘ i₁ (w , (w′ , v))
      ≈ (α⇐ ∘ id ⊗₁ κ⇒ W′ V ∘ κ⇒ W (W′ × V)) ∘ i₁ (w , (w′ , v))
    on-summand w w′ v = begin
      (κ⇒ W W′ ⊗₁ id ∘ κ⇒ (W × W′) V ∘ reassoc-from) ∘ i₁ (w , (w′ , v))
        ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
      κ⇒ W W′ ⊗₁ id ∘ κ⇒ (W × W′) V ∘ reassoc-from ∘ i₁ (w , (w′ , v))
        ≈⟨ refl⟩∘⟨ refl⟩∘⟨ P.copair-ι (W × (W′ × V)) cu₁ _ (w , (w′ , v)) ⟩
      κ⇒ W W′ ⊗₁ id ∘ κ⇒ (W × W′) V ∘ i₁ ((w , w′) , v)
        ≈⟨ refl⟩∘⟨ view-product-ι (W × W′) V (w , w′) v ⟩
      κ⇒ W W′ ⊗₁ id ∘ i₁ (w , w′) ⊗₁ i₁ v ∘ unitorˡ.to
        ≈⟨ pullˡ (⟺ ⊗-distrib-over-∘ ○ (view-product-ι W W′ w w′ ⟩⊗⟨ identityˡ)) ⟩
      ((i₁ w ⊗₁ i₁ w′ ∘ unitorˡ.to) ⊗₁ i₁ v) ∘ unitorˡ.to
        ≈⟨ split₁ʳ ⟩∘⟨refl ⟩
      ((i₁ w ⊗₁ i₁ w′) ⊗₁ i₁ v ∘ unitorˡ.to ⊗₁ id) ∘ unitorˡ.to
        ≈⟨ assoc ⟩
      (i₁ w ⊗₁ i₁ w′) ⊗₁ i₁ v ∘ unitorˡ.to ⊗₁ id ∘ unitorˡ.to
        ≈⟨ refl⟩∘⟨ ⟺ unit-split ⟩
      (i₁ w ⊗₁ i₁ w′) ⊗₁ i₁ v ∘ α⇐ ∘ id ⊗₁ unitorˡ.to ∘ unitorˡ.to
        ≈⟨ pullˡ (⟺ assoc-commute-to) ⟩
      (α⇐ ∘ i₁ w ⊗₁ (i₁ w′ ⊗₁ i₁ v)) ∘ id ⊗₁ unitorˡ.to ∘ unitorˡ.to
        ≈⟨ assoc ○ (refl⟩∘⟨ pullˡ (⟺ split₂ʳ)) ⟩
      α⇐ ∘ i₁ w ⊗₁ (i₁ w′ ⊗₁ i₁ v ∘ unitorˡ.to) ∘ unitorˡ.to
        ≈⟨ refl⟩∘⟨ pushˡ ((⟺ identityˡ ⟩⊗⟨ ⟺ (view-product-ι W′ V w′ v)) ○ ⊗-distrib-over-∘) ⟩
      α⇐ ∘ id ⊗₁ κ⇒ W′ V ∘ i₁ w ⊗₁ i₁ (w′ , v) ∘ unitorˡ.to
        ≈⟨ refl⟩∘⟨ refl⟩∘⟨ ⟺ (view-product-ι W (W′ × V) w (w′ , v)) ⟩
      α⇐ ∘ id ⊗₁ κ⇒ W′ V ∘ κ⇒ W (W′ × V) ∘ i₁ (w , (w′ , v))
        ≈⟨ ⟺ (assoc ○ (refl⟩∘⟨ assoc)) ⟩
      (α⇐ ∘ id ⊗₁ κ⇒ W′ V ∘ κ⇒ W (W′ × V)) ∘ i₁ (w , (w′ , v)) ∎

  -- view-product is associative
  hexagon : κ⇒ W W′ ⊗₁ id ∘ κ⇒ (W × W′) V ∘ reassoc-from
          ≈ α⇐ ∘ id ⊗₁ κ⇒ W′ V ∘ κ⇒ W (W′ × V)
  hexagon = P.jointly-epic (W × (W′ × V)) cu₁ _ _
    (λ x → on-summand (proj₁ x) (proj₁ (proj₂ x)) (proj₂ (proj₂ x)))

  -- extending by W and then by W′ is extending by W × W′
  extension-compose :
    two-step W W′ V OV.∼ OC.transport reassoc (extension (W × W′) V)
  extension-compose =
    OC.same-optic (κ⇒ W W′ ∘ unitorˡ.from) T.l∘r S₂.r∘l eq
    where
      module T  = OV.ConstantComplement
                    (OC.transport-cc reassoc (extension-cc (W × W′) V))
      module S₂ = OV.ConstantComplement (two-step-cc W W′ V)

      eq : (κ⇒ W W′ ∘ unitorˡ.from) ⊗₁ id ∘ T.l ≈ S₂.l
      eq = begin
        (κ⇒ W W′ ∘ unitorˡ.from) ⊗₁ id ∘ α⇐ ∘ id ⊗₁ κ⇒ (W × W′) V ∘ unitorˡ.to ∘ reassoc-from
          ≈⟨ split₁ˡ ⟩∘⟨refl ⟩
        (κ⇒ W W′ ⊗₁ id ∘ unitorˡ.from ⊗₁ id) ∘ α⇐ ∘ id ⊗₁ κ⇒ (W × W′) V ∘ unitorˡ.to ∘ reassoc-from
          ≈⟨ assoc ⟩
        κ⇒ W W′ ⊗₁ id ∘ unitorˡ.from ⊗₁ id ∘ α⇐ ∘ id ⊗₁ κ⇒ (W × W′) V ∘ unitorˡ.to ∘ reassoc-from
          ≈⟨ refl⟩∘⟨ pullˡ ((⟺ coherence₁ ⟩∘⟨refl) ○ cancelʳ associator.isoʳ) ⟩
        κ⇒ W W′ ⊗₁ id ∘ unitorˡ.from ∘ id ⊗₁ κ⇒ (W × W′) V ∘ unitorˡ.to ∘ reassoc-from
          ≈⟨ refl⟩∘⟨ pullˡ unitorˡ-commute-from ⟩
        κ⇒ W W′ ⊗₁ id ∘ (κ⇒ (W × W′) V ∘ unitorˡ.from) ∘ unitorˡ.to ∘ reassoc-from
          ≈⟨ refl⟩∘⟨ cancelInner unitorˡ.isoʳ ⟩
        κ⇒ W W′ ⊗₁ id ∘ κ⇒ (W × W′) V ∘ reassoc-from
          ≈⟨ hexagon ⟩
        α⇐ ∘ id ⊗₁ κ⇒ W′ V ∘ κ⇒ W (W′ × V) ∎
