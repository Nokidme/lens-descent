module

public import LeanWorkspace.SplitUnit
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Lawful linear lenses are tensor decompositions

A lawful linear lens with view `A` on a state object `S`, in a monoidal category in which
`A ⊗ -` has a right adjoint `[A, -]`, is a coalgebra of the costate (store) comonad
`S ↦ A ⊗ [A, S]` (Riley, *Categories of Optics*, Theorem 4.4.1 and Section 4.8).

Theorem (`lawful_lens_constant_complement`).  If idempotents split and the monoidal unit is a
retract of `A`, every such coalgebra is isomorphic to `A ⊗ K` for some `K`: a lawful linear lens
is a tensor decomposition of its state, the view times a constant complement.  More precisely
the comparison functor `K ↦ A ⊗ K` is an equivalence onto the coalgebras
(`costate_comparison_isEquivalence`).

This is the coalgebra form of Theorem 1 of the Agda development (`LinearCostate.agda`).  Mathlib
tensors on the left, so the complement appears on the right here.  The optic (coend) form of the
theorem is not ported.

The last section instantiates the theorem for modules over a commutative ring: the view is any
module `A` with an element `a` and a functional `f` with `f a = 1`.
-/

public section

namespace LeanWorkspace.LinearLens

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Core

/-! Unbundled data, so that rewriting happens between syntactically plain terms. -/

variable (A : C) (H : C ⥤ C) (pt : 𝟙_ C ⟶ A) (copt : A ⟶ 𝟙_ C)
  (ev : ∀ Y : C, A ⊗ H.obj Y ⟶ Y)

/-- Evaluate at the point, then discard the view. -/
def coreRetraction (K : C) : H.obj (A ⊗ K) ⟶ K :=
  (λ_ (H.obj (A ⊗ K))).inv ≫ pt ▷ H.obj (A ⊗ K) ≫ ev (A ⊗ K) ≫ copt ▷ K ≫ (λ_ K).hom

theorem coreRetraction_naturality
    (ev_nat : ∀ {X Y : C} (f : X ⟶ Y), A ◁ H.map f ≫ ev Y = ev X ≫ f)
    {X Y : C} (f : X ⟶ Y) :
    H.map (A ◁ f) ≫ coreRetraction A H pt copt ev Y = coreRetraction A H pt copt ev X ≫ f := by
  unfold coreRetraction
  calc H.map (A ◁ f) ≫ (λ_ (H.obj (A ⊗ Y))).inv ≫ pt ▷ H.obj (A ⊗ Y) ≫ ev (A ⊗ Y) ≫
          copt ▷ Y ≫ (λ_ Y).hom
      = (λ_ (H.obj (A ⊗ X))).inv ≫ (𝟙_ C ◁ H.map (A ◁ f)) ≫ pt ▷ H.obj (A ⊗ Y) ≫
          ev (A ⊗ Y) ≫ copt ▷ Y ≫ (λ_ Y).hom := by
        rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc]
    _ = (λ_ (H.obj (A ⊗ X))).inv ≫ pt ▷ H.obj (A ⊗ X) ≫ (A ◁ H.map (A ◁ f)) ≫
          ev (A ⊗ Y) ≫ copt ▷ Y ≫ (λ_ Y).hom := by
        rw [← Category.assoc (𝟙_ C ◁ H.map (A ◁ f)), whisker_exchange, Category.assoc]
    _ = (λ_ (H.obj (A ⊗ X))).inv ≫ pt ▷ H.obj (A ⊗ X) ≫ ev (A ⊗ X) ≫ (A ◁ f) ≫
          copt ▷ Y ≫ (λ_ Y).hom := by
        rw [← Category.assoc (A ◁ H.map (A ◁ f)), ev_nat, Category.assoc]
    _ = (λ_ (H.obj (A ⊗ X))).inv ≫ pt ▷ H.obj (A ⊗ X) ≫ ev (A ⊗ X) ≫ copt ▷ X ≫
          (𝟙_ C ◁ f) ≫ (λ_ Y).hom := by
        rw [← Category.assoc (A ◁ f), whisker_exchange, Category.assoc]
    _ = ((λ_ (H.obj (A ⊗ X))).inv ≫ pt ▷ H.obj (A ⊗ X) ≫ ev (A ⊗ X) ≫ copt ▷ X ≫
          (λ_ X).hom) ≫ f := by
        rw [leftUnitor_naturality]
        simp only [Category.assoc]

theorem coreRetraction_unit (h : pt ≫ copt = 𝟙 (𝟙_ C))
    (K : C) (coev : K ⟶ H.obj (A ⊗ K)) (tri : A ◁ coev ≫ ev (A ⊗ K) = 𝟙 (A ⊗ K)) :
    coev ≫ coreRetraction A H pt copt ev K = 𝟙 K := by
  unfold coreRetraction
  calc coev ≫ (λ_ (H.obj (A ⊗ K))).inv ≫ pt ▷ H.obj (A ⊗ K) ≫ ev (A ⊗ K) ≫
          copt ▷ K ≫ (λ_ K).hom
      = (λ_ K).inv ≫ (𝟙_ C ◁ coev) ≫ pt ▷ H.obj (A ⊗ K) ≫ ev (A ⊗ K) ≫
          copt ▷ K ≫ (λ_ K).hom := by
        rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc]
    _ = (λ_ K).inv ≫ pt ▷ K ≫ (A ◁ coev) ≫ ev (A ⊗ K) ≫ copt ▷ K ≫ (λ_ K).hom := by
        rw [← Category.assoc (𝟙_ C ◁ coev), whisker_exchange, Category.assoc]
    _ = (λ_ K).inv ≫ pt ▷ K ≫ copt ▷ K ≫ (λ_ K).hom := by
        rw [← Category.assoc (A ◁ coev), tri, Category.id_comp]
    _ = 𝟙 K := by
        rw [← Category.assoc (pt ▷ K), ← comp_whiskerRight, h, id_whiskerRight,
          Category.id_comp, Iso.inv_hom_id]

end Core

variable (A : C) [Closed A] (pt : 𝟙_ C ⟶ A) (copt : A ⟶ 𝟙_ C) (h : pt ≫ copt = 𝟙 (𝟙_ C))

/-- The costate (store) comonad `S ↦ A ⊗ [A, S]`. -/
abbrev costate : Comonad C := (ihom.adjunction A).toComonad

/-- A lawful linear lens with view `A`: a coalgebra of the costate comonad. -/
abbrev LawfulLinearLens : Type max u v := (costate A).Coalgebra

/-- The retraction of the coevaluation `K ⟶ [A, A ⊗ K]`. -/
def retraction : tensorLeft A ⋙ ihom A ⟶ 𝟭 C where
  app K := coreRetraction A (ihom A) pt copt (fun Y => (ihom.ev A).app Y) K
  naturality _ _ f :=
    coreRetraction_naturality A (ihom A) pt copt (fun Y => (ihom.ev A).app Y)
      (fun g => ihom.ev_naturality A g) f

include h in
theorem unit_retraction (K : C) :
    (ihom.adjunction A).unit.app K ≫ (retraction A pt copt).app K = 𝟙 K :=
  coreRetraction_unit A (ihom A) pt copt (fun Y => (ihom.ev A).app Y) h K
    ((ihom.coev A).app K) (ihom.ev_coev A K)

include h in
/-- Lawful linear lenses with view `A` are the same as objects `K`, through `K ↦ A ⊗ K`. -/
theorem costate_comparison_isEquivalence [IsIdempotentComplete C] :
    (Comonad.comparison (ihom.adjunction A)).IsEquivalence :=
  SplitUnit.comparison_isEquivalence _ (retraction A pt copt) (unit_retraction A pt copt h)

include h in
/-- Every lawful linear lens is a tensor decomposition of its state: the view times a constant
complement. -/
theorem lawful_lens_constant_complement [IsIdempotentComplete C] (X : LawfulLinearLens A) :
    ∃ K : C, Nonempty (A ⊗ K ≅ X.A) := by
  have := SplitUnit.comparison_essSurj (ihom.adjunction A) (retraction A pt copt)
    (unit_retraction A pt copt h)
  obtain ⟨K, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (Comonad.comparison (ihom.adjunction A)) X
  exact ⟨K, ⟨((costate A).forget).mapIso i⟩⟩

section Modules

/-! The theorem for modules over a commutative ring. -/

variable (k : Type u) [CommRing k] (V : ModuleCat.{u} k) (a : V) (f : V →ₗ[k] k) (hf : f a = 1)

include hf in
/-- A lawful linear lens on a `k`-module `S` whose view `V` has an element `a` and a functional
`f` with `f a = 1` exhibits `S` as `V ⊗ K`. -/
theorem module_lawful_lens_constant_complement (X : LawfulLinearLens V) :
    ∃ K : ModuleCat.{u} k, Nonempty (V ⊗ K ≅ X.A) := by
  refine lawful_lens_constant_complement V
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k V a)) (ModuleCat.ofHom f) ?_ X
  ext
  simp [hf]

end Modules

end LeanWorkspace.LinearLens
