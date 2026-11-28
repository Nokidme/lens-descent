module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# The split-unit descent lemma

Let `L ⊣ R` be an adjunction whose unit has a natural retraction `ρ : L ⋙ R ⟶ 𝟭 C`.  If
idempotents split in `C`, the comparison functor from `C` to the coalgebras of the comonad
`R ⋙ L` is an equivalence: `L` is comonadic (`comparison_isEquivalence`).

This is the lemma behind the lens–modality theorems of the Agda development
(`SplitUnitComonadicity.agda`).  Read for `L = f^*` and `R = f_*` along a map of contexts `f`
with a section, it says that every coalgebra of the necessity comonad `□_f = f^* f_*` is of the
form `f^* K`, and that maps of coalgebras are maps of the `K`'s.

The proof does not use Beck's theorem.  A coalgebra `(S, σ)` gives an idempotent `R σ ≫ ρ` on
`R S`; its splitting `K` satisfies `L K ≅ S`.

The section `Core` proves the statements for unbundled data (families `η`, `ε`, `r` with their
naturality and triangle equations), so that all rewriting happens between syntactically plain
terms.  The theorems after it specialise to a Mathlib adjunction.
-/

public section

namespace LeanWorkspace.SplitUnit

open CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C}

section Core

theorem core_recover
    (η : ∀ X : C, X ⟶ R.obj (L.obj X)) (r : ∀ X : C, R.obj (L.obj X) ⟶ X)
    (r_nat : ∀ {X Y : C} (f : X ⟶ Y), R.map (L.map f) ≫ r Y = r X ≫ f)
    (ηr : ∀ X, η X ≫ r X = 𝟙 X)
    {X Y : C} (f : X ⟶ Y) :
    η X ≫ R.map (L.map f) ≫ r Y = f := by
  rw [r_nat f, ← Category.assoc, ηr, Category.id_comp]

theorem core_full
    (η : ∀ X : C, X ⟶ R.obj (L.obj X)) (r : ∀ X : C, R.obj (L.obj X) ⟶ X)
    (ηr : ∀ X, η X ≫ r X = 𝟙 X)
    {X Y : C} (g : L.obj X ⟶ L.obj Y)
    (hg : L.map (η X) ≫ L.map (R.map g) = g ≫ L.map (η Y)) :
    L.map (η X ≫ R.map g ≫ r Y) = g := by
  rw [L.map_comp, L.map_comp, ← Category.assoc, hg, Category.assoc, ← L.map_comp, ηr,
    L.map_id, Category.comp_id]

theorem core_essSurj [IsIdempotentComplete C]
    (η : ∀ X : C, X ⟶ R.obj (L.obj X)) (ε : ∀ Y : D, L.obj (R.obj Y) ⟶ Y)
    (r : ∀ X : C, R.obj (L.obj X) ⟶ X)
    (η_nat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ η Y = η X ≫ R.map (L.map f))
    (ε_nat : ∀ {X Y : D} (g : X ⟶ Y), L.map (R.map g) ≫ ε Y = ε X ≫ g)
    (r_nat : ∀ {X Y : C} (f : X ⟶ Y), R.map (L.map f) ≫ r Y = r X ≫ f)
    (left_tri : ∀ X : C, L.map (η X) ≫ ε (L.obj X) = 𝟙 (L.obj X))
    (right_tri : ∀ Y : D, η (R.obj Y) ≫ R.map (ε Y) = 𝟙 (R.obj Y))
    (ηr : ∀ X, η X ≫ r X = 𝟙 X)
    (S : D) (σ : S ⟶ L.obj (R.obj S))
    (counit : σ ≫ ε S = 𝟙 S)
    (coassoc : σ ≫ L.map (η (R.obj S)) = σ ≫ L.map (R.map σ)) :
    ∃ (K : C) (φ : L.obj K ⟶ S) (ψ : S ⟶ L.obj K),
      φ ≫ ψ = 𝟙 (L.obj K) ∧ ψ ≫ φ = 𝟙 S ∧
      L.map (η K) ≫ L.map (R.map φ) = φ ≫ σ := by
  -- the descent idempotent `R σ ≫ r` on `R S`
  have key : (R.map σ ≫ r (R.obj S)) ≫ R.map σ = (R.map σ ≫ r (R.obj S)) ≫ η (R.obj S) :=
    calc (R.map σ ≫ r (R.obj S)) ≫ R.map σ
        = R.map σ ≫ R.map (L.map (R.map σ)) ≫ r _ := by rw [Category.assoc, r_nat]
      _ = R.map (σ ≫ L.map (R.map σ)) ≫ r _ := by rw [R.map_comp, Category.assoc]
      _ = R.map (σ ≫ L.map (η (R.obj S))) ≫ r _ := by rw [coassoc]
      _ = R.map σ ≫ R.map (L.map (η (R.obj S))) ≫ r _ := by rw [R.map_comp, Category.assoc]
      _ = (R.map σ ≫ r (R.obj S)) ≫ η (R.obj S) := by rw [r_nat, Category.assoc]
  have idem : (R.map σ ≫ r (R.obj S)) ≫ (R.map σ ≫ r (R.obj S)) = R.map σ ≫ r (R.obj S) :=
    calc (R.map σ ≫ r (R.obj S)) ≫ (R.map σ ≫ r (R.obj S))
        = ((R.map σ ≫ r (R.obj S)) ≫ R.map σ) ≫ r (R.obj S) := by simp only [Category.assoc]
      _ = ((R.map σ ≫ r (R.obj S)) ≫ η (R.obj S)) ≫ r (R.obj S) := by rw [key]
      _ = R.map σ ≫ r (R.obj S) := by rw [Category.assoc, ηr, Category.comp_id]
  obtain ⟨K, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split _ _ idem
  have hie : i ≫ (R.map σ ≫ r (R.obj S)) = i := by
    rw [← hpi, ← Category.assoc, hip, Category.id_comp]
  -- `i` equalizes the coaction and the unit
  have eq : i ≫ R.map σ = i ≫ η (R.obj S) :=
    calc i ≫ R.map σ
        = (i ≫ (R.map σ ≫ r (R.obj S))) ≫ R.map σ := by rw [hie]
      _ = i ≫ ((R.map σ ≫ r (R.obj S)) ≫ R.map σ) := by simp only [Category.assoc]
      _ = i ≫ ((R.map σ ≫ r (R.obj S)) ≫ η (R.obj S)) := by rw [key]
      _ = (i ≫ (R.map σ ≫ r (R.obj S))) ≫ η (R.obj S) := by simp only [Category.assoc]
      _ = i ≫ η (R.obj S) := by rw [hie]
  have claim : i ≫ R.map σ ≫ R.map (L.map p) = η K :=
    calc i ≫ R.map σ ≫ R.map (L.map p)
        = (i ≫ R.map σ) ≫ R.map (L.map p) := by rw [Category.assoc]
      _ = (i ≫ η (R.obj S)) ≫ R.map (L.map p) := by rw [eq]
      _ = (η K ≫ R.map (L.map i)) ≫ R.map (L.map p) := by rw [η_nat i]
      _ = η K ≫ R.map (L.map (i ≫ p)) := by rw [Category.assoc, ← R.map_comp, ← L.map_comp]
      _ = η K := by rw [hip, L.map_id, R.map_id, Category.comp_id]
  have ψφ : (σ ≫ L.map p) ≫ (L.map i ≫ ε S) = 𝟙 S :=
    calc (σ ≫ L.map p) ≫ (L.map i ≫ ε S)
        = σ ≫ L.map (p ≫ i) ≫ ε S := by rw [L.map_comp]; simp only [Category.assoc]
      _ = σ ≫ L.map (R.map σ ≫ r (R.obj S)) ≫ ε S := by rw [hpi]
      _ = (σ ≫ L.map (R.map σ)) ≫ L.map (r (R.obj S)) ≫ ε S := by
        rw [L.map_comp]; simp only [Category.assoc]
      _ = (σ ≫ L.map (η (R.obj S))) ≫ L.map (r (R.obj S)) ≫ ε S := by rw [coassoc]
      _ = σ ≫ L.map (η (R.obj S) ≫ r (R.obj S)) ≫ ε S := by
        rw [L.map_comp]; simp only [Category.assoc]
      _ = 𝟙 S := by rw [ηr, L.map_id, Category.id_comp, counit]
  have φψ : (L.map i ≫ ε S) ≫ (σ ≫ L.map p) = 𝟙 (L.obj K) :=
    calc (L.map i ≫ ε S) ≫ (σ ≫ L.map p)
        = L.map i ≫ (ε S ≫ σ) ≫ L.map p := by simp only [Category.assoc]
      _ = L.map i ≫ (L.map (R.map σ) ≫ ε (L.obj (R.obj S))) ≫ L.map p := by rw [ε_nat σ]
      _ = L.map i ≫ L.map (R.map σ) ≫ (ε (L.obj (R.obj S)) ≫ L.map p) := by
        simp only [Category.assoc]
      _ = L.map i ≫ L.map (R.map σ) ≫ (L.map (R.map (L.map p)) ≫ ε (L.obj K)) := by
        rw [ε_nat (L.map p)]
      _ = L.map (i ≫ R.map σ ≫ R.map (L.map p)) ≫ ε (L.obj K) := by
        simp only [L.map_comp, Category.assoc]
      _ = 𝟙 (L.obj K) := by rw [claim, left_tri]
  have lhs : L.map (η K) ≫ L.map (R.map (L.map i ≫ ε S)) = L.map i :=
    calc L.map (η K) ≫ L.map (R.map (L.map i ≫ ε S))
        = L.map (η K ≫ R.map (L.map i) ≫ R.map (ε S)) := by
          simp only [L.map_comp, R.map_comp]
      _ = L.map ((i ≫ η (R.obj S)) ≫ R.map (ε S)) := by rw [η_nat i, Category.assoc]
      _ = L.map i := by rw [Category.assoc, right_tri, Category.comp_id]
  have rhs : (L.map i ≫ ε S) ≫ σ = L.map i :=
    calc (L.map i ≫ ε S) ≫ σ
        = L.map i ≫ (ε S ≫ σ) := by rw [Category.assoc]
      _ = L.map i ≫ L.map (R.map σ) ≫ ε (L.obj (R.obj S)) := by rw [ε_nat σ]
      _ = L.map (i ≫ R.map σ) ≫ ε (L.obj (R.obj S)) := by rw [L.map_comp, Category.assoc]
      _ = L.map (i ≫ η (R.obj S)) ≫ ε (L.obj (R.obj S)) := by rw [eq]
      _ = L.map i ≫ L.map (η (R.obj S)) ≫ ε (L.obj (R.obj S)) := by
        rw [L.map_comp, Category.assoc]
      _ = L.map i := by rw [left_tri, Category.comp_id]
  exact ⟨K, L.map i ≫ ε S, σ ≫ L.map p, φψ, ψφ, by rw [lhs, rhs]⟩

end Core

variable (adj : L ⊣ R) (ρ : L ⋙ R ⟶ 𝟭 C) (hρ : ∀ X, adj.unit.app X ≫ ρ.app X = 𝟙 X)

include hρ in
/-- A morphism is recovered from its image under `L`. -/
theorem recover {X Y : C} (f : X ⟶ Y) :
    adj.unit.app X ≫ R.map (L.map f) ≫ ρ.app Y = f :=
  core_recover (fun X => adj.unit.app X) (fun X => ρ.app X) (fun f => ρ.naturality f) hρ f

include hρ in
theorem comparison_faithful : (Comonad.comparison adj).Faithful where
  map_injective {X Y} f g w := by
    have h : L.map f = L.map g := congrArg Comonad.Coalgebra.Hom.f w
    have hf := recover adj ρ hρ f
    have hg := recover adj ρ hρ g
    rw [h] at hf
    exact hf.symm.trans hg

include hρ in
theorem comparison_full : (Comonad.comparison adj).Full where
  map_surjective {X Y} g := by
    refine ⟨adj.unit.app X ≫ R.map g.f ≫ ρ.app Y, ?_⟩
    apply Comonad.Coalgebra.Hom.ext
    exact core_full (fun X => adj.unit.app X) (fun X => ρ.app X) hρ g.f g.h

include hρ in
theorem comparison_essSurj [IsIdempotentComplete C] : (Comonad.comparison adj).EssSurj where
  mem_essImage X := by
    obtain ⟨K, φ, ψ, φψ, ψφ, w⟩ :=
      core_essSurj (fun X => adj.unit.app X) (fun Y => adj.counit.app Y) (fun X => ρ.app X)
        (fun f => adj.unit.naturality f) (fun g => adj.counit.naturality g)
        (fun f => ρ.naturality f) adj.left_triangle_components adj.right_triangle_components
        hρ X.A X.a X.counit X.coassoc
    exact ⟨K, ⟨Comonad.Coalgebra.isoMk ⟨φ, ψ, φψ, ψφ⟩ w⟩⟩

include hρ in
/-- The split-unit descent lemma: `L` is comonadic. -/
theorem comparison_isEquivalence [IsIdempotentComplete C] :
    (Comonad.comparison adj).IsEquivalence := by
  have := comparison_faithful adj ρ hρ
  have := comparison_full adj ρ hρ
  have := comparison_essSurj adj ρ hρ
  exact { }

end LeanWorkspace.SplitUnit
