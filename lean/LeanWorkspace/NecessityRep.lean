module

public import LeanWorkspace.SplitUnit
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Necessity coalgebras on representations are the trivial representations

An instance of the split-unit descent lemma inside Mathlib's representation theory.

The context is `BG`.  Linear types over the point are `k`-modules, linear types over `BG` are
representations of `G`.  Pulling back along `BG → pt` gives a module the trivial action
(`Rep.trivialFunctor`), and its right adjoint takes invariants (`Rep.invariantsFunctor`).  The
necessity comonad `□ = (trivial action) ∘ (invariants)` lives on representations.

The unit of the adjunction is split: the invariants of a trivial representation are the whole
module.  So by `SplitUnit.comparison_isEquivalence` the comparison functor is an equivalence:
the coalgebras of `□` are exactly the trivial representations, and maps of coalgebras are
exactly linear maps.  This is the modality half of the relative lens–modality theorem
(`RelativeLensModality.agda`, part (2)) and of the gauge-invariance theorem (`Diagrams.agda`),
for Mathlib's own `Rep k G`.
-/

public section

namespace LeanWorkspace.NecessityRep

open CategoryTheory

universe w u v

variable (k : Type u) [CommRing k] (G : Type v) [Group G]

/-- The retraction of the unit: the invariants of a trivial representation include into the
module, and are all of it. -/
noncomputable def retraction :
    Rep.trivialFunctor.{w} k G ⋙ Rep.invariantsFunctor k G ⟶ 𝟭 (ModuleCat.{w} k) where
  app M := ModuleCat.ofHom (Submodule.subtype _)

theorem unit_retraction (M : ModuleCat.{w} k) :
    (Rep.invariantsAdjunction k G).unit.app M ≫ (retraction k G).app M = 𝟙 M := by
  ext x
  rfl

/-- The coalgebras of the necessity comonad on `Rep k G` are the trivial representations. -/
theorem necessity_coalgebras_are_trivial :
    (Comonad.comparison
      (Rep.invariantsAdjunction k G :
        Rep.trivialFunctor.{w} k G ⊣ Rep.invariantsFunctor k G)).IsEquivalence :=
  SplitUnit.comparison_isEquivalence _ (retraction k G) (unit_retraction k G)

end LeanWorkspace.NecessityRep
