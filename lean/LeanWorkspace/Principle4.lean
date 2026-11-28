module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions

/-!
# Shape does not commute with the exponential

Companion to *The Computational Real*, Appendix B.8, Principle 4, which offers
`!(ʃ A) ≃ ʃ(! A)` as an instance of "exponentials commute with modalities".

Model.  A dependent linear type over the context `BG` is a representation of `G`.

* Shape acts on it by coinvariants.  This is the left adjoint of the functor that gives a
  module the trivial action (`Rep.coinvariantsAdjunction`), i.e. the colimit over the one
  piece of `BG`.
* The exponential is the comonad of the free-forgetful adjunction between sets and modules
  (`ModuleCat.adj`).  Applied fibrewise to a representation `V` it gives the permutation
  representation on the free module on the points of `V`.

Counterexample.  `k = ZMod 3`, `G = kˣ = {1, -1}`, `V = k` with the sign action.

* `ʃ ! V`, the coinvariants of the permutation module, surjects onto `k × k`
  (one coordinate for each of the two orbits `{0}` and `{1, -1}`).
* `ʃ V`, the coinvariants of the sign representation, is zero, so `! ʃ V` is the free module
  on one point, a line.

Hence there is no linear equivalence between them
(`shape_bang_not_equiv_bang_shape`), and no isomorphism in `ModuleCat k` between the
corresponding values of Mathlib's functors (`shape_bang_not_iso_bang_shape`).
-/

public section

namespace LeanWorkspace.Principle4

open Representation

/-- The field with three elements. -/
abbrev k : Type := ZMod 3

/-- The group of signs `{1, -1}`, realised as the units of `k`. -/
abbrev G : Type := (ZMod 3)ˣ

/-- The sign representation of `G` on the line `k`. -/
def sign : Representation k G k := ofDistribMulAction k G k

/-- The exponential of the sign representation: the free module on the underlying set of `k`,
with `G` permuting the basis. -/
noncomputable def bang : Representation k G (MonoidAlgebra k k) := ofMulAction k G k

theorem sign_neg_one_sub (x : k) : sign (-1) x - x = x := by
  simp only [sign, ofDistribMulAction_apply_apply, Units.smul_def, Units.val_neg, Units.val_one,
    smul_eq_mul]
  revert x
  decide

theorem coinvariants_sign_eq_zero (a : Coinvariants sign) : a = 0 := by
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective sign a
  rw [Coinvariants.mk_eq_zero]
  exact Coinvariants.mem_ker_of_eq (-1) x x (sign_neg_one_sub x)

noncomputable instance : Unique (Coinvariants sign) := ⟨⟨0⟩, coinvariants_sign_eq_zero⟩

/-- A function on the points of `k` that is constant on the two orbits `{0}` and `{1, -1}`. -/
def orbitFn (x : k) : k × k := if x = 0 then (1, 0) else (0, 1)

theorem orbitFn_smul (g : G) (x : k) : orbitFn (g • x) = orbitFn x := by
  revert g x
  decide

noncomputable def orbitMap : MonoidAlgebra k k →ₗ[k] k × k :=
  Finsupp.linearCombination k orbitFn ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem orbitMap_single (x r : k) : orbitMap (MonoidAlgebra.single x r) = r • orbitFn x := by
  change Finsupp.linearCombination k orbitFn (MonoidAlgebra.single x r).coeff = _
  rw [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]

theorem orbitMap_invariant (g : G) : orbitMap ∘ₗ bang g = orbitMap := by
  refine MonoidAlgebra.lhom_ext' fun x => LinearMap.ext fun r => ?_
  change orbitMap (bang g (MonoidAlgebra.single x r)) = orbitMap (MonoidAlgebra.single x r)
  rw [bang, ofMulAction_single, orbitMap_single, orbitMap_single, orbitFn_smul]

noncomputable def orbitLift : Coinvariants bang →ₗ[k] k × k :=
  Coinvariants.lift bang orbitMap orbitMap_invariant

theorem orbitLift_surjective : Function.Surjective orbitLift := by
  rintro ⟨a, b⟩
  refine ⟨Coinvariants.mk bang (MonoidAlgebra.single 0 a + MonoidAlgebra.single 1 b), ?_⟩
  simp [orbitLift, Coinvariants.lift_mk, orbitMap_single, orbitFn]

theorem shape_bang_not_equiv_bang_shape :
    IsEmpty (Coinvariants bang ≃ₗ[k] (Coinvariants sign →₀ k)) := by
  refine ⟨fun e => ?_⟩
  let u : (Coinvariants sign →₀ k) ≃ₗ[k] k := Finsupp.uniqueLinearEquiv k k (0 : Coinvariants sign)
  let h : k → k × k := fun t => orbitLift (e.symm (u.symm t))
  have hs : Function.Surjective h :=
    orbitLift_surjective.comp (e.symm.surjective.comp u.symm.surjective)
  have hcard := Fintype.card_le_of_surjective h hs
  exact absurd hcard (by decide)

open CategoryTheory

/-- Shape, on a dependent linear type over `BG`: Mathlib's coinvariants functor, which is left
adjoint to the functor giving a module the trivial action. -/
noncomputable example : Rep.coinvariantsFunctor k G ⊣ Rep.trivialFunctor k G :=
  Rep.coinvariantsAdjunction k G

/-- The exponential on linear types: the comonad of Mathlib's free-forgetful adjunction. -/
noncomputable example : ModuleCat.free k ⊣ forget (ModuleCat k) := ModuleCat.adj k

/-- The same statement for Mathlib's categorical constructions: the coinvariants of the
permutation representation on the points of the sign representation are not isomorphic to the
free module on the points of its coinvariants. -/
theorem shape_bang_not_iso_bang_shape :
    IsEmpty ((Rep.coinvariantsFunctor k G).obj (Rep.ofMulAction k G k) ≅
      (ModuleCat.free k).obj ((Rep.coinvariantsFunctor k G).obj (Rep.of sign) : Type)) := by
  refine ⟨fun i => ?_⟩
  exact shape_bang_not_equiv_bang_shape.false i.toLinearEquiv

end LeanWorkspace.Principle4
