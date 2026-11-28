{-# OPTIONS --without-K --safe #-}

-- Everything in this development.
module All where

-- Descent
import SplitUnitComonadicity   -- split unit ⇒ comonadic
import SectionRetraction       -- a section of f gives a retraction of the unit of f^* ⊣ f_*
import SplitComposition        -- split base change composes (X → Y → Z)

-- Lenses and optics
import LinearCostate           -- costate coalgebras are constant-complement
import Statement               -- that theorem, unpacked
import LensAction              -- a lawful lens makes End(Q) act on S (monoid homomorphism)
import Subsystem               -- ... and the action is ampliation on the Q-factor
import LinearOptic             -- Riley's optics and lawfulness; lawful ⇔ costate coalgebra
import OpticComplement         -- MAIN: a linear optic is lawful ⇔ constant-complement

-- Modalities
import Families                -- contexts = sets: necessity-coalgebras are constant families
import Diagrams                -- contexts = categories/groupoids; gauge invariance
import Projection              -- projection formula: ∐_W K ≅ (∐_W unit) ⊗ K

-- Lens–modality theorems
import RelativeLensModality    -- MAIN: relative theorem for any split f^* ⊣ f_*
import LensModality            -- absolute, contexts = sets, product side
import LensPossibility         -- absolute, contexts = sets, coproduct side
import OpticModality           -- MAIN: lawful optics with view ∐_W unit ⟷ possibility-algebras
import DiagramLens             -- absolute, contexts = groupoids; lawful optics have trivial holonomy

-- A concrete relative instance: f : X → Y a map of sets with a section
import Fam                     -- families over a set
import FamClosed               -- fibrewise closed monoidal structure, fibrewise split idempotents
import RelativeFamilies        -- the relative theorem for f = proj₁ : Σ Y W → Y
-- Composition
import MonoidalCoherence       -- inverse pentagon and Kelly's lemma, proved directly
import OpticComposition        -- MAIN: optics compose; complements multiply; the category Optics
import ContextComposition      -- MAIN: F(W × V) ≅ F W ⊗ F V; composing lenses = composing context extensions

-- Pointer structures
import ClassicalStructure      -- the comonoid on ∐_W unit; the pointer coaction of a dependent type
import PointerBasis            -- MAIN: pointer structures that are lawful lenses are the uniform ones; no basis is selected
import PointerCoordinates      -- the coordinates hypothesis, from zero morphisms and decidable equality

-- Shape
import ShapeView               -- views factor through shape: lim_J (Δ K) ≅ Π_{π₀ J} K
import ShapeViewDual           -- the same on the push-forward side: colim_J (Δ K) ≅ ∐_{π₀ J} K

-- Dagger structure
import DaggerMonoidal          -- dagger monoidal categories; dagger splitting of projections
import ComplementUnique        -- two presentations of a lawful optic differ by a map of complements
import DaggerOptic             -- MAIN: lawful and self-adjoint ⇔ unitary constant complement
import DaggerComposition       -- unitary observers compose; unitary transport
