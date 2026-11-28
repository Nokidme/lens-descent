# Lawful linear optics, descent, and base-change modalities

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24616362.svg)](https://doi.org/10.5281/zenodo.24616362)

Machine-checked companion to Appendix B.7.1 and Sections 8.8 and 8.9 of
*The Computational Real: Toward a Naturalist Computational Metaphysics* (Vernon Press).

The development proves, in a 1-categorical setting, that lawful optics in a closed
monoidal category are tensor factors (constant complement), identifies them with the
(co)algebras of base-change modalities along a map with a section, and derives a few
consequences: gauge invariance of lawful observations over a groupoid of contexts,
composition for product contexts, pointer coactions, and a unitarity theorem for
optics in a dagger category.

It is written twice. The whole of it is in Agda against agda-categories. The core
(the descent lemma, the constant-complement theorem with a concrete model, part of the
relative theorem, and one counterexample) is repeated in Lean 4 against mathlib.

## What is proved

Optics are Riley's: pairs `⟨l | r⟩` with a residual, modulo the coend relation; lawful
means `outside = id` and `once = twice`.

| Statement | Agda | Lean |
|---|---|---|
| Descent lemma: an adjunction with split unit, on a category with split idempotents, has a comonadic left adjoint | `SplitUnitComonadicity` | `SplitUnit` |
| Riley's Theorem 4.4.1 for a closed monoidal category acting on itself; `Optic(S, A) ≅ Hom(S, [A, S] ⊗ A)` | `LinearOptic` | `Optic` |
| Costate coalgebras have constant complement | `LinearCostate`, `Statement` | `LinearLens` |
| Theorem 1. C closed monoidal with split idempotents, the unit a retract of A: an optic `S ⇸ A` is lawful iff it is `⟨l | r⟩` with `l : S → K ⊗ A` and `r` mutually inverse; K is unique up to isomorphism | `OpticComplement`, `ComplementUnique` | `Optic` (with modules over a commutative ring as a model) |
| A lawful optic makes `End(A)` act on S unitally and multiplicatively | `LensAction`, `Subsystem` | |
| Theorem 2. W a pointed set, `Q = ∐_W 1`: lawful optics with view Q are exactly the total types of algebras of `◇ = p* p_!`; product-side version for `□` | `OpticModality`, `LensModality`, `LensPossibility`, `Families`, `Projection` | |
| Theorem 3. For an adjunction `f* ⊣ f_*` whose unit has a natural retraction, with `Q_f = f_* f* 1`: an optic into `Q_f` is lawful iff its source is `K ⊗ Q_f`; every coalgebra of `f* f_*` is `f* K` | `RelativeLensModality`, `SectionRetraction`, `SplitComposition`, `Fam`, `FamClosed`, `RelativeFamilies` | `NecessityRep` (coalgebra half, for the context BG) |
| Theorem 4. Contexts a category J, `□ = Δ lim`: a counital coaction `H ⇒ □H` forces path-independent transport and trivial holonomy; with an object in J the `□`-coalgebras are the constant diagrams | `Diagrams`, `DiagramLens` | `NecessityRep` (for BG) |
| Theorem 5. Optics compose, lawful optics are closed under composition; `F(W × V) ≅ F W ⊗ F V`, and extending a context twice agrees with extending by the product | `OpticComposition`, `ContextComposition` | |
| Theorem 6. `Q = F W` is a comonoid; pointer coactions are counital and coassociative; the pointer coaction is the instrument of a constant-complement optic iff all fibres are isomorphic (see the file headers for the side conditions); every isomorphism `S ≅ Q` is a lawful lens | `ClassicalStructure`, `PointerBasis`, `PointerCoordinates` | |
| Theorem 7. Limits and colimits of constant diagrams over J are products and coproducts over its set of pieces | `ShapeView`, `ShapeViewDual` | |
| Theorem 8. In a closed monoidal dagger category (idempotents split, projections dagger-split, the view has an isometric point): an optic is lawful and self-adjoint iff it is `⟨u | u†⟩` with u unitary; such optics compose | `DaggerMonoidal`, `DaggerOptic`, `DaggerComposition` | |
| Counterexample: for the sign representation of Z/2 over F_3, coinvariants do not commute with the free-module-on-underlying-set comonad (dimensions 2 and 1) | | `Principle4` |
| Monoidal coherence lemmas used above, proved from the axioms | `MonoidalCoherence` | |

## What is not proved

- Everything is 1-categorical. Nothing here is a statement inside Linear Homotopy Type
  Theory, about parameterized spectra, or with coherence at all levels.
- Only lawful optics of shape `(S, S) → (A, A)` for a closed monoidal category acting on
  itself are covered.
- Theorems 5 to 8 have no formalized concrete model. In particular there is no
  formalized category of Hilbert spaces; Theorem 8 is abstract.
- Agda categories are setoid-enriched (agda-categories); the Lean files use mathlib's
  categories.

## Prior art

Most ingredients are in print. The optic laws and the coalgebra description are
M. Riley, *Categories of Optics* (arXiv:1809.00738). The descent lemma is B. Mesablishvili,
*Monads of effective descent type and comonadicity*, Theory Appl. Categ. 16 (2006),
Proposition 3.16, with predecessors in Janelidze and Tholen's *Facets of Descent*. The
cartesian constant-complement theorem is Johnson, Rosebrugh and Wood, *Algebras and
update strategies*, J.UCS 16 (2010). The objects of Theorem 6 are those of Coecke and
Pavlović, *Quantum measurements without sums* (arXiv:quant-ph/0608035). Theorem 8 is
related to D. Unruh, *Quantum references* (arXiv:2105.10914). Theorem 1 is the
composite of the first two results; we did not find the composite stated.

## Checking it

### Agda

Agda 2.6.4.3, standard library 2.0, agda-categories 0.2.0. All files use
`--without-K --safe`; there are no postulates and no holes.

Register the two libraries (the library file `agda/lens-descent.agda-lib` depends on
`standard-library-2.0` and `agda-categories`), then

    cd agda
    ./build.sh

The script checks the 32 modules one process at a time, in dependency order, and then
`All.agda`. Peak memory is about 1.2 GB. Running `agda All.agda` directly from a clean
state also works given enough memory.

### Lean

Lean 4.36.0 with mathlib v4.36.0 (pinned in `lean/lean-toolchain`, `lean/lakefile.toml`
and `lean/lake-manifest.json`).

    cd lean
    lake exe cache get
    lake build

The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`; check
with `#print axioms`. There is no `sorry` and no added axiom.

### Numerical checks

`checks/` holds two small Python scripts (numpy for the first). They are illustrations,
not part of any proof: a finite-dimensional reading of Theorem 8, and the dimension
count behind the Lean counterexample.

## Layout

    agda/     the Agda development (flat module names), build.sh, library file
    lean/     the Lean development (library LeanWorkspace)
    checks/   numerical illustrations

## How this was written

The proofs were developed by the author working with an AI system (Claude,
Anthropic), which wrote most of the proof terms. Their correctness does not rest on
that: every statement is checked by Agda or Lean, and the commands above reproduce
the check.

## Licence and citation

MIT; see `LICENSE`.

The release v1.0.0 is archived on Zenodo. To cite the exact state of the code that the
book refers to, use the version DOI:

> Witkowski, N. (2026). *Lawful linear optics, descent, and base-change modalities: a
> formalization in Agda and Lean* (v1.0.0). Zenodo. https://doi.org/10.5281/zenodo.24616363

The DOI [10.5281/zenodo.24616362](https://doi.org/10.5281/zenodo.24616362) always
resolves to the latest archived version.
