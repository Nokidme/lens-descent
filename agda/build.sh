#!/usr/bin/env bash
# Checks every module in its own Agda process, in dependency order, then All.agda.
# Checking module by module keeps peak memory near 1.2 GB; a single `agda All.agda`
# from a clean state needs considerably more.
# Extra flags for agda can be passed in AGDA_FLAGS, for example
#   AGDA_FLAGS="--library-file=/path/to/libraries" ./build.sh
cd "$(dirname "$0")"
mods="MonoidalCoherence DaggerMonoidal SplitUnitComonadicity SectionRetraction SplitComposition LinearCostate Statement LensAction Subsystem LinearOptic OpticComplement ComplementUnique OpticComposition DaggerOptic DaggerComposition Families LensModality Projection ContextComposition ClassicalStructure PointerBasis PointerCoordinates LensPossibility OpticModality Diagrams ShapeView ShapeViewDual RelativeLensModality DiagramLens Fam FamClosed RelativeFamilies All"
T=$SECONDS
for m in $mods; do
  S=$SECONDS
  log="${TMPDIR:-/tmp}/lens-descent-$m.log"
  agda ${AGDA_FLAGS:-} "$m.agda" > "$log" 2>&1
  rc=$?
  echo "$m exit=$rc seconds=$((SECONDS-S))"
  if [ $rc -ne 0 ]; then tail -20 "$log"; echo "BUILD FAILED at $m"; exit $rc; fi
done
echo "BUILD OK modules=$(echo $mods | wc -w) seconds=$((SECONDS-T))"
