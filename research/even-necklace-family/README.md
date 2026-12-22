# Entropy of the even-necklace auxiliary family

For all admissible weights and every even necklace size in the source, Lean verifies that the four-variable law extends the prescribed two-variable law. It computes the entropies of $A$, $B$, $AB$, $ABC$, $ABD$ and $CD$. Lean also checks the offset collisions for the two types of mixed projection. The theorem `NecklaceFamily.family_objective_of_mixed_entropies` reduces the Ingleton formula to the sum of the four remaining mixed entropies.

The missing step is to turn the collision classification into the entropy identities for $AC$, $BD$, $AD$ and $BC$. The first pair of projections uses a repeated index zero and pairs beginning at odd indices. The second pair uses pairs beginning at even indices. A final unmatched option contributes its own mass. For example, at $k=2$, the even-index pair is $(0,1)$. In the other type, index zero combines with itself and index one remains unmatched. The proof still needs to count each resulting fibre in the full joint law, including the multiplicities across the conditioning coordinate.

Laszlo Csirmaz and Elod P. Csirmaz give the family and entropy formulas in Sections 8.1 and 8.2. `BaseEntropy.lean` adapts the accepted companion Lean proof for the base necklace law. [Original edition](https://arxiv.org/pdf/2612.04559v2) · [Companion proof](https://github.com/lean4human/L4H-20261222-190447-7F56-EvenNecklaceDistributionEntropies/pull/2)

## Reproduce the Lean check

From the repository root, use the Lean toolchain and Mathlib revision pinned in `lean/environment`.

```sh
set -eu
repo=$(pwd -P)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
git show 85a3335916f53289c1781808e5567d3bfbad9236:lean/targets/proposition/Target.lean > "$scratch/Target.lean"
printf '%s  %s\n' 6767a5027dd4c88193b5225a752fc84078c6fbdbb82a31283249505a10651e38 "$scratch/Target.lean" | shasum -a 256 -c
cp "$repo"/research/even-necklace-family/*.lean "$scratch/"
cd "$repo/lean/environment"
lake exe cache get
lake env sh -eu -c '
  cd "$1"
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  for module in Target FamilyMarginal FamilyOffsets FamilyEntropyAlgebra BaseEntropy PushforwardEntropy SampleAtoms FineEntropy; do
    lean -t0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
  lean -t0 -DwarningAsError=true Axioms.lean
' sh "$scratch"
```

The axiom report lists `propext`, `Classical.choice` and `Quot.sound` for all nine audited declarations.
