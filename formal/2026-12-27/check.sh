#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Supply the absolute paths to Mathlib and its dependencies}"
dir=$(mktemp -d)
printf 'Building in %s\n' "$dir"
unzip -q -j ../../PrimeCube-source-and-checks.zip 'extension/proof/*.lean' -d "$dir"
cp PureChain.lean TwoLayers.lean PrimeLoss.lean PrimeCrossover.lean "$dir/"
cd "$dir"
export LEAN_PATH=".:$LEAN_PATH"
for m in DownsetFactor ARChain FiberSchur NestedFiberEquality ActualFiberStep FiberComparisonStep OrderedFiberCompression ARFullChain FiniteAR ARFactor FiberEntropy GridEntropy ActualGridDownset ProjectionFormula GridCompressionCombinatorial ARCompressionActual FiniteFiberEnumeration SortedTransverseLabels TailSampleEnumeration ActualRelationCompression ActualRelationDeterminant ProductGridKernel CoordinateCompression FullGridCompression ProductDownsetDeterminant ArbitraryGCDEntry PrimeExponentEmbedding ArithmeticCompression DownsetExtentBounds ActiveCoordinateRestriction PrimeRankOrdering ProductRelabel PrimeRemapDownset FirstPrimeArithmetic FinitePrimeMinimum DiscreteSlope PrimeAsymptoticConstants ConstantSmallS CriticalConstantSummable ProjectionBipartiteBound WeightedChainBound ChainProjectionCertificate
do
  lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
for m in PureChain TwoLayers PrimeLoss PrimeCrossover
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v PrimeCrossover
