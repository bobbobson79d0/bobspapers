import Order
import Seam
import LongGap
import Paths
import Charge
import Cost
import Exposure

namespace CollageInternality

/-- Formal results supporting the paper's main claims.
The search exclusions apply to grammar histories through the written
search reduction. The path, slot, and conversion bounds retain their
stated premises. -/
structure MainResults : Prop where
  orderedSampleRouting : type_of% @Round28.mapped
  orderedSampleCut : type_of% @Round28.cut
  orderedSampleRoot : type_of% @Round28.root
  directSumReachability : type_of% @Round28.Seam.structural
  directSumAccounting : type_of% Round28.Seam.projectedSize
  factorSearchExclusion : type_of% Round28.LongGap.noFive
  structuralSearchExclusion : type_of% Round28.LongGap.noSix
  binaryGeneralLowerBound : type_of% @Paths36.unrestricted
  binaryFactorLowerBound : type_of% @Charge36.bill
  binaryOneSidedLowerBound : type_of% @Paths36.suffixExact
  conversionReachability : type_of% @Round31.Exposure.internal
  conversionAccounting : type_of% @Round31.Cost.factor

theorem main_result : MainResults where
  orderedSampleRouting := @Round28.mapped
  orderedSampleCut := @Round28.cut
  orderedSampleRoot := @Round28.root
  directSumReachability := @Round28.Seam.structural
  directSumAccounting := Round28.Seam.projectedSize
  factorSearchExclusion := Round28.LongGap.noFive
  structuralSearchExclusion := Round28.LongGap.noSix
  binaryGeneralLowerBound := @Paths36.unrestricted
  binaryFactorLowerBound := @Charge36.bill
  binaryOneSidedLowerBound := @Paths36.suffixExact
  conversionReachability := @Round31.Exposure.internal
  conversionAccounting := @Round31.Cost.factor

end CollageInternality

#print CollageInternality.MainResults
#check CollageInternality.main_result
#print axioms CollageInternality.main_result
