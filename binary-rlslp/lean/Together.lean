import Main
import Approximation
import Witness

namespace BinaryHardness

/-- Formal reduction and certificate results supporting Theorem 1.1.
The complexity classifications use the polynomial-time arguments and
external Vertex Cover hardness results in the paper. -/
structure Theorem11Results : Prop where
  rlslpReduction : type_of% BinaryRLSLP.main_reduction
  oneSidedDecision : type_of% Round23.reduction
  oneSidedApproximation : type_of% @Round23.transfer
  oneSidedCertificates : type_of% Round23.witness

theorem main_result : Theorem11Results :=
  ⟨BinaryRLSLP.main_reduction, Round23.reduction, @Round23.transfer, Round23.witness⟩

end BinaryHardness

#print BinaryHardness.Theorem11Results
#check BinaryHardness.main_result
#print axioms BinaryHardness.main_result
#check BinaryRLSLP.main_reduction
#check Round23.reduction
#check Round23.transfer
#check Round23.witness
#print axioms BinaryRLSLP.main_reduction
#print axioms Round23.reduction
#print axioms Round23.transfer
#print axioms Round23.witness
