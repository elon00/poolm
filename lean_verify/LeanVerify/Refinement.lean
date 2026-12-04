import LeanVerify.Correctness
namespace LeanVerify
def poolmInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (poolmMint poolmInit 2 (2 * poolmUnitCostWei)).isSome = true := by decide
example : poolmMint { poolmInit with locked := 2 } 1 poolmUnitCostWei = none := by decide
example : poolmAcceptOwner poolmInit 0 = none := by decide
end LeanVerify
