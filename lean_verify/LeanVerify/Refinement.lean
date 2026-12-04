import LeanVerify.Correctness
namespace LeanVerify
def calorInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (calorMint calorInit 2 (2 * calorUnitCostWei)).isSome = true := by decide
example : calorMint { calorInit with locked := 2 } 1 calorUnitCostWei = none := by decide
example : calorAcceptOwner calorInit 0 = none := by decide
end LeanVerify
