import LeanVerify.Invariants
namespace LeanVerify
theorem calor_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : calorMint st amt val = none := by
  simp [calorMint, hLock]

theorem calor_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * calorUnitCostWei) : calorMint st amt val = none := by
  unfold calorMint
  simp [Nat.not_le_of_lt hUnder]

theorem calor_zero_owner_rejected (st : ContractState) :
    calorAcceptOwner st 0 = none := by
  simp [calorAcceptOwner]
end LeanVerify
