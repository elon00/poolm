import LeanVerify.Invariants
namespace LeanVerify
theorem poolm_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : poolmMint st amt val = none := by
  simp [poolmMint, hLock]

theorem poolm_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * poolmUnitCostWei) : poolmMint st amt val = none := by
  unfold poolmMint
  simp [Nat.not_le_of_lt hUnder]

theorem poolm_zero_owner_rejected (st : ContractState) :
    poolmAcceptOwner st 0 = none := by
  simp [poolmAcceptOwner]
end LeanVerify
