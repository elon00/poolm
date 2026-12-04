import LeanVerify.Transitions
namespace LeanVerify
def poolmSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= poolmMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
