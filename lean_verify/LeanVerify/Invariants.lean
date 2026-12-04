import LeanVerify.Transitions
namespace LeanVerify
def calorSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= calorMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
