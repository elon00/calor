import LeanVerify.Security
namespace LeanVerify
theorem calor_mint_preserves_cap (st st' : ContractState) (amt val : Nat)
    (hOk : calorMint st amt val = some st') :
    st'.totalSupply <= calorMaxCap ∧ st'.totalSupply = st.totalSupply + amt := by
  unfold calorMint at hOk
  repeat (split at hOk; try contradiction)
  rename_i hL hA hV hCap
  injection hOk with hEq
  subst hEq
  dsimp only
  omega

theorem calor_mint_conserves_supply_diff (st st' : ContractState) (amt val : Nat)
    (hInv : st.senderBalance <= st.totalSupply)
    (hOk : calorMint st amt val = some st') :
    st'.senderBalance <= st'.totalSupply := by
  unfold calorMint at hOk
  repeat (split at hOk; try contradiction)
  injection hOk with hEq
  subst hEq
  dsimp only
  omega
end LeanVerify
