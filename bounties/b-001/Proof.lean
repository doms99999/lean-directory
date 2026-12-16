import TokenSwap

/-- Like the repo's `ok_facts`, but keeps every extracted fact in context
    (named `hfact`, shadowing) instead of discarding all but the last one. -/
macro "ok_facts_keep_b001" h:ident : tactic => `(tactic| (
  simp only [TokenSwap.bind_eq_ok, TokenSwap.map_eq_ok, TokenSwap.ite_eq_ok,
    TokenSwap.throw_eq_ok, TokenSwap.pure_eq_ok, TokenSwap.require_eq_ok,
    TokenSwap.mul128_eq_ok, TokenSwap.add128_eq_ok, TokenSwap.add64_eq_ok,
    TokenSwap.sub64_eq_ok, TokenSwap.checkedDiv_eq_ok, TokenSwap.toU64_eq_ok,
    TokenSwap.debit_eq_ok, TokenSwap.credit_eq_ok, exists_false, false_and, and_false,
    false_or, or_false, and_assoc, exists_eq_left, exists_and_left, exists_eq_left',
    Prod.exists, Prod.mk.injEq, exists_prop] at $h:ident
  repeat' (first | (obtain ⟨hfact, $h:ident⟩ := ($h:ident : And _ _)) | (obtain ⟨hfact, $h:ident⟩ := ($h:ident : Exists _)) | (rcases ($h:ident : Or _ _) with ($h:ident | $h:ident)))
  all_goals try subst_vars))

private theorem pow_two_nat_b001 (n : Nat) : n ^ 2 = n * n := by
  rw [show (2 : Nat) = 1 + 1 from rfl, Nat.pow_succ, Nat.pow_one]

/-- Deposit factor: minting `L ≤ u·S / X` against reserve `X` gives
    `X·(S+L) ≤ (X+u)·S`. -/
private theorem deposit_factor_b001 (X S u L : Nat) (hX : 0 < X)
    (hL : L ≤ u * S / X) : X * (S + L) ≤ (X + u) * S := by
  have h := (Nat.le_div_iff_mul_le hX).1 hL
  rw [Nat.mul_comm L X, Nat.mul_comm u S] at h
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm u S]
  omega

/-- Withdraw factor: paying out `out = ⌊a·X / S⌋` for burning `a` gives
    `X·(S-a) ≤ (X-out)·S`. -/
private theorem withdraw_factor_b001 (X S a out : Nat)
    (hout : out = a * X / S) : X * (S - a) ≤ (X - out) * S := by
  have h := Nat.div_mul_le_self (a * X) S
  rw [← hout, Nat.mul_comm a X] at h
  rw [Nat.mul_sub, Nat.sub_mul]
  omega

/-- What a successful deposit does to the effective reserves and supply:
    reserves grow by the used amounts, supply grows by the minted amount,
    and the minted amount is bounded by each side's proportional share. -/
private theorem deposit_char_b001 (pool pool' : TokenSwap.Pool)
    (w w' : TokenSwap.Wallet) (amountA amountB minimumLpOut : Nat)
    (hp : pool.Inv)
    (h : TokenSwap.depositLiquidity pool w amountA amountB minimumLpOut
      = .ok (pool', w')) :
    ∃ uA uB L,
      L ≤ uA * (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY) / pool.effectiveA ∧
      L ≤ uB * (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY) / pool.effectiveB ∧
      pool'.effectiveA = pool.effectiveA + uA ∧
      pool'.effectiveB = pool.effectiveB + uB ∧
      pool'.lpSupply = pool.lpSupply + L := by
  have oA := hp.owedA_le
  have oB := hp.owedB_le
  unfold TokenSwap.depositLiquidity TokenSwap.depositAndMint at h
  ok_facts_keep_b001 h
  · simp only [TokenSwap.Pool.effectiveA, TokenSwap.Pool.effectiveB]
    try dsimp only
    refine ⟨amountA,
        amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA),
        min (amountA * (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY)
            / (pool.vaultA - pool.owedA))
          (amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA)
            * (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY)
            / (pool.vaultB - pool.owedB)),
        ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | exact Nat.min_le_left _ _
      | exact Nat.min_le_right _ _
      | rw [Nat.add_comm pool.vaultA, Nat.add_sub_assoc oA, Nat.add_comm]
      | rw [Nat.add_comm pool.vaultB, Nat.add_sub_assoc oB, Nat.add_comm]
      | rfl
  · simp only [TokenSwap.Pool.effectiveA, TokenSwap.Pool.effectiveB]
    try dsimp only
    refine ⟨amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB),
        amountB,
        min (amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB)
            * (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY)
            / (pool.vaultA - pool.owedA))
          (amountB * (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY)
            / (pool.vaultB - pool.owedB)),
        ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | exact Nat.min_le_left _ _
      | exact Nat.min_le_right _ _
      | rw [Nat.add_comm pool.vaultA, Nat.add_sub_assoc oA, Nat.add_comm]
      | rw [Nat.add_comm pool.vaultB, Nat.add_sub_assoc oB, Nat.add_comm]
      | rfl

/-- What a successful withdrawal does: each reserve drops by its
    proportional share `⌊a·reserve / S⌋`, supply drops by the burned `a`. -/
private theorem withdraw_char_b001 (pool pool' : TokenSwap.Pool)
    (w w' : TokenSwap.Wallet) (amount minimumAOut minimumBOut : Nat)
    (h : TokenSwap.withdrawLiquidity pool w amount minimumAOut minimumBOut
      = .ok (pool', w')) :
    ∃ outA outB a,
      outA = a * pool.effectiveA / (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY) ∧
      outB = a * pool.effectiveB / (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY) ∧
      pool'.effectiveA = pool.effectiveA - outA ∧
      pool'.effectiveB = pool.effectiveB - outB ∧
      pool'.lpSupply = pool.lpSupply - a ∧
      a ≤ pool.lpSupply := by
  unfold TokenSwap.withdrawLiquidity at h
  ok_facts_keep_b001 h
  simp only [TokenSwap.Pool.effectiveA, TokenSwap.Pool.effectiveB]
  try dsimp only
  refine ⟨amount * (pool.vaultA - pool.owedA)
        / (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY),
      amount * (pool.vaultB - pool.owedB)
        / (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY),
      amount, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rw [Nat.sub_right_comm]
  · rw [Nat.sub_right_comm]
  · rfl
  · assumption

/-- What a successful swap does: supply is unchanged and the handler's own
    invariant check gives `effectiveA · effectiveB` nondecreasing. -/
private theorem swap_char_b001 (config : TokenSwap.Config)
    (pool pool' : TokenSwap.Pool) (w w' : TokenSwap.Wallet)
    (inputIsA : Bool) (input minimumOutput : Nat)
    (h : TokenSwap.swapTokens config pool w inputIsA input minimumOutput
      = .ok (pool', w')) :
    pool.effectiveA * pool.effectiveB ≤ pool'.effectiveA * pool'.effectiveB ∧
      pool'.lpSupply = pool.lpSupply := by
  unfold TokenSwap.swapTokens TokenSwap.feeSplit TokenSwap.swapOutput at h
  cases inputIsA <;>
    simp only [Bool.false_eq_true, false_and, true_and, not_false_eq_true,
      not_true_eq_false, ↓reduceIte] at h <;>
    ok_facts_keep_b001 h
  all_goals
    constructor
    · simp only [TokenSwap.Pool.effectiveA, TokenSwap.Pool.effectiveB]
      try dsimp only
      assumption
    · rfl

/-- What a successful fee claim does: effective reserves and supply are
    unchanged (vault and owed drop by the same amount). -/
private theorem claim_char_b001 (pool pool' : TokenSwap.Pool)
    (w w' : TokenSwap.Wallet)
    (h : TokenSwap.claimAdminFees pool w = .ok (pool', w')) :
    pool'.effectiveA = pool.effectiveA ∧
      pool'.effectiveB = pool.effectiveB ∧
      pool'.lpSupply = pool.lpSupply := by
  unfold TokenSwap.claimAdminFees at h
  ok_facts_keep_b001 h
  all_goals
    refine ⟨?_, ?_, ?_⟩ <;>
      (try simp only [TokenSwap.Pool.effectiveA, TokenSwap.Pool.effectiveB]) <;>
      (try dsimp only) <;>
      omega

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have eA := hp.effectiveA_pos
  have eB := hp.effectiveB_pos
  cases hs with
  | deposit w w' amountA amountB minimumLpOut h =>
    obtain ⟨uA, uB, L, hL1, hL2, heA, heB, hlp⟩ :=
      deposit_char_b001 pool pool' w w' amountA amountB minimumLpOut hp h
    rw [hlp, heA, heB,
      show pool.lpSupply + L + TokenSwap.MINIMUM_LIQUIDITY
        = (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY) + L by omega]
    calc pool.effectiveA * pool.effectiveB
          * ((pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY) + L) ^ 2
        = (pool.effectiveA * ((pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY) + L))
          * (pool.effectiveB * ((pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY) + L)) := by
          rw [pow_two_nat_b001]; ac_rfl
      _ ≤ ((pool.effectiveA + uA) * (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY))
          * ((pool.effectiveB + uB) * (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY)) :=
          Nat.mul_le_mul
            (deposit_factor_b001 pool.effectiveA
              (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY) uA L eA hL1)
            (deposit_factor_b001 pool.effectiveB
              (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY) uB L eB hL2)
      _ = (pool.effectiveA + uA) * (pool.effectiveB + uB)
          * (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY) ^ 2 := by
          rw [pow_two_nat_b001]; ac_rfl
  | withdraw w w' amount minimumAOut minimumBOut h =>
    obtain ⟨outA, outB, a, houtA, houtB, heA, heB, hlp, ha⟩ :=
      withdraw_char_b001 pool pool' w w' amount minimumAOut minimumBOut h
    rw [hlp, heA, heB,
      show pool.lpSupply - a + TokenSwap.MINIMUM_LIQUIDITY
        = (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY) - a by
          unfold TokenSwap.MINIMUM_LIQUIDITY; omega]
    calc pool.effectiveA * pool.effectiveB
          * ((pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY) - a) ^ 2
        = (pool.effectiveA * ((pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY) - a))
          * (pool.effectiveB * ((pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY) - a)) := by
          rw [pow_two_nat_b001]; ac_rfl
      _ ≤ ((pool.effectiveA - outA) * (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY))
          * ((pool.effectiveB - outB) * (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY)) :=
          Nat.mul_le_mul
            (withdraw_factor_b001 pool.effectiveA
              (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY) a outA houtA)
            (withdraw_factor_b001 pool.effectiveB
              (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY) a outB houtB)
      _ = (pool.effectiveA - outA) * (pool.effectiveB - outB)
          * (pool.lpSupply + TokenSwap.MINIMUM_LIQUIDITY) ^ 2 := by
          rw [pow_two_nat_b001]; ac_rfl
  | swap w w' inputIsA input minimumOutput h =>
    obtain ⟨hinv, hlp⟩ :=
      swap_char_b001 config pool pool' w w' inputIsA input minimumOutput h
    rw [hlp]
    exact Nat.mul_le_mul_right _ hinv
  | claim w w' h =>
    obtain ⟨heA, heB, hlp⟩ := claim_char_b001 pool pool' w w' h
    rw [heA, heB, hlp]
    exact Nat.le_refl _
