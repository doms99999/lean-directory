import LeanMultisig.Model.StateMachine

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  -- A single use never moves `lastReset` backwards: a period reset
  -- strictly increases it, and otherwise it is unchanged.
  have step_ge : ∀ (s s' : SpendingLimit) (a now : Nat),
      spendingLimitUse s a now = .ok s' → s.lastReset ≤ s'.lastReset := by
    intro s s' a now hs
    unfold spendingLimitUse at hs
    dsimp only at hs
    split at hs
    · split at hs
      · cases hs
      · cases hs
        simp only
        omega
    · split at hs
      · cases hs
      · cases hs
        simp only
        omega
  -- If a single use leaves `lastReset` unchanged, no reset happened,
  -- so the amount used comes straight out of `remainingAmount`.
  have step_eq : ∀ (s s' : SpendingLimit) (a now : Nat),
      spendingLimitUse s a now = .ok s' → s'.lastReset = s.lastReset →
      s'.remainingAmount + a = s.remainingAmount := by
    intro s s' a now hs heq
    unfold spendingLimitUse at hs
    dsimp only at hs
    split at hs
    · rename_i hcond
      have hc : s.periodSeconds > 0 ∧ now > s.lastReset ∧
          now - s.lastReset > s.periodSeconds := by
        simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hcond
      split at hs
      · cases hs
      · cases hs
        simp only at heq
        have hper : 0 < (now - s.lastReset) / s.periodSeconds :=
          Nat.div_pos (by omega) hc.1
        have hprod : 0 < (now - s.lastReset) / s.periodSeconds * s.periodSeconds :=
          Nat.mul_pos hper hc.1
        omega
    · split at hs
      · cases hs
      · rename_i hle
        cases hs
        simp only
        omega
  -- Hence `lastReset` is monotone along any sequence of uses.
  have fold_ge : ∀ (us : List (Nat × Nat)) (s s' : SpendingLimit),
      us.foldlM (fun s u => spendingLimitUse s u.1 u.2) s = .ok s' →
      s.lastReset ≤ s'.lastReset := by
    intro us
    induction us with
    | nil =>
        intro s s' hs
        simp only [List.foldlM, pure, Except.pure] at hs
        cases hs
        exact Nat.le_refl _
    | cons u us ih =>
        intro s s' hs
        simp only [List.foldlM] at hs
        cases hstep : spendingLimitUse s u.1 u.2 with
        | error e =>
            rw [hstep] at hs
            cases hs
        | ok s₁ =>
            rw [hstep] at hs
            dsimp only [bind, Except.bind] at hs
            have h1 := step_ge s s₁ u.1 u.2 hstep
            have h2 := ih s₁ s' hs
            omega
  -- If the whole sequence leaves `lastReset` unchanged, monotonicity
  -- forces every step to be reset-free, so the total used is exactly
  -- the drop in `remainingAmount`.
  have fold_eq : ∀ (us : List (Nat × Nat)) (s s' : SpendingLimit),
      us.foldlM (fun s u => spendingLimitUse s u.1 u.2) s = .ok s' →
      s'.lastReset = s.lastReset →
      s'.remainingAmount + (us.map Prod.fst).sum = s.remainingAmount := by
    intro us
    induction us with
    | nil =>
        intro s s' hs _
        simp only [List.foldlM, pure, Except.pure] at hs
        cases hs
        simp
    | cons u us ih =>
        intro s s' hs heq
        simp only [List.foldlM] at hs
        cases hstep : spendingLimitUse s u.1 u.2 with
        | error e =>
            rw [hstep] at hs
            cases hs
        | ok s₁ =>
            rw [hstep] at hs
            dsimp only [bind, Except.bind] at hs
            have hge1 := step_ge s s₁ u.1 u.2 hstep
            have hge2 := fold_ge us s₁ s' hs
            have h1eq : s₁.lastReset = s.lastReset := by omega
            have hstep_eq := step_eq s s₁ u.1 u.2 hstep h1eq
            have hrest_eq : s'.lastReset = s₁.lastReset := by omega
            have ih' := ih s₁ s' hs hrest_eq
            simp only [List.map_cons, List.sum_cons]
            omega
  have htotal := fold_eq uses sl sl' h hsame
  omega
