import Postbasis.Policy

theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6
:= by
  -- A successful step must have passed `check`.
  have check_of_success : ∀ (s : State) (a : Action) (f : Facts),
      (step s a f).code = 0 → check s a f = 0 := by
    intro s a f h
    by_cases hc : check s a f = 0
    · exact hc
    · simp [step, hc] at h
  -- One step: the balance drop is exactly the amount counted for a
  -- successful withdrawal (op 1), and zero otherwise.  The guard in
  -- `checkAuthorized` gives `amount ≤ balance`, so the UInt64
  -- subtraction in `commit` never underflows.
  have step_balance : ∀ (s : State) (a : Action) (f : Facts),
      (step s a f).state.balance.toNat +
        (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0)
        = s.balance.toNat := by
    intro s a f
    by_cases hcode : (step s a f).code = 0
    · have hcheck := check_of_success s a f hcode
      by_cases hop : a.op = 1
      · have hle : a.amount ≤ s.balance := by
          by_cases hle : a.amount ≤ s.balance
          · exact hle
          · exfalso
            have hb : (a.amount == 0 || a.amount > s.balance) = true := by
              have hgt : a.amount > s.balance := UInt64.not_le.mp hle
              simp [hgt]
            have hc := hcheck
            simp [check, checkAuthorized, hop, hb] at hc
            split at hc <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> revert hc <;> decide
        have hbal : (step s a f).state.balance = s.balance - a.amount := by
          simp [step, hcheck, commit, hop]
        simp only [hcode, hop, and_self, ↓reduceIte]
        rw [hbal, UInt64.toNat_sub_of_le _ _ hle]
        have hleNat : a.amount.toNat ≤ s.balance.toNat :=
          UInt64.le_iff_toNat_le.mp hle
        omega
      · have hbal : (step s a f).state.balance = s.balance := by
          simp [step, hcheck, commit, hop]
        simp [hbal, hop]
    · have hcheck : check s a f ≠ 0 := by
        intro hc
        apply hcode
        simp [step, hc, commit]
      simp [step, hcheck]
  -- While a recovery is pending, the only successful ops are cancel
  -- (4) and permissionless completion (6): `checkAuthorized` rejects
  -- every other authorized op with code 8, and earlier guards only
  -- produce other nonzero codes.
  have paused : ∀ (t : State) (a : Action) (f : Facts),
      t.pending = 1 → (step t a f).code = 0 → a.op = 4 ∨ a.op = 6 := by
    intro t a f hpend hcode
    by_cases hop6 : a.op = 6
    · exact Or.inr hop6
    by_cases hop4 : a.op = 4
    · exact Or.inl hop4
    exfalso
    have hc := check_of_success t a f hcode
    have hb : (t.pending == 1 && a.op != 4) = true := by simp [hpend, hop4]
    simp [check, checkAuthorized, hb, hop6] at hc
    split at hc <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;> revert hc <;> decide
  -- Trace accounting by induction, generalising the starting state
  -- and the accumulated withdrawn total.
  have trace : ∀ (tr : List (Action × Facts)) (s : State) (n : Nat),
      let r := tr.foldl (fun (acc : State × Nat) af =>
        let res := step acc.1 af.1 af.2
        (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, n)
      r.1.balance.toNat + r.2 = s.balance.toNat + n := by
    intro tr
    induction tr with
    | nil =>
        intro s n
        simp
    | cons af tr ih =>
        intro s n
        simp only [List.foldl_cons]
        have ih' := ih (step s af.1 af.2).state
          (n + (if (step s af.1 af.2).code = 0 ∧ af.1.op = 1
            then af.1.amount.toNat else 0))
        have hstep := step_balance s af.1 af.2
        dsimp only at ih' ⊢
        omega
  refine ⟨?_, paused⟩
  have h := trace tr s 0
  simpa using h
