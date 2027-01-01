import Collatz.Community.Ledger.EndpointProductCore

-- Three terminal traces merge in 14 steps (concrete core).
-- Own shortcut step; StepOnS / sparse-buyer identification
-- is an explicit caller hypothesis, NOT claimed. Both open
-- steps remain open. Collatz not proved.

namespace CollatzConjecture.ThreeTraceMergeCore

/-- Shortcut Collatz step. -/
def T (x : ℕ) : ℕ := if Even x then x / 2 else (3 * x + 1) / 2

theorem T_even {a b t : ℕ} (ha : Even a) (hb : Even b) :
    T (a + b * t) = a / 2 + (b / 2) * t := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  have hev : Even ((a' + a') + (b' + b') * t) := by
    refine ⟨a' + b' * t, ?_⟩
    ring
  have hdiv : ((a' + a') + (b' + b') * t) / 2 = a' + b' * t := by
    have h : (b' + b') * t = b' * t + b' * t := by ring
    rw [h]; omega
  have h1 : (a' + a') / 2 = a' := by omega
  have h2 : (b' + b') / 2 = b' := by omega
  simp only [T, if_pos hev, hdiv, h1, h2]

theorem T_odd {a b t : ℕ} (ha : ¬ Even a) (hb : Even b) :
    T (a + b * t) = (3 * a + 1) / 2 + (3 * b / 2) * t := by
  obtain ⟨b', rfl⟩ := hb
  have hodd : ¬ Even (a + (b' + b') * t) := by
    rw [Nat.even_add]
    simp [ha]
  have hdiv : (3 * (a + (b' + b') * t) + 1) / 2 =
      (3 * a + 1) / 2 + (3 * b') * t := by
    have hnum : 3 * (a + (b' + b') * t) + 1 =
        (3 * a + 1) + 2 * ((3 * b') * t) := by ring
    rw [hnum, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  have h2 : 3 * (b' + b') / 2 = 3 * b' := by omega
  simp only [T, if_neg hodd, hdiv, h2]

theorem trace_Z (t : ℕ) : T^[14] (10416 + 16384 * t) = 155 + 243 * t := by
  have step : ∀ n v, T^[n+1] v = T^[n] (T v) := fun n v => Function.iterate_succ_apply T n v
  have h0 : T (10416 + 16384 * t) = 5208 + 8192 * t := by
    have := T_even (a := 10416) (b := 16384) (t := t) (by decide) (by decide)
    simpa using this
  have h1 : T (5208 + 8192 * t) = 2604 + 4096 * t := by
    have := T_even (a := 5208) (b := 8192) (t := t) (by decide) (by decide)
    simpa using this
  have h2 : T (2604 + 4096 * t) = 1302 + 2048 * t := by
    have := T_even (a := 2604) (b := 4096) (t := t) (by decide) (by decide)
    simpa using this
  have h3 : T (1302 + 2048 * t) = 651 + 1024 * t := by
    have := T_even (a := 1302) (b := 2048) (t := t) (by decide) (by decide)
    simpa using this
  have h4 : T (651 + 1024 * t) = 977 + 1536 * t := by
    have := T_odd (a := 651) (b := 1024) (t := t) (by decide) (by decide)
    simpa using this
  have h5 : T (977 + 1536 * t) = 1466 + 2304 * t := by
    have := T_odd (a := 977) (b := 1536) (t := t) (by decide) (by decide)
    simpa using this
  have h6 : T (1466 + 2304 * t) = 733 + 1152 * t := by
    have := T_even (a := 1466) (b := 2304) (t := t) (by decide) (by decide)
    simpa using this
  have h7 : T (733 + 1152 * t) = 1100 + 1728 * t := by
    have := T_odd (a := 733) (b := 1152) (t := t) (by decide) (by decide)
    simpa using this
  have h8 : T (1100 + 1728 * t) = 550 + 864 * t := by
    have := T_even (a := 1100) (b := 1728) (t := t) (by decide) (by decide)
    simpa using this
  have h9 : T (550 + 864 * t) = 275 + 432 * t := by
    have := T_even (a := 550) (b := 864) (t := t) (by decide) (by decide)
    simpa using this
  have h10 : T (275 + 432 * t) = 413 + 648 * t := by
    have := T_odd (a := 275) (b := 432) (t := t) (by decide) (by decide)
    simpa using this
  have h11 : T (413 + 648 * t) = 620 + 972 * t := by
    have := T_odd (a := 413) (b := 648) (t := t) (by decide) (by decide)
    simpa using this
  have h12 : T (620 + 972 * t) = 310 + 486 * t := by
    have := T_even (a := 620) (b := 972) (t := t) (by decide) (by decide)
    simpa using this
  have h13 : T (310 + 486 * t) = 155 + 243 * t := by
    have := T_even (a := 310) (b := 486) (t := t) (by decide) (by decide)
    simpa using this
  rw [show (14:ℕ) = 13+1 from rfl, step, h0]
  rw [show (13:ℕ) = 12+1 from rfl, step, h1]
  rw [show (12:ℕ) = 11+1 from rfl, step, h2]
  rw [show (11:ℕ) = 10+1 from rfl, step, h3]
  rw [show (10:ℕ) = 9+1 from rfl, step, h4]
  rw [show (9:ℕ) = 8+1 from rfl, step, h5]
  rw [show (8:ℕ) = 7+1 from rfl, step, h6]
  rw [show (7:ℕ) = 6+1 from rfl, step, h7]
  rw [show (6:ℕ) = 5+1 from rfl, step, h8]
  rw [show (5:ℕ) = 4+1 from rfl, step, h9]
  rw [show (4:ℕ) = 3+1 from rfl, step, h10]
  rw [show (3:ℕ) = 2+1 from rfl, step, h11]
  rw [show (2:ℕ) = 1+1 from rfl, step, h12]
  rw [show (1:ℕ) = 0+1 from rfl, step, h13]
  rfl

theorem trace_X (t : ℕ) : T^[14] (843776 + 1327104 * t) = 155 + 243 * t := by
  have step : ∀ n v, T^[n+1] v = T^[n] (T v) := fun n v => Function.iterate_succ_apply T n v
  have h0 : T (843776 + 1327104 * t) = 421888 + 663552 * t := by
    have := T_even (a := 843776) (b := 1327104) (t := t) (by decide) (by decide)
    simpa using this
  have h1 : T (421888 + 663552 * t) = 210944 + 331776 * t := by
    have := T_even (a := 421888) (b := 663552) (t := t) (by decide) (by decide)
    simpa using this
  have h2 : T (210944 + 331776 * t) = 105472 + 165888 * t := by
    have := T_even (a := 210944) (b := 331776) (t := t) (by decide) (by decide)
    simpa using this
  have h3 : T (105472 + 165888 * t) = 52736 + 82944 * t := by
    have := T_even (a := 105472) (b := 165888) (t := t) (by decide) (by decide)
    simpa using this
  have h4 : T (52736 + 82944 * t) = 26368 + 41472 * t := by
    have := T_even (a := 52736) (b := 82944) (t := t) (by decide) (by decide)
    simpa using this
  have h5 : T (26368 + 41472 * t) = 13184 + 20736 * t := by
    have := T_even (a := 26368) (b := 41472) (t := t) (by decide) (by decide)
    simpa using this
  have h6 : T (13184 + 20736 * t) = 6592 + 10368 * t := by
    have := T_even (a := 13184) (b := 20736) (t := t) (by decide) (by decide)
    simpa using this
  have h7 : T (6592 + 10368 * t) = 3296 + 5184 * t := by
    have := T_even (a := 6592) (b := 10368) (t := t) (by decide) (by decide)
    simpa using this
  have h8 : T (3296 + 5184 * t) = 1648 + 2592 * t := by
    have := T_even (a := 3296) (b := 5184) (t := t) (by decide) (by decide)
    simpa using this
  have h9 : T (1648 + 2592 * t) = 824 + 1296 * t := by
    have := T_even (a := 1648) (b := 2592) (t := t) (by decide) (by decide)
    simpa using this
  have h10 : T (824 + 1296 * t) = 412 + 648 * t := by
    have := T_even (a := 824) (b := 1296) (t := t) (by decide) (by decide)
    simpa using this
  have h11 : T (412 + 648 * t) = 206 + 324 * t := by
    have := T_even (a := 412) (b := 648) (t := t) (by decide) (by decide)
    simpa using this
  have h12 : T (206 + 324 * t) = 103 + 162 * t := by
    have := T_even (a := 206) (b := 324) (t := t) (by decide) (by decide)
    simpa using this
  have h13 : T (103 + 162 * t) = 155 + 243 * t := by
    have := T_odd (a := 103) (b := 162) (t := t) (by decide) (by decide)
    simpa using this
  rw [show (14:ℕ) = 13+1 from rfl, step, h0]
  rw [show (13:ℕ) = 12+1 from rfl, step, h1]
  rw [show (12:ℕ) = 11+1 from rfl, step, h2]
  rw [show (11:ℕ) = 10+1 from rfl, step, h3]
  rw [show (10:ℕ) = 9+1 from rfl, step, h4]
  rw [show (9:ℕ) = 8+1 from rfl, step, h5]
  rw [show (8:ℕ) = 7+1 from rfl, step, h6]
  rw [show (7:ℕ) = 6+1 from rfl, step, h7]
  rw [show (6:ℕ) = 5+1 from rfl, step, h8]
  rw [show (5:ℕ) = 4+1 from rfl, step, h9]
  rw [show (4:ℕ) = 3+1 from rfl, step, h10]
  rw [show (3:ℕ) = 2+1 from rfl, step, h11]
  rw [show (2:ℕ) = 1+1 from rfl, step, h12]
  rw [show (1:ℕ) = 0+1 from rfl, step, h13]
  rfl

theorem trace_Y (t : ℕ) : T^[14] (281258 + 442368 * t) = 155 + 243 * t := by
  have step : ∀ n v, T^[n+1] v = T^[n] (T v) := fun n v => Function.iterate_succ_apply T n v
  have h0 : T (281258 + 442368 * t) = 140629 + 221184 * t := by
    have := T_even (a := 281258) (b := 442368) (t := t) (by decide) (by decide)
    simpa using this
  have h1 : T (140629 + 221184 * t) = 210944 + 331776 * t := by
    have := T_odd (a := 140629) (b := 221184) (t := t) (by decide) (by decide)
    simpa using this
  have h2 : T (210944 + 331776 * t) = 105472 + 165888 * t := by
    have := T_even (a := 210944) (b := 331776) (t := t) (by decide) (by decide)
    simpa using this
  have h3 : T (105472 + 165888 * t) = 52736 + 82944 * t := by
    have := T_even (a := 105472) (b := 165888) (t := t) (by decide) (by decide)
    simpa using this
  have h4 : T (52736 + 82944 * t) = 26368 + 41472 * t := by
    have := T_even (a := 52736) (b := 82944) (t := t) (by decide) (by decide)
    simpa using this
  have h5 : T (26368 + 41472 * t) = 13184 + 20736 * t := by
    have := T_even (a := 26368) (b := 41472) (t := t) (by decide) (by decide)
    simpa using this
  have h6 : T (13184 + 20736 * t) = 6592 + 10368 * t := by
    have := T_even (a := 13184) (b := 20736) (t := t) (by decide) (by decide)
    simpa using this
  have h7 : T (6592 + 10368 * t) = 3296 + 5184 * t := by
    have := T_even (a := 6592) (b := 10368) (t := t) (by decide) (by decide)
    simpa using this
  have h8 : T (3296 + 5184 * t) = 1648 + 2592 * t := by
    have := T_even (a := 3296) (b := 5184) (t := t) (by decide) (by decide)
    simpa using this
  have h9 : T (1648 + 2592 * t) = 824 + 1296 * t := by
    have := T_even (a := 1648) (b := 2592) (t := t) (by decide) (by decide)
    simpa using this
  have h10 : T (824 + 1296 * t) = 412 + 648 * t := by
    have := T_even (a := 824) (b := 1296) (t := t) (by decide) (by decide)
    simpa using this
  have h11 : T (412 + 648 * t) = 206 + 324 * t := by
    have := T_even (a := 412) (b := 648) (t := t) (by decide) (by decide)
    simpa using this
  have h12 : T (206 + 324 * t) = 103 + 162 * t := by
    have := T_even (a := 206) (b := 324) (t := t) (by decide) (by decide)
    simpa using this
  have h13 : T (103 + 162 * t) = 155 + 243 * t := by
    have := T_odd (a := 103) (b := 162) (t := t) (by decide) (by decide)
    simpa using this
  rw [show (14:ℕ) = 13+1 from rfl, step, h0]
  rw [show (13:ℕ) = 12+1 from rfl, step, h1]
  rw [show (12:ℕ) = 11+1 from rfl, step, h2]
  rw [show (11:ℕ) = 10+1 from rfl, step, h3]
  rw [show (10:ℕ) = 9+1 from rfl, step, h4]
  rw [show (9:ℕ) = 8+1 from rfl, step, h5]
  rw [show (8:ℕ) = 7+1 from rfl, step, h6]
  rw [show (7:ℕ) = 6+1 from rfl, step, h7]
  rw [show (6:ℕ) = 5+1 from rfl, step, h8]
  rw [show (5:ℕ) = 4+1 from rfl, step, h9]
  rw [show (4:ℕ) = 3+1 from rfl, step, h10]
  rw [show (3:ℕ) = 2+1 from rfl, step, h11]
  rw [show (2:ℕ) = 1+1 from rfl, step, h12]
  rw [show (1:ℕ) = 0+1 from rfl, step, h13]
  rfl

theorem three_traces_merge (t : ℕ) :
    T^[14] (81 * (10416 + 16384 * t) + 80) = 155 + 243 * t ∧
    T^[14] (27 * (10416 + 16384 * t) + 26) = 155 + 243 * t ∧
    T^[14] (10416 + 16384 * t) = 155 + 243 * t := by
  refine ⟨?_, ?_, trace_Z t⟩
  · have h := trace_X t
    convert h using 2 <;> ring
  · have h := trace_Y t
    convert h using 2 <;> ring

end CollatzConjecture.ThreeTraceMergeCore
