set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 127.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 127, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 127 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 127.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ127

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 127: u = 0 + 127*2 = 254, B = 146386, arrivals 122/122. -/
theorem cell0_arrivals :
    iter 122 146386 = 1 ∧ iter 122 1317473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146386 ↔ P 1317473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 33, value 19808. -/
theorem cell0_meet : iter 33 146386 = iter 33 1317473 := by
  decide +kernel
/-- Cell 1 at j = 127: u = 1 + 127*4 = 509, B = 293266, arrivals 142/112. -/
theorem cell1_arrivals :
    iter 142 293266 = 1 ∧ iter 112 2639393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293266 ↔ P 2639393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 2. -/
theorem cell1_meet : iter 141 293266 = iter 141 2639393 := by
  decide +kernel
/-- Cell 2 at j = 127: u = 7 + 127*8 = 1023, B = 589330, arrivals 51/235. -/
theorem cell2_arrivals :
    iter 51 589330 = 1 ∧ iter 235 5303969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589330 ↔ P 5303969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 234, value 2. -/
theorem cell2_meet : iter 234 589330 = iter 234 5303969 := by
  decide +kernel
/-- Cell 3 at j = 127: u = 11 + 127*16 = 2043, B = 1176850, arrivals 106/144. -/
theorem cell3_arrivals :
    iter 106 1176850 = 1 ∧ iter 144 10591649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1176850 ↔ P 10591649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 1176850 = iter 143 10591649 := by
  decide +kernel
/-- Cell 4 at j = 127: u = 19 + 127*32 = 4083, B = 2351890, arrivals 126/134. -/
theorem cell4_arrivals :
    iter 126 2351890 = 1 ∧ iter 134 21167009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2351890 ↔ P 21167009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 2351890 = iter 133 21167009 := by
  decide +kernel
/-- Cell 5 at j = 127: u = 3 + 127*64 = 8131, B = 4683538, arrivals 103/89. -/
theorem cell5_arrivals :
    iter 103 4683538 = 1 ∧ iter 89 42151841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4683538 ↔ P 42151841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 102, value 2. -/
theorem cell5_meet : iter 102 4683538 = iter 102 42151841 := by
  decide +kernel
/-- Cell 6 at j = 127: u = 99 + 127*128 = 16355, B = 9420562, arrivals 90/101. -/
theorem cell6_arrivals :
    iter 90 9420562 = 1 ∧ iter 101 84785057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9420562 ↔ P 84785057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 9420562 ≠ iter k 84785057 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 127: u = 35 + 127*256 = 32547, B = 18747154, arrivals 72/72. -/
theorem cell7_arrivals :
    iter 72 18747154 = 1 ∧ iter 72 168724385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18747154 ↔ P 168724385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 4222874. -/
theorem cell7_meet : iter 18 18747154 = iter 18 168724385 := by
  decide +kernel
/-- Cell 8 at j = 127: u = 419 + 127*512 = 65443, B = 37695250, arrivals 141/92. -/
theorem cell8_arrivals :
    iter 141 37695250 = 1 ∧ iter 92 339257249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37695250 ↔ P 339257249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 37695250 ≠ iter k 339257249 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 127: u = 675 + 127*1024 = 130723, B = 75296530, arrivals 196/123. -/
theorem cell9_arrivals :
    iter 196 75296530 = 1 ∧ iter 123 677668769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75296530 ↔ P 677668769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 75296530 ≠ iter k 677668769 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 127: u = 163 + 127*2048 = 260259, B = 149909266, arrivals 140/124. -/
theorem cell10_arrivals :
    iter 140 149909266 = 1 ∧ iter 124 1349183393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149909266 ↔ P 1349183393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 149909266 = iter 139 1349183393 := by
  decide +kernel
/-- Cell 11 at j = 127: u = 1187 + 127*4096 = 521379, B = 300314386, arrivals 79/122. -/
theorem cell11_arrivals :
    iter 79 300314386 = 1 ∧ iter 122 2702829473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300314386 ↔ P 2702829473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 300314386 ≠ iter k 2702829473 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 127: u = 7331 + 127*8192 = 1047715, B = 603483922, arrivals 96/199. -/
theorem cell12_arrivals :
    iter 96 603483922 = 1 ∧ iter 199 5431355297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603483922 ↔ P 5431355297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 603483922 ≠ iter k 5431355297 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 127: u = 3235 + 127*16384 = 2084003, B = 1200385810, arrivals 211/143. -/
theorem cell13_arrivals :
    iter 211 1200385810 = 1 ∧ iter 143 10803472289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1200385810 ↔ P 10803472289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 210, value 2. -/
theorem cell13_meet : iter 210 1200385810 = iter 210 10803472289 := by
  decide +kernel
/-- Cell 14 at j = 127: u = 11427 + 127*32768 = 4172963, B = 2403626770, arrivals 82/182. -/
theorem cell14_arrivals :
    iter 82 2403626770 = 1 ∧ iter 182 21632640929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2403626770 ↔ P 21632640929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 2403626770 = iter 181 21632640929 := by
  decide +kernel
/-- Cell 16 at j = 127: u = 27811 + 127*131072 = 16673955, B = 9604198162, arrivals 114/130. -/
theorem cell16_arrivals :
    iter 114 9604198162 = 1 ∧ iter 130 86437783457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9604198162 ↔ P 86437783457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 129, value 2. -/
theorem cell16_meet : iter 129 9604198162 = iter 129 86437783457 := by
  decide +kernel
/-- Cell 17 at j = 127: u = 224419 + 127*262144 = 33516707, B = 19305623314, arrivals 166/269. -/
theorem cell17_arrivals :
    iter 166 19305623314 = 1 ∧ iter 269 173750609825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19305623314 ↔ P 173750609825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 19305623314 ≠ iter k 173750609825 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 127: u = 93347 + 127*524288 = 66677923, B = 38406483730, arrivals 102/178. -/
theorem cell18_arrivals :
    iter 102 38406483730 = 1 ∧ iter 178 345658353569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38406483730 ↔ P 345658353569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 177, value 2. -/
theorem cell18_meet : iter 177 38406483730 = iter 177 345658353569 := by
  decide +kernel
/-- Cell 28 at j = 127: u = 409824419 + 127*452984832 = 57938898083, B = 33372805295890, arrivals 164/164. -/
theorem cell28_arrivals :
    iter 164 33372805295890 = 1 ∧ iter 164 300355247663009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33372805295890 ↔ P 300355247663009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 90, value 26547788. -/
theorem cell28_meet : iter 90 33372805295890 = iter 90 300355247663009 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 127: [6, 8, 9, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9420562 ≠ iter k 84785057 ∧
    iter k 37695250 ≠ iter k 339257249 ∧
    iter k 75296530 ≠ iter k 677668769 ∧
    iter k 300314386 ≠ iter k 2702829473 ∧
    iter k 603483922 ≠ iter k 5431355297 ∧
    iter k 19305623314 ≠ iter k 173750609825 :=
  ⟨cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ127
