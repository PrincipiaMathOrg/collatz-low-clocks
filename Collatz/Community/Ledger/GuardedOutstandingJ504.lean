set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 504.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 504, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 504 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 504.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ504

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










/-- Cell 0 at j = 504: u = 0 + 504*2 = 1008, B = 580690, arrivals 86/86. -/
theorem cell0_arrivals :
    iter 86 580690 = 1 ∧ iter 86 5226209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580690 ↔ P 5226209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 39, value 33149. -/
theorem cell0_meet : iter 39 580690 = iter 39 5226209 := by
  decide +kernel
/-- Cell 1 at j = 504: u = 1 + 504*4 = 2017, B = 1161874, arrivals 106/87. -/
theorem cell1_arrivals :
    iter 106 1161874 = 1 ∧ iter 87 10456865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1161874 ↔ P 10456865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1161874 ≠ iter k 10456865 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 504: u = 7 + 504*8 = 4039, B = 2326546, arrivals 145/191. -/
theorem cell2_arrivals :
    iter 145 2326546 = 1 ∧ iter 191 20938913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2326546 ↔ P 20938913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 190, value 2. -/
theorem cell2_meet : iter 190 2326546 = iter 190 20938913 := by
  decide +kernel
/-- Cell 3 at j = 504: u = 11 + 504*16 = 8075, B = 4651282, arrivals 135/173. -/
theorem cell3_arrivals :
    iter 135 4651282 = 1 ∧ iter 173 41861537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4651282 ↔ P 41861537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 172, value 2. -/
theorem cell3_meet : iter 172 4651282 = iter 172 41861537 := by
  decide +kernel
/-- Cell 4 at j = 504: u = 19 + 504*32 = 16147, B = 9300754, arrivals 71/71. -/
theorem cell4_arrivals :
    iter 71 9300754 = 1 ∧ iter 71 83706785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9300754 ↔ P 83706785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 34, value 69914. -/
theorem cell4_meet : iter 34 9300754 = iter 34 83706785 := by
  decide +kernel
/-- Cell 5 at j = 504: u = 3 + 504*64 = 32259, B = 18581266, arrivals 129/113. -/
theorem cell5_arrivals :
    iter 129 18581266 = 1 ∧ iter 113 167231393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18581266 ↔ P 167231393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 128, value 2. -/
theorem cell5_meet : iter 128 18581266 = iter 128 167231393 := by
  decide +kernel
/-- Cell 6 at j = 504: u = 99 + 504*128 = 64611, B = 37216018, arrivals 130/149. -/
theorem cell6_arrivals :
    iter 130 37216018 = 1 ∧ iter 149 334944161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37216018 ↔ P 334944161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 37216018 ≠ iter k 334944161 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 504: u = 35 + 504*256 = 129059, B = 74338066, arrivals 112/112. -/
theorem cell7_arrivals :
    iter 112 74338066 = 1 ∧ iter 112 669042593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74338066 ↔ P 669042593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 7442201. -/
theorem cell7_meet : iter 16 74338066 = iter 16 669042593 := by
  decide +kernel
/-- Cell 8 at j = 504: u = 419 + 504*512 = 258467, B = 148877074, arrivals 113/113. -/
theorem cell8_arrivals :
    iter 113 148877074 = 1 ∧ iter 113 1339893665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148877074 ↔ P 1339893665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 11178389. -/
theorem cell8_meet : iter 18 148877074 = iter 18 1339893665 := by
  decide +kernel
/-- Cell 9 at j = 504: u = 675 + 504*1024 = 516771, B = 297660178, arrivals 141/79. -/
theorem cell9_arrivals :
    iter 141 297660178 = 1 ∧ iter 79 2678941601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297660178 ↔ P 2678941601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 140, value 2. -/
theorem cell9_meet : iter 140 297660178 = iter 140 2678941601 := by
  decide +kernel
/-- Cell 10 at j = 504: u = 163 + 504*2048 = 1032355, B = 594636562, arrivals 96/118. -/
theorem cell10_arrivals :
    iter 96 594636562 = 1 ∧ iter 118 5351729057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594636562 ↔ P 5351729057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 117, value 2. -/
theorem cell10_meet : iter 117 594636562 = iter 117 5351729057 := by
  decide +kernel
/-- Cell 11 at j = 504: u = 1187 + 504*4096 = 2065571, B = 1189768978, arrivals 181/119. -/
theorem cell11_arrivals :
    iter 181 1189768978 = 1 ∧ iter 119 10707920801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1189768978 ↔ P 10707920801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 180, value 2. -/
theorem cell11_meet : iter 180 1189768978 = iter 180 10707920801 := by
  decide +kernel
/-- Cell 12 at j = 504: u = 7331 + 504*8192 = 4136099, B = 2382393106, arrivals 117/117. -/
theorem cell12_arrivals :
    iter 117 2382393106 = 1 ∧ iter 117 21441537953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2382393106 ↔ P 21441537953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 99, value 101. -/
theorem cell12_meet : iter 99 2382393106 = iter 99 21441537953 := by
  decide +kernel
/-- Cell 13 at j = 504: u = 3235 + 504*16384 = 8260771, B = 4758204178, arrivals 194/148. -/
theorem cell13_arrivals :
    iter 194 4758204178 = 1 ∧ iter 148 42823837601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4758204178 ↔ P 42823837601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 193, value 2. -/
theorem cell13_meet : iter 193 4758204178 = iter 193 42823837601 := by
  decide +kernel
/-- Cell 14 at j = 504: u = 11427 + 504*32768 = 16526499, B = 9519263506, arrivals 138/195. -/
theorem cell14_arrivals :
    iter 138 9519263506 = 1 ∧ iter 195 85673371553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9519263506 ↔ P 85673371553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 9519263506 ≠ iter k 85673371553 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 504: u = 27811 + 504*131072 = 66088099, B = 38066745106, arrivals 121/186. -/
theorem cell16_arrivals :
    iter 121 38066745106 = 1 ∧ iter 186 342600705953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38066745106 ↔ P 342600705953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 38066745106 ≠ iter k 342600705953 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 504: u = 224419 + 504*262144 = 132344995, B = 76230717202, arrivals 122/122. -/
theorem cell17_arrivals :
    iter 122 76230717202 = 1 ∧ iter 122 686076454817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76230717202 ↔ P 686076454817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 107, value 38. -/
theorem cell17_meet : iter 107 76230717202 = iter 107 686076454817 := by
  decide +kernel
/-- Cell 18 at j = 504: u = 93347 + 504*524288 = 264334499, B = 152256671506, arrivals 180/123. -/
theorem cell18_arrivals :
    iter 180 152256671506 = 1 ∧ iter 123 1370310043553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152256671506 ↔ P 1370310043553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 152256671506 ≠ iter k 1370310043553 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 504: u = 409824419 + 504*452984832 = 228714179747, B = 131739367534354, arrivals 212/174. -/
theorem cell28_arrivals :
    iter 212 131739367534354 = 1 ∧ iter 174 1185654307809185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131739367534354 ↔ P 1185654307809185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 211, value 2. -/
theorem cell28_meet : iter 211 131739367534354 = iter 211 1185654307809185 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 504: [1, 6, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1161874 ≠ iter k 10456865 ∧
    iter k 37216018 ≠ iter k 334944161 ∧
    iter k 9519263506 ≠ iter k 85673371553 ∧
    iter k 38066745106 ≠ iter k 342600705953 ∧
    iter k 152256671506 ≠ iter k 1370310043553 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ504
