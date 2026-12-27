set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1822.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1822, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1822 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1822.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1822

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










/-- Cell 0 at j = 1822: u = 0 + 1822*2 = 3644, B = 2099026, arrivals 148/102. -/
theorem cell0_arrivals :
    iter 148 2099026 = 1 ∧ iter 102 18891233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2099026 ↔ P 18891233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 147, value 2. -/
theorem cell0_meet : iter 147 2099026 = iter 147 18891233 := by
  decide +kernel
/-- Cell 1 at j = 1822: u = 1 + 1822*4 = 7289, B = 4198546, arrivals 149/92. -/
theorem cell1_arrivals :
    iter 149 4198546 = 1 ∧ iter 92 37786913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4198546 ↔ P 37786913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4198546 ≠ iter k 37786913 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1822: u = 7 + 1822*8 = 14583, B = 8399890, arrivals 74/150. -/
theorem cell2_arrivals :
    iter 74 8399890 = 1 ∧ iter 150 75599009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8399890 ↔ P 75599009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 149, value 2. -/
theorem cell2_meet : iter 149 8399890 = iter 149 75599009 := by
  decide +kernel
/-- Cell 3 at j = 1822: u = 11 + 1822*16 = 29163, B = 16797970, arrivals 151/151. -/
theorem cell3_arrivals :
    iter 151 16797970 = 1 ∧ iter 151 151181729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16797970 ↔ P 151181729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 299306. -/
theorem cell3_meet : iter 28 16797970 = iter 28 151181729 := by
  decide +kernel
/-- Cell 4 at j = 1822: u = 19 + 1822*32 = 58323, B = 33594130, arrivals 179/133. -/
theorem cell4_arrivals :
    iter 179 33594130 = 1 ∧ iter 133 302347169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33594130 ↔ P 302347169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 178, value 2. -/
theorem cell4_meet : iter 178 33594130 = iter 178 302347169 := by
  decide +kernel
/-- Cell 5 at j = 1822: u = 3 + 1822*64 = 116611, B = 67168018, arrivals 77/96. -/
theorem cell5_arrivals :
    iter 77 67168018 = 1 ∧ iter 96 604512161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67168018 ↔ P 604512161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 67168018 ≠ iter k 604512161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1822: u = 99 + 1822*128 = 233315, B = 134389522, arrivals 135/219. -/
theorem cell6_arrivals :
    iter 135 134389522 = 1 ∧ iter 219 1209505697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134389522 ↔ P 1209505697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 218, value 2. -/
theorem cell6_meet : iter 218 134389522 = iter 218 1209505697 := by
  decide +kernel
/-- Cell 7 at j = 1822: u = 35 + 1822*256 = 466467, B = 268685074, arrivals 201/79. -/
theorem cell7_arrivals :
    iter 201 268685074 = 1 ∧ iter 79 2418165665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268685074 ↔ P 2418165665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 200, value 2. -/
theorem cell7_meet : iter 200 268685074 = iter 200 2418165665 := by
  decide +kernel
/-- Cell 8 at j = 1822: u = 419 + 1822*512 = 933283, B = 537571090, arrivals 202/202. -/
theorem cell8_arrivals :
    iter 202 537571090 = 1 ∧ iter 202 4838139809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537571090 ↔ P 4838139809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 60545036. -/
theorem cell8_meet : iter 19 537571090 = iter 19 4838139809 := by
  decide +kernel
/-- Cell 9 at j = 1822: u = 675 + 1822*1024 = 1866403, B = 1075048210, arrivals 184/222. -/
theorem cell9_arrivals :
    iter 184 1075048210 = 1 ∧ iter 222 9675433889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1075048210 ↔ P 9675433889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 221, value 2. -/
theorem cell9_meet : iter 221 1075048210 = iter 221 9675433889 := by
  decide +kernel
/-- Cell 10 at j = 1822: u = 163 + 1822*2048 = 3731619, B = 2149412626, arrivals 101/112. -/
theorem cell10_arrivals :
    iter 101 2149412626 = 1 ∧ iter 112 19344713633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2149412626 ↔ P 19344713633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2149412626 ≠ iter k 19344713633 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1822: u = 1187 + 1822*4096 = 7464099, B = 4299321106, arrivals 102/129. -/
theorem cell11_arrivals :
    iter 102 4299321106 = 1 ∧ iter 129 38693889953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4299321106 ↔ P 38693889953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4299321106 ≠ iter k 38693889953 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1822: u = 7331 + 1822*8192 = 14933155, B = 8601497362, arrivals 225/225. -/
theorem cell12_arrivals :
    iter 225 8601497362 = 1 ∧ iter 225 77413476257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8601497362 ↔ P 77413476257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 40, value 27277175. -/
theorem cell12_meet : iter 40 8601497362 = iter 40 77413476257 := by
  decide +kernel
/-- Cell 13 at j = 1822: u = 3235 + 1822*16384 = 29854883, B = 17196412690, arrivals 207/207. -/
theorem cell13_arrivals :
    iter 207 17196412690 = 1 ∧ iter 207 154767714209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17196412690 ↔ P 154767714209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 64, value 5182265. -/
theorem cell13_meet : iter 64 17196412690 = iter 64 154767714209 := by
  decide +kernel
/-- Cell 14 at j = 1822: u = 11427 + 1822*32768 = 59714723, B = 34395680530, arrivals 105/135. -/
theorem cell14_arrivals :
    iter 105 34395680530 = 1 ∧ iter 135 309561124769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34395680530 ↔ P 309561124769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 134, value 2. -/
theorem cell14_meet : iter 134 34395680530 = iter 134 309561124769 := by
  decide +kernel
/-- Cell 16 at j = 1822: u = 27811 + 1822*131072 = 238840995, B = 137572413202, arrivals 126/137. -/
theorem cell16_arrivals :
    iter 126 137572413202 = 1 ∧ iter 137 1238151718817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137572413202 ↔ P 1238151718817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 137572413202 ≠ iter k 1238151718817 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1822: u = 224419 + 1822*262144 = 477850787, B = 275242053394, arrivals 230/230. -/
theorem cell17_arrivals :
    iter 230 275242053394 = 1 ∧ iter 230 2477178480545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275242053394 ↔ P 2477178480545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 148, value 470. -/
theorem cell17_meet : iter 148 275242053394 = iter 148 2477178480545 := by
  decide +kernel
/-- Cell 18 at j = 1822: u = 93347 + 1822*524288 = 955346083, B = 550279343890, arrivals 166/166. -/
theorem cell18_arrivals :
    iter 166 550279343890 = 1 ∧ iter 166 4952514095009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550279343890 ↔ P 4952514095009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 50, value 138036374. -/
theorem cell18_meet : iter 50 550279343890 = iter 50 4952514095009 := by
  decide +kernel
/-- Cell 28 at j = 1822: u = 409824419 + 1822*452984832 = 825748188323, B = 475630956474130, arrivals 171/193. -/
theorem cell28_arrivals :
    iter 171 475630956474130 = 1 ∧ iter 193 4280678608267169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475630956474130 ↔ P 4280678608267169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 192, value 2. -/
theorem cell28_meet : iter 192 475630956474130 = iter 192 4280678608267169 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1822: [1, 5, 10, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4198546 ≠ iter k 37786913 ∧
    iter k 67168018 ≠ iter k 604512161 ∧
    iter k 2149412626 ≠ iter k 19344713633 ∧
    iter k 4299321106 ≠ iter k 38693889953 ∧
    iter k 137572413202 ≠ iter k 1238151718817 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1822
