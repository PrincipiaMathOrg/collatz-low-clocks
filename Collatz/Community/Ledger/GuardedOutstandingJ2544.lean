set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2544.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2544, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2544 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2544.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2544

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










/-- Cell 0 at j = 2544: u = 0 + 2544*2 = 5088, B = 2930770, arrivals 101/85. -/
theorem cell0_arrivals :
    iter 101 2930770 = 1 ∧ iter 85 26376929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2930770 ↔ P 26376929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 2930770 = iter 100 26376929 := by
  decide +kernel
/-- Cell 1 at j = 2544: u = 1 + 2544*4 = 10177, B = 5862034, arrivals 140/140. -/
theorem cell1_arrivals :
    iter 140 5862034 = 1 ∧ iter 140 52758305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5862034 ↔ P 52758305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 134, value 20. -/
theorem cell1_meet : iter 134 5862034 = iter 134 52758305 := by
  decide +kernel
/-- Cell 2 at j = 2544: u = 7 + 2544*8 = 20359, B = 11726866, arrivals 141/206. -/
theorem cell2_arrivals :
    iter 141 11726866 = 1 ∧ iter 206 105541793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11726866 ↔ P 105541793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11726866 ≠ iter k 105541793 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2544: u = 11 + 2544*16 = 40715, B = 23451922, arrivals 150/104. -/
theorem cell3_arrivals :
    iter 150 23451922 = 1 ∧ iter 104 211067297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23451922 ↔ P 211067297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 23451922 = iter 149 211067297 := by
  decide +kernel
/-- Cell 4 at j = 2544: u = 19 + 2544*32 = 81427, B = 46902034, arrivals 143/86. -/
theorem cell4_arrivals :
    iter 143 46902034 = 1 ∧ iter 86 422118305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46902034 ↔ P 422118305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 46902034 ≠ iter k 422118305 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2544: u = 3 + 2544*64 = 162819, B = 93783826, arrivals 106/106. -/
theorem cell5_arrivals :
    iter 106 93783826 = 1 ∧ iter 106 844054433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93783826 ↔ P 844054433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 7921946. -/
theorem cell5_meet : iter 21 93783826 = iter 21 844054433 := by
  decide +kernel
/-- Cell 6 at j = 2544: u = 99 + 2544*128 = 325731, B = 187621138, arrivals 145/145. -/
theorem cell6_arrivals :
    iter 145 187621138 = 1 ∧ iter 145 1688590241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187621138 ↔ P 1688590241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 6686048. -/
theorem cell6_meet : iter 27 187621138 = iter 27 1688590241 := by
  decide +kernel
/-- Cell 7 at j = 2544: u = 35 + 2544*256 = 651299, B = 375148306, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 375148306 = 1 ∧ iter 127 3376334753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375148306 ↔ P 3376334753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 37557191. -/
theorem cell7_meet : iter 16 375148306 = iter 16 3376334753 := by
  decide +kernel
/-- Cell 8 at j = 2544: u = 419 + 2544*512 = 1302947, B = 750497554, arrivals 147/147. -/
theorem cell8_arrivals :
    iter 147 750497554 = 1 ∧ iter 147 6754477985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 750497554 ↔ P 6754477985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 56350874. -/
theorem cell8_meet : iter 18 750497554 = iter 18 6754477985 := by
  decide +kernel
/-- Cell 9 at j = 2544: u = 675 + 2544*1024 = 2605731, B = 1500901138, arrivals 148/148. -/
theorem cell9_arrivals :
    iter 148 1500901138 = 1 ∧ iter 148 13508110241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1500901138 ↔ P 13508110241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 26742980. -/
theorem cell9_meet : iter 28 1500901138 = iter 28 13508110241 := by
  decide +kernel
/-- Cell 10 at j = 2544: u = 163 + 2544*2048 = 5210275, B = 3001118482, arrivals 168/125. -/
theorem cell10_arrivals :
    iter 168 3001118482 = 1 ∧ iter 125 27010066337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3001118482 ↔ P 27010066337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3001118482 ≠ iter k 27010066337 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2544: u = 1187 + 2544*4096 = 10421411, B = 6002732818, arrivals 93/112. -/
theorem cell11_arrivals :
    iter 93 6002732818 = 1 ∧ iter 112 54024595361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6002732818 ↔ P 54024595361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6002732818 ≠ iter k 54024595361 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2544: u = 7331 + 2544*8192 = 20847779, B = 12008320786, arrivals 151/235. -/
theorem cell12_arrivals :
    iter 151 12008320786 = 1 ∧ iter 235 108074887073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12008320786 ↔ P 108074887073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 234, value 2. -/
theorem cell12_meet : iter 234 12008320786 = iter 234 108074887073 := by
  decide +kernel
/-- Cell 13 at j = 2544: u = 3235 + 2544*16384 = 41684131, B = 24010059538, arrivals 152/152. -/
theorem cell13_arrivals :
    iter 152 24010059538 = 1 ∧ iter 152 216090535841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24010059538 ↔ P 216090535841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 35, value 270723512. -/
theorem cell13_meet : iter 35 24010059538 = iter 35 216090535841 := by
  decide +kernel
/-- Cell 14 at j = 2544: u = 11427 + 2544*32768 = 83373219, B = 48022974226, arrivals 115/115. -/
theorem cell14_arrivals :
    iter 115 48022974226 = 1 ∧ iter 115 432206768033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48022974226 ↔ P 432206768033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 2379548. -/
theorem cell14_meet : iter 46 48022974226 = iter 46 432206768033 := by
  decide +kernel
/-- Cell 16 at j = 2544: u = 27811 + 2544*131072 = 333474979, B = 192081587986, arrivals 228/155. -/
theorem cell16_arrivals :
    iter 228 192081587986 = 1 ∧ iter 155 1728734291873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192081587986 ↔ P 1728734291873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 192081587986 ≠ iter k 1728734291873 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2544: u = 224419 + 2544*262144 = 667118755, B = 384260402962, arrivals 202/202. -/
theorem cell17_arrivals :
    iter 202 384260402962 = 1 ∧ iter 202 3458343626657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384260402962 ↔ P 3458343626657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 130, value 26174. -/
theorem cell17_meet : iter 130 384260402962 = iter 130 3458343626657 := by
  decide +kernel
/-- Cell 18 at j = 2544: u = 93347 + 2544*524288 = 1333882019, B = 768316043026, arrivals 157/230. -/
theorem cell18_arrivals :
    iter 157 768316043026 = 1 ∧ iter 230 6914844387233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 768316043026 ↔ P 6914844387233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 768316043026 ≠ iter k 6914844387233 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2544: u = 409824419 + 2544*452984832 = 1152803237027, B = 664014664527634, arrivals 227/227. -/
theorem cell28_arrivals :
    iter 227 664014664527634 = 1 ∧ iter 227 5976131980748705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 664014664527634 ↔ P 5976131980748705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 74029613618. -/
theorem cell28_meet : iter 48 664014664527634 = iter 48 5976131980748705 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2544: [2, 4, 10, 11, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11726866 ≠ iter k 105541793 ∧
    iter k 46902034 ≠ iter k 422118305 ∧
    iter k 3001118482 ≠ iter k 27010066337 ∧
    iter k 6002732818 ≠ iter k 54024595361 ∧
    iter k 192081587986 ≠ iter k 1728734291873 ∧
    iter k 768316043026 ≠ iter k 6914844387233 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2544
