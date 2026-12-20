set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 802.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 802, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 802 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 802.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ802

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










/-- Cell 0 at j = 802: u = 0 + 802*2 = 1604, B = 923986, arrivals 112/123. -/
theorem cell0_arrivals :
    iter 112 923986 = 1 ∧ iter 123 8315873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 923986 ↔ P 8315873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 923986 ≠ iter k 8315873 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 802: u = 1 + 802*4 = 3209, B = 1848466, arrivals 132/159. -/
theorem cell1_arrivals :
    iter 132 1848466 = 1 ∧ iter 159 16636193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1848466 ↔ P 16636193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1848466 ≠ iter k 16636193 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 802: u = 7 + 802*8 = 6423, B = 3699730, arrivals 76/95. -/
theorem cell2_arrivals :
    iter 76 3699730 = 1 ∧ iter 95 33297569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3699730 ↔ P 33297569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3699730 ≠ iter k 33297569 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 802: u = 11 + 802*16 = 12843, B = 7397650, arrivals 69/69. -/
theorem cell3_arrivals :
    iter 69 7397650 = 1 ∧ iter 69 66578849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7397650 ↔ P 66578849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 6326930. -/
theorem cell3_meet : iter 24 7397650 = iter 24 66578849 := by
  decide +kernel
/-- Cell 4 at j = 802: u = 19 + 802*32 = 25683, B = 14793490, arrivals 100/143. -/
theorem cell4_arrivals :
    iter 100 14793490 = 1 ∧ iter 143 133141409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14793490 ↔ P 133141409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14793490 ≠ iter k 133141409 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 802: u = 3 + 802*64 = 51331, B = 29566738, arrivals 117/117. -/
theorem cell5_arrivals :
    iter 117 29566738 = 1 ∧ iter 117 266100641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29566738 ↔ P 266100641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 2497511. -/
theorem cell5_meet : iter 21 29566738 = iter 21 266100641 := by
  decide +kernel
/-- Cell 6 at j = 802: u = 99 + 802*128 = 102755, B = 59186962, arrivals 202/129. -/
theorem cell6_arrivals :
    iter 202 59186962 = 1 ∧ iter 129 532682657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59186962 ↔ P 532682657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 59186962 ≠ iter k 532682657 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 802: u = 35 + 802*256 = 205347, B = 118279954, arrivals 130/114. -/
theorem cell7_arrivals :
    iter 130 118279954 = 1 ∧ iter 114 1064519585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118279954 ↔ P 1064519585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 129, value 2. -/
theorem cell7_meet : iter 129 118279954 = iter 129 1064519585 := by
  decide +kernel
/-- Cell 8 at j = 802: u = 419 + 802*512 = 411043, B = 236760850, arrivals 115/131. -/
theorem cell8_arrivals :
    iter 115 236760850 = 1 ∧ iter 131 2130847649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236760850 ↔ P 2130847649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 130, value 2. -/
theorem cell8_meet : iter 130 236760850 = iter 130 2130847649 := by
  decide +kernel
/-- Cell 9 at j = 802: u = 675 + 802*1024 = 821923, B = 473427730, arrivals 102/105. -/
theorem cell9_arrivals :
    iter 102 473427730 = 1 ∧ iter 105 4260849569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473427730 ↔ P 4260849569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 473427730 ≠ iter k 4260849569 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 802: u = 163 + 802*2048 = 1642659, B = 946171666, arrivals 103/122. -/
theorem cell10_arrivals :
    iter 103 946171666 = 1 ∧ iter 122 8515544993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 946171666 ↔ P 8515544993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 946171666 ≠ iter k 8515544993 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 802: u = 1187 + 802*4096 = 3286179, B = 1892839186, arrivals 142/142. -/
theorem cell11_arrivals :
    iter 142 1892839186 = 1 ∧ iter 142 17035552673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1892839186 ↔ P 17035552673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 53, value 178058. -/
theorem cell11_meet : iter 53 1892839186 = iter 53 17035552673 := by
  decide +kernel
/-- Cell 12 at j = 802: u = 7331 + 802*8192 = 6577315, B = 3788533522, arrivals 216/170. -/
theorem cell12_arrivals :
    iter 216 3788533522 = 1 ∧ iter 170 34096801697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3788533522 ↔ P 34096801697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 215, value 2. -/
theorem cell12_meet : iter 215 3788533522 = iter 215 34096801697 := by
  decide +kernel
/-- Cell 13 at j = 802: u = 3235 + 802*16384 = 13143203, B = 7570485010, arrivals 125/190. -/
theorem cell13_arrivals :
    iter 125 7570485010 = 1 ∧ iter 190 68134365089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7570485010 ↔ P 68134365089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7570485010 ≠ iter k 68134365089 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 802: u = 11427 + 802*32768 = 26291363, B = 15143825170, arrivals 107/107. -/
theorem cell14_arrivals :
    iter 107 15143825170 = 1 ∧ iter 107 136294426529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15143825170 ↔ P 136294426529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 47, value 10130123. -/
theorem cell14_meet : iter 47 15143825170 = iter 47 136294426529 := by
  decide +kernel
/-- Cell 16 at j = 802: u = 27811 + 802*131072 = 105147555, B = 60564991762, arrivals 109/109. -/
theorem cell16_arrivals :
    iter 109 60564991762 = 1 ∧ iter 109 545084925857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60564991762 ↔ P 545084925857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 202339478. -/
theorem cell16_meet : iter 32 60564991762 = iter 32 545084925857 := by
  decide +kernel
/-- Cell 17 at j = 802: u = 224419 + 802*262144 = 210463907, B = 121227210514, arrivals 110/232. -/
theorem cell17_arrivals :
    iter 110 121227210514 = 1 ∧ iter 232 1091044894625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121227210514 ↔ P 1091044894625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 231, value 2. -/
theorem cell17_meet : iter 231 121227210514 = iter 231 1091044894625 := by
  decide +kernel
/-- Cell 18 at j = 802: u = 93347 + 802*524288 = 420572323, B = 242249658130, arrivals 176/160. -/
theorem cell18_arrivals :
    iter 176 242249658130 = 1 ∧ iter 160 2180246923169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242249658130 ↔ P 2180246923169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 175, value 2. -/
theorem cell18_meet : iter 175 242249658130 = iter 175 2180246923169 := by
  decide +kernel
/-- Cell 28 at j = 802: u = 409824419 + 802*452984832 = 363703659683, B = 209493307977490, arrivals 214/257. -/
theorem cell28_arrivals :
    iter 214 209493307977490 = 1 ∧ iter 257 1885439771797409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209493307977490 ↔ P 1885439771797409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 209493307977490 ≠ iter k 1885439771797409 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 802: [0, 1, 2, 4, 6, 9, 10, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 923986 ≠ iter k 8315873 ∧
    iter k 1848466 ≠ iter k 16636193 ∧
    iter k 3699730 ≠ iter k 33297569 ∧
    iter k 14793490 ≠ iter k 133141409 ∧
    iter k 59186962 ≠ iter k 532682657 ∧
    iter k 473427730 ≠ iter k 4260849569 ∧
    iter k 946171666 ≠ iter k 8515544993 ∧
    iter k 7570485010 ≠ iter k 68134365089 ∧
    iter k 209493307977490 ≠ iter k 1885439771797409 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ802
