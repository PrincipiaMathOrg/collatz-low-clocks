set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3706.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3706, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3706 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3706.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3706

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










/-- Cell 0 at j = 3706: u = 0 + 3706*2 = 7412, B = 4269394, arrivals 157/138. -/
theorem cell0_arrivals :
    iter 157 4269394 = 1 ∧ iter 138 38424545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4269394 ↔ P 38424545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4269394 ≠ iter k 38424545 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3706: u = 1 + 3706*4 = 14825, B = 8539282, arrivals 101/101. -/
theorem cell1_arrivals :
    iter 101 8539282 = 1 ∧ iter 101 76853537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8539282 ↔ P 76853537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 202871. -/
theorem cell1_meet : iter 26 8539282 = iter 26 76853537 := by
  decide +kernel
/-- Cell 2 at j = 3706: u = 7 + 3706*8 = 29655, B = 17081362, arrivals 159/170. -/
theorem cell2_arrivals :
    iter 159 17081362 = 1 ∧ iter 170 153732257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17081362 ↔ P 153732257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17081362 ≠ iter k 153732257 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3706: u = 11 + 3706*16 = 59307, B = 34160914, arrivals 103/122. -/
theorem cell3_arrivals :
    iter 103 34160914 = 1 ∧ iter 122 307448225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34160914 ↔ P 307448225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34160914 ≠ iter k 307448225 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3706: u = 19 + 3706*32 = 118611, B = 68320018, arrivals 72/123. -/
theorem cell4_arrivals :
    iter 72 68320018 = 1 ∧ iter 123 614880161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68320018 ↔ P 614880161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68320018 ≠ iter k 614880161 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3706: u = 3 + 3706*64 = 237187, B = 136619794, arrivals 135/157. -/
theorem cell5_arrivals :
    iter 135 136619794 = 1 ∧ iter 157 1229578145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136619794 ↔ P 1229578145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 136619794 = iter 156 1229578145 := by
  decide +kernel
/-- Cell 6 at j = 3706: u = 99 + 3706*128 = 474467, B = 273293074, arrivals 174/174. -/
theorem cell6_arrivals :
    iter 174 273293074 = 1 ∧ iter 174 2459637665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273293074 ↔ P 2459637665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 38, value 31200131. -/
theorem cell6_meet : iter 38 273293074 = iter 38 2459637665 := by
  decide +kernel
/-- Cell 7 at j = 3706: u = 35 + 3706*256 = 948771, B = 546492178, arrivals 145/183. -/
theorem cell7_arrivals :
    iter 145 546492178 = 1 ∧ iter 183 4918429601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546492178 ↔ P 4918429601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 182, value 2. -/
theorem cell7_meet : iter 182 546492178 = iter 182 4918429601 := by
  decide +kernel
/-- Cell 8 at j = 3706: u = 419 + 3706*512 = 1897891, B = 1093185298, arrivals 76/76. -/
theorem cell8_arrivals :
    iter 76 1093185298 = 1 ∧ iter 76 9838667681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1093185298 ↔ P 9838667681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 415537472. -/
theorem cell8_meet : iter 22 1093185298 = iter 22 9838667681 := by
  decide +kernel
/-- Cell 9 at j = 3706: u = 675 + 3706*1024 = 3795619, B = 2186276626, arrivals 269/269. -/
theorem cell9_arrivals :
    iter 269 2186276626 = 1 ∧ iter 269 19676489633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2186276626 ↔ P 19676489633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 49, value 88844483. -/
theorem cell9_meet : iter 49 2186276626 = iter 49 19676489633 := by
  decide +kernel
/-- Cell 10 at j = 3706: u = 163 + 3706*2048 = 7590051, B = 4371869458, arrivals 167/186. -/
theorem cell10_arrivals :
    iter 167 4371869458 = 1 ∧ iter 186 39346825121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4371869458 ↔ P 39346825121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4371869458 ≠ iter k 39346825121 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3706: u = 1187 + 3706*4096 = 15180963, B = 8744234770, arrivals 163/149. -/
theorem cell11_arrivals :
    iter 163 8744234770 = 1 ∧ iter 149 78698112929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8744234770 ↔ P 78698112929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 162, value 2. -/
theorem cell11_meet : iter 162 8744234770 = iter 162 78698112929 := by
  decide +kernel
/-- Cell 12 at j = 3706: u = 7331 + 3706*8192 = 30366883, B = 17491324690, arrivals 80/188. -/
theorem cell12_arrivals :
    iter 80 17491324690 = 1 ∧ iter 188 157421922209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17491324690 ↔ P 157421922209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 17491324690 = iter 187 157421922209 := by
  decide +kernel
/-- Cell 13 at j = 3706: u = 3235 + 3706*16384 = 60722339, B = 34976067346, arrivals 165/151. -/
theorem cell13_arrivals :
    iter 165 34976067346 = 1 ∧ iter 151 314784606113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34976067346 ↔ P 314784606113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 164, value 2. -/
theorem cell13_meet : iter 164 34976067346 = iter 164 314784606113 := by
  decide +kernel
/-- Cell 14 at j = 3706: u = 11427 + 3706*32768 = 121449635, B = 69954989842, arrivals 144/144. -/
theorem cell14_arrivals :
    iter 144 69954989842 = 1 ∧ iter 144 629594908577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69954989842 ↔ P 629594908577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 61, value 231347. -/
theorem cell14_meet : iter 61 69954989842 = iter 61 629594908577 := by
  decide +kernel
/-- Cell 16 at j = 3706: u = 27811 + 3706*131072 = 485780643, B = 279809650450, arrivals 146/192. -/
theorem cell16_arrivals :
    iter 146 279809650450 = 1 ∧ iter 192 2518286854049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279809650450 ↔ P 2518286854049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 2. -/
theorem cell16_meet : iter 191 279809650450 = iter 191 2518286854049 := by
  decide +kernel
/-- Cell 17 at j = 3706: u = 224419 + 3706*262144 = 971730083, B = 559716527890, arrivals 193/323. -/
theorem cell17_arrivals :
    iter 193 559716527890 = 1 ∧ iter 323 5037448751009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559716527890 ↔ P 5037448751009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 322, value 2. -/
theorem cell17_meet : iter 322 559716527890 = iter 322 5037448751009 := by
  decide +kernel
/-- Cell 18 at j = 3706: u = 93347 + 3706*524288 = 1943104675, B = 1119228292882, arrivals 232/156. -/
theorem cell18_arrivals :
    iter 232 1119228292882 = 1 ∧ iter 156 10073054635937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1119228292882 ↔ P 10073054635937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 231, value 2. -/
theorem cell18_meet : iter 231 1119228292882 = iter 231 10073054635937 := by
  decide +kernel
/-- Cell 28 at j = 3706: u = 409824419 + 3706*452984832 = 1679171611811, B = 967202848403218, arrivals 283/283. -/
theorem cell28_arrivals :
    iter 283 967202848403218 = 1 ∧ iter 283 8704825635628961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 967202848403218 ↔ P 8704825635628961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 65, value 16192978715. -/
theorem cell28_meet : iter 65 967202848403218 = iter 65 8704825635628961 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3706: [0, 2, 3, 4, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4269394 ≠ iter k 38424545 ∧
    iter k 17081362 ≠ iter k 153732257 ∧
    iter k 34160914 ≠ iter k 307448225 ∧
    iter k 68320018 ≠ iter k 614880161 ∧
    iter k 4371869458 ≠ iter k 39346825121 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3706
