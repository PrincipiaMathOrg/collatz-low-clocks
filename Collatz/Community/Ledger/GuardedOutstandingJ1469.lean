set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1469.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1469, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1469 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1469.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1469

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










/-- Cell 0 at j = 1469: u = 0 + 1469*2 = 2938, B = 1692370, arrivals 97/105. -/
theorem cell0_arrivals :
    iter 97 1692370 = 1 ∧ iter 105 15231329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1692370 ↔ P 15231329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 104, value 2. -/
theorem cell0_meet : iter 104 1692370 = iter 104 15231329 := by
  decide +kernel
/-- Cell 1 at j = 1469: u = 1 + 1469*4 = 5877, B = 3385234, arrivals 117/106. -/
theorem cell1_arrivals :
    iter 117 3385234 = 1 ∧ iter 106 30467105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3385234 ↔ P 30467105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3385234 ≠ iter k 30467105 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1469: u = 7 + 1469*8 = 11759, B = 6773266, arrivals 107/99. -/
theorem cell2_arrivals :
    iter 107 6773266 = 1 ∧ iter 99 60959393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6773266 ↔ P 60959393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 106, value 2. -/
theorem cell2_meet : iter 106 6773266 = iter 106 60959393 := by
  decide +kernel
/-- Cell 3 at j = 1469: u = 11 + 1469*16 = 23515, B = 13544722, arrivals 108/76. -/
theorem cell3_arrivals :
    iter 108 13544722 = 1 ∧ iter 76 121902497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13544722 ↔ P 121902497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 107, value 2. -/
theorem cell3_meet : iter 107 13544722 = iter 107 121902497 := by
  decide +kernel
/-- Cell 4 at j = 1469: u = 19 + 1469*32 = 47027, B = 27087634, arrivals 204/147. -/
theorem cell4_arrivals :
    iter 204 27087634 = 1 ∧ iter 147 243788705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27087634 ↔ P 243788705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27087634 ≠ iter k 243788705 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1469: u = 3 + 1469*64 = 94019, B = 54155026, arrivals 110/110. -/
theorem cell5_arrivals :
    iter 110 54155026 = 1 ∧ iter 110 487395233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54155026 ↔ P 487395233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 88, value 173. -/
theorem cell5_meet : iter 88 54155026 = iter 88 487395233 := by
  decide +kernel
/-- Cell 6 at j = 1469: u = 99 + 1469*128 = 188131, B = 108363538, arrivals 79/271. -/
theorem cell6_arrivals :
    iter 79 108363538 = 1 ∧ iter 271 975271841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108363538 ↔ P 975271841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 270, value 2. -/
theorem cell6_meet : iter 270 108363538 = iter 270 975271841 := by
  decide +kernel
/-- Cell 7 at j = 1469: u = 35 + 1469*256 = 376099, B = 216633106, arrivals 112/112. -/
theorem cell7_arrivals :
    iter 112 216633106 = 1 ∧ iter 112 1949697953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216633106 ↔ P 1949697953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 4574765. -/
theorem cell7_meet : iter 23 216633106 = iter 23 1949697953 := by
  decide +kernel
/-- Cell 8 at j = 1469: u = 419 + 1469*512 = 752547, B = 433467154, arrivals 189/189. -/
theorem cell8_arrivals :
    iter 189 433467154 = 1 ∧ iter 189 3901204385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433467154 ↔ P 3901204385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 32, value 1448156. -/
theorem cell8_meet : iter 32 433467154 = iter 32 3901204385 := by
  decide +kernel
/-- Cell 9 at j = 1469: u = 675 + 1469*1024 = 1504931, B = 866840338, arrivals 106/98. -/
theorem cell9_arrivals :
    iter 106 866840338 = 1 ∧ iter 98 7801563041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 866840338 ↔ P 7801563041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 105, value 2. -/
theorem cell9_meet : iter 105 866840338 = iter 105 7801563041 := by
  decide +kernel
/-- Cell 10 at j = 1469: u = 163 + 1469*2048 = 3008675, B = 1732996882, arrivals 137/248. -/
theorem cell10_arrivals :
    iter 137 1732996882 = 1 ∧ iter 248 15596971937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1732996882 ↔ P 15596971937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1732996882 ≠ iter k 15596971937 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1469: u = 1187 + 1469*4096 = 6018211, B = 3466489618, arrivals 108/108. -/
theorem cell11_arrivals :
    iter 108 3466489618 = 1 ∧ iter 108 31198406561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3466489618 ↔ P 31198406561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 40, value 3664325. -/
theorem cell11_meet : iter 40 3466489618 = iter 40 31198406561 := by
  decide +kernel
/-- Cell 12 at j = 1469: u = 7331 + 1469*8192 = 12041379, B = 6935834386, arrivals 117/277. -/
theorem cell12_arrivals :
    iter 117 6935834386 = 1 ∧ iter 277 62422509473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6935834386 ↔ P 62422509473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 276, value 2. -/
theorem cell12_meet : iter 276 6935834386 = iter 276 62422509473 := by
  decide +kernel
/-- Cell 13 at j = 1469: u = 3235 + 1469*16384 = 24071331, B = 13865086738, arrivals 194/110. -/
theorem cell13_arrivals :
    iter 194 13865086738 = 1 ∧ iter 110 124785780641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13865086738 ↔ P 124785780641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 193, value 2. -/
theorem cell13_meet : iter 193 13865086738 = iter 193 124785780641 := by
  decide +kernel
/-- Cell 14 at j = 1469: u = 11427 + 1469*32768 = 48147619, B = 27733028626, arrivals 157/157. -/
theorem cell14_arrivals :
    iter 157 27733028626 = 1 ∧ iter 157 249597257633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27733028626 ↔ P 249597257633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 70, value 3525842. -/
theorem cell14_meet : iter 70 27733028626 = iter 70 249597257633 := by
  decide +kernel
/-- Cell 16 at j = 1469: u = 27811 + 1469*131072 = 192572579, B = 110921805586, arrivals 113/143. -/
theorem cell16_arrivals :
    iter 113 110921805586 = 1 ∧ iter 143 998296250273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110921805586 ↔ P 998296250273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 142, value 2. -/
theorem cell16_meet : iter 142 110921805586 = iter 142 998296250273 := by
  decide +kernel
/-- Cell 17 at j = 1469: u = 224419 + 1469*262144 = 385313955, B = 221940838162, arrivals 114/160. -/
theorem cell17_arrivals :
    iter 114 221940838162 = 1 ∧ iter 160 1997467543457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221940838162 ↔ P 1997467543457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 159, value 2. -/
theorem cell17_meet : iter 159 221940838162 = iter 159 1997467543457 := by
  decide +kernel
/-- Cell 18 at j = 1469: u = 93347 + 1469*524288 = 770272419, B = 443676913426, arrivals 115/207. -/
theorem cell18_arrivals :
    iter 115 443676913426 = 1 ∧ iter 207 3993092220833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443676913426 ↔ P 3993092220833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 206, value 2. -/
theorem cell18_meet : iter 206 443676913426 = iter 206 3993092220833 := by
  decide +kernel
/-- Cell 28 at j = 1469: u = 409824419 + 1469*452984832 = 665844542627, B = 383526456553234, arrivals 204/288. -/
theorem cell28_arrivals :
    iter 204 383526456553234 = 1 ∧ iter 288 3451738108979105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383526456553234 ↔ P 3451738108979105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 287, value 2. -/
theorem cell28_meet : iter 287 383526456553234 = iter 287 3451738108979105 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1469: [1, 4, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3385234 ≠ iter k 30467105 ∧
    iter k 27087634 ≠ iter k 243788705 ∧
    iter k 1732996882 ≠ iter k 15596971937 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ1469
