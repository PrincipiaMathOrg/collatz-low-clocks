set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4119.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4119, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4119 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4119.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4119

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










/-- Cell 0 at j = 4119: u = 0 + 4119*2 = 8238, B = 4745170, arrivals 70/135. -/
theorem cell0_arrivals :
    iter 70 4745170 = 1 ∧ iter 135 42706529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4745170 ↔ P 42706529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4745170 ≠ iter k 42706529 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4119: u = 1 + 4119*4 = 16477, B = 9490834, arrivals 174/101. -/
theorem cell1_arrivals :
    iter 174 9490834 = 1 ∧ iter 101 85417505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9490834 ↔ P 85417505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9490834 ≠ iter k 85417505 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4119: u = 7 + 4119*8 = 32959, B = 18984466, arrivals 137/137. -/
theorem cell2_arrivals :
    iter 137 18984466 = 1 ∧ iter 137 170860193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18984466 ↔ P 170860193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 29, value 1522190. -/
theorem cell2_meet : iter 29 18984466 = iter 29 170860193 := by
  decide +kernel
/-- Cell 3 at j = 4119: u = 11 + 4119*16 = 65915, B = 37967122, arrivals 168/268. -/
theorem cell3_arrivals :
    iter 168 37967122 = 1 ∧ iter 268 341704097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37967122 ↔ P 341704097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 267, value 2. -/
theorem cell3_meet : iter 267 37967122 = iter 267 341704097 := by
  decide +kernel
/-- Cell 4 at j = 4119: u = 19 + 4119*32 = 131827, B = 75932434, arrivals 104/142. -/
theorem cell4_arrivals :
    iter 104 75932434 = 1 ∧ iter 142 683391905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75932434 ↔ P 683391905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 75932434 = iter 141 683391905 := by
  decide +kernel
/-- Cell 5 at j = 4119: u = 3 + 4119*64 = 263619, B = 151844626, arrivals 216/78. -/
theorem cell5_arrivals :
    iter 216 151844626 = 1 ∧ iter 78 1366601633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151844626 ↔ P 1366601633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 215, value 2. -/
theorem cell5_meet : iter 215 151844626 = iter 215 1366601633 := by
  decide +kernel
/-- Cell 6 at j = 4119: u = 99 + 4119*128 = 527331, B = 303742738, arrivals 122/141. -/
theorem cell6_arrivals :
    iter 122 303742738 = 1 ∧ iter 141 2733684641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303742738 ↔ P 2733684641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 303742738 ≠ iter k 2733684641 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4119: u = 35 + 4119*256 = 1054499, B = 607391506, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 607391506 = 1 ∧ iter 142 5466523553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607391506 ↔ P 5466523553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 69, value 12509768. -/
theorem cell7_meet : iter 69 607391506 = iter 69 5466523553 := by
  decide +kernel
/-- Cell 8 at j = 4119: u = 419 + 4119*512 = 2109347, B = 1214983954, arrivals 181/181. -/
theorem cell8_arrivals :
    iter 181 1214983954 = 1 ∧ iter 181 10934855585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1214983954 ↔ P 10934855585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 14432348. -/
theorem cell8_meet : iter 27 1214983954 = iter 27 10934855585 := by
  decide +kernel
/-- Cell 9 at j = 4119: u = 675 + 4119*1024 = 4218531, B = 2429873938, arrivals 144/125. -/
theorem cell9_arrivals :
    iter 144 2429873938 = 1 ∧ iter 125 21868865441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2429873938 ↔ P 21868865441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2429873938 ≠ iter k 21868865441 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4119: u = 163 + 4119*2048 = 8435875, B = 4859064082, arrivals 80/221. -/
theorem cell10_arrivals :
    iter 80 4859064082 = 1 ∧ iter 221 43731576737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4859064082 ↔ P 43731576737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4859064082 ≠ iter k 43731576737 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4119: u = 1187 + 4119*4096 = 16872611, B = 9718624018, arrivals 184/127. -/
theorem cell11_arrivals :
    iter 184 9718624018 = 1 ∧ iter 127 87467616161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9718624018 ↔ P 87467616161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9718624018 ≠ iter k 87467616161 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4119: u = 7331 + 4119*8192 = 33750179, B = 19440103186, arrivals 223/177. -/
theorem cell12_arrivals :
    iter 223 19440103186 = 1 ∧ iter 177 174960928673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19440103186 ↔ P 174960928673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 222, value 2. -/
theorem cell12_meet : iter 222 19440103186 = iter 222 174960928673 := by
  decide +kernel
/-- Cell 13 at j = 4119: u = 3235 + 4119*16384 = 67488931, B = 38873624338, arrivals 205/205. -/
theorem cell13_arrivals :
    iter 205 38873624338 = 1 ∧ iter 205 349862619041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38873624338 ↔ P 349862619041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 142, value 343541. -/
theorem cell13_meet : iter 142 38873624338 = iter 142 349862619041 := by
  decide +kernel
/-- Cell 14 at j = 4119: u = 11427 + 4119*32768 = 134982819, B = 77750103826, arrivals 87/179. -/
theorem cell14_arrivals :
    iter 87 77750103826 = 1 ∧ iter 179 699750934433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77750103826 ↔ P 699750934433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 77750103826 = iter 178 699750934433 := by
  decide +kernel
/-- Cell 16 at j = 4119: u = 27811 + 4119*131072 = 539913379, B = 310990106386, arrivals 132/132. -/
theorem cell16_arrivals :
    iter 132 310990106386 = 1 ∧ iter 132 2798910957473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310990106386 ↔ P 2798910957473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 36526502. -/
theorem cell16_meet : iter 40 310990106386 = iter 40 2798910957473 := by
  decide +kernel
/-- Cell 17 at j = 4119: u = 224419 + 4119*262144 = 1079995555, B = 622077439762, arrivals 266/228. -/
theorem cell17_arrivals :
    iter 266 622077439762 = 1 ∧ iter 228 5598696957857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622077439762 ↔ P 5598696957857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 265, value 2. -/
theorem cell17_meet : iter 265 622077439762 = iter 265 5598696957857 := by
  decide +kernel
/-- Cell 18 at j = 4119: u = 93347 + 4119*524288 = 2159635619, B = 1243950116626, arrivals 118/134. -/
theorem cell18_arrivals :
    iter 118 1243950116626 = 1 ∧ iter 134 11195551049633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1243950116626 ↔ P 11195551049633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 133, value 2. -/
theorem cell18_meet : iter 133 1243950116626 = iter 133 11195551049633 := by
  decide +kernel
/-- Cell 28 at j = 4119: u = 409824419 + 4119*452984832 = 1866254347427, B = 1074962504118034, arrivals 215/215. -/
theorem cell28_arrivals :
    iter 215 1074962504118034 = 1 ∧ iter 215 9674662537062305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1074962504118034 ↔ P 9674662537062305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 168342416147. -/
theorem cell28_meet : iter 38 1074962504118034 = iter 38 9674662537062305 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4119: [0, 1, 6, 9, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4745170 ≠ iter k 42706529 ∧
    iter k 9490834 ≠ iter k 85417505 ∧
    iter k 303742738 ≠ iter k 2733684641 ∧
    iter k 2429873938 ≠ iter k 21868865441 ∧
    iter k 4859064082 ≠ iter k 43731576737 ∧
    iter k 9718624018 ≠ iter k 87467616161 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ4119
