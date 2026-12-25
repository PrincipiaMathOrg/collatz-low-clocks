set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2571.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2571, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2571 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2571.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2571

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










/-- Cell 0 at j = 2571: u = 0 + 2571*2 = 5142, B = 2961874, arrivals 93/85. -/
theorem cell0_arrivals :
    iter 93 2961874 = 1 ∧ iter 85 26656865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2961874 ↔ P 26656865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 92, value 2. -/
theorem cell0_meet : iter 92 2961874 = iter 92 26656865 := by
  decide +kernel
/-- Cell 1 at j = 2571: u = 1 + 2571*4 = 10285, B = 5924242, arrivals 113/186. -/
theorem cell1_arrivals :
    iter 113 5924242 = 1 ∧ iter 186 53318177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5924242 ↔ P 53318177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5924242 ≠ iter k 53318177 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2571: u = 7 + 2571*8 = 20575, B = 11851282, arrivals 130/130. -/
theorem cell2_arrivals :
    iter 130 11851282 = 1 ∧ iter 130 106661537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11851282 ↔ P 106661537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 34, value 267257. -/
theorem cell2_meet : iter 34 11851282 = iter 34 106661537 := by
  decide +kernel
/-- Cell 3 at j = 2571: u = 11 + 2571*16 = 41147, B = 23700754, arrivals 99/85. -/
theorem cell3_arrivals :
    iter 99 23700754 = 1 ∧ iter 85 213306785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23700754 ↔ P 213306785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 98, value 2. -/
theorem cell3_meet : iter 98 23700754 = iter 98 213306785 := by
  decide +kernel
/-- Cell 4 at j = 2571: u = 19 + 2571*32 = 82291, B = 47399698, arrivals 189/154. -/
theorem cell4_arrivals :
    iter 189 47399698 = 1 ∧ iter 154 426597281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47399698 ↔ P 426597281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47399698 ≠ iter k 426597281 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2571: u = 3 + 2571*64 = 164547, B = 94779154, arrivals 125/125. -/
theorem cell5_arrivals :
    iter 125 94779154 = 1 ∧ iter 125 853012385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94779154 ↔ P 853012385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 38, value 400754. -/
theorem cell5_meet : iter 38 94779154 = iter 38 853012385 := by
  decide +kernel
/-- Cell 6 at j = 2571: u = 99 + 2571*128 = 329187, B = 189611794, arrivals 172/118. -/
theorem cell6_arrivals :
    iter 172 189611794 = 1 ∧ iter 118 1706506145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189611794 ↔ P 1706506145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 171, value 2. -/
theorem cell6_meet : iter 171 189611794 = iter 171 1706506145 := by
  decide +kernel
/-- Cell 7 at j = 2571: u = 35 + 2571*256 = 658211, B = 379129618, arrivals 192/192. -/
theorem cell7_arrivals :
    iter 192 379129618 = 1 ∧ iter 192 3412166561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379129618 ↔ P 3412166561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 96, value 10307. -/
theorem cell7_meet : iter 96 379129618 = iter 96 3412166561 := by
  decide +kernel
/-- Cell 8 at j = 2571: u = 419 + 2571*512 = 1316771, B = 758460178, arrivals 136/204. -/
theorem cell8_arrivals :
    iter 136 758460178 = 1 ∧ iter 204 6826141601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 758460178 ↔ P 6826141601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 203, value 2. -/
theorem cell8_meet : iter 203 758460178 = iter 203 6826141601 := by
  decide +kernel
/-- Cell 9 at j = 2571: u = 675 + 2571*1024 = 2633379, B = 1516826386, arrivals 194/121. -/
theorem cell9_arrivals :
    iter 194 1516826386 = 1 ∧ iter 121 13651437473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1516826386 ↔ P 13651437473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1516826386 ≠ iter k 13651437473 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2571: u = 163 + 2571*2048 = 5265571, B = 3032968978, arrivals 122/122. -/
theorem cell10_arrivals :
    iter 122 3032968978 = 1 ∧ iter 122 27296720801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3032968978 ↔ P 27296720801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 37, value 2849834. -/
theorem cell10_meet : iter 37 3032968978 = iter 37 27296720801 := by
  decide +kernel
/-- Cell 11 at j = 2571: u = 1187 + 2571*4096 = 10532003, B = 6066433810, arrivals 223/196. -/
theorem cell11_arrivals :
    iter 223 6066433810 = 1 ∧ iter 196 54597904289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6066433810 ↔ P 54597904289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6066433810 ≠ iter k 54597904289 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2571: u = 7331 + 2571*8192 = 21068963, B = 12135722770, arrivals 197/159. -/
theorem cell12_arrivals :
    iter 197 12135722770 = 1 ∧ iter 159 109221504929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12135722770 ↔ P 109221504929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 196, value 2. -/
theorem cell12_meet : iter 196 12135722770 = iter 196 109221504929 := by
  decide +kernel
/-- Cell 13 at j = 2571: u = 3235 + 2571*16384 = 42126499, B = 24264863506, arrivals 141/109. -/
theorem cell13_arrivals :
    iter 141 24264863506 = 1 ∧ iter 109 218383771553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24264863506 ↔ P 218383771553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 140, value 2. -/
theorem cell13_meet : iter 140 24264863506 = iter 140 218383771553 := by
  decide +kernel
/-- Cell 14 at j = 2571: u = 11427 + 2571*32768 = 84257955, B = 48532582162, arrivals 226/218. -/
theorem cell14_arrivals :
    iter 226 48532582162 = 1 ∧ iter 218 436793239457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48532582162 ↔ P 436793239457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 225, value 2. -/
theorem cell14_meet : iter 225 48532582162 = iter 225 436793239457 := by
  decide +kernel
/-- Cell 16 at j = 2571: u = 27811 + 2571*131072 = 337013923, B = 194120019730, arrivals 228/128. -/
theorem cell16_arrivals :
    iter 228 194120019730 = 1 ∧ iter 128 1747080177569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194120019730 ↔ P 1747080177569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 227, value 2. -/
theorem cell16_meet : iter 227 194120019730 = iter 227 1747080177569 := by
  decide +kernel
/-- Cell 17 at j = 2571: u = 224419 + 2571*262144 = 674196643, B = 388337266450, arrivals 213/167. -/
theorem cell17_arrivals :
    iter 213 388337266450 = 1 ∧ iter 167 3495035398049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388337266450 ↔ P 3495035398049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 212, value 2. -/
theorem cell17_meet : iter 212 388337266450 = iter 212 3495035398049 := by
  decide +kernel
/-- Cell 18 at j = 2571: u = 93347 + 2571*524288 = 1348037795, B = 776469770002, arrivals 203/230. -/
theorem cell18_arrivals :
    iter 203 776469770002 = 1 ∧ iter 230 6988227930017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 776469770002 ↔ P 6988227930017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 776469770002 ≠ iter k 6988227930017 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2571: u = 409824419 + 2571*452984832 = 1165033827491, B = 671059484634898, arrivals 200/273. -/
theorem cell28_arrivals :
    iter 200 671059484634898 = 1 ∧ iter 273 6039535361714081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 671059484634898 ↔ P 6039535361714081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 671059484634898 ≠ iter k 6039535361714081 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2571: [1, 4, 9, 11, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5924242 ≠ iter k 53318177 ∧
    iter k 47399698 ≠ iter k 426597281 ∧
    iter k 1516826386 ≠ iter k 13651437473 ∧
    iter k 6066433810 ≠ iter k 54597904289 ∧
    iter k 776469770002 ≠ iter k 6988227930017 ∧
    iter k 671059484634898 ≠ iter k 6039535361714081 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2571
