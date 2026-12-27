set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3516.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3516, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3516 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3516.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3516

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










/-- Cell 0 at j = 3516: u = 0 + 3516*2 = 7032, B = 4050514, arrivals 60/76. -/
theorem cell0_arrivals :
    iter 60 4050514 = 1 ∧ iter 76 36454625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4050514 ↔ P 36454625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 75, value 2. -/
theorem cell0_meet : iter 75 4050514 = iter 75 36454625 := by
  decide +kernel
/-- Cell 1 at j = 3516: u = 1 + 3516*4 = 14065, B = 8101522, arrivals 104/112. -/
theorem cell1_arrivals :
    iter 104 8101522 = 1 ∧ iter 112 72913697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8101522 ↔ P 72913697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 111, value 2. -/
theorem cell1_meet : iter 111 8101522 = iter 111 72913697 := by
  decide +kernel
/-- Cell 2 at j = 3516: u = 7 + 3516*8 = 28135, B = 16205842, arrivals 132/94. -/
theorem cell2_arrivals :
    iter 132 16205842 = 1 ∧ iter 94 145852577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16205842 ↔ P 145852577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 16205842 = iter 131 145852577 := by
  decide +kernel
/-- Cell 3 at j = 3516: u = 11 + 3516*16 = 56267, B = 32409874, arrivals 171/171. -/
theorem cell3_arrivals :
    iter 171 32409874 = 1 ∧ iter 171 291688865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32409874 ↔ P 291688865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 88, value 8354. -/
theorem cell3_meet : iter 88 32409874 = iter 88 291688865 := by
  decide +kernel
/-- Cell 4 at j = 3516: u = 19 + 3516*32 = 112531, B = 64817938, arrivals 96/96. -/
theorem cell4_arrivals :
    iter 96 64817938 = 1 ∧ iter 96 583361441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64817938 ↔ P 583361441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 2737595. -/
theorem cell4_meet : iter 22 64817938 = iter 22 583361441 := by
  decide +kernel
/-- Cell 5 at j = 3516: u = 3 + 3516*64 = 225027, B = 129615634, arrivals 100/181. -/
theorem cell5_arrivals :
    iter 100 129615634 = 1 ∧ iter 181 1166540705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129615634 ↔ P 1166540705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 129615634 ≠ iter k 1166540705 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3516: u = 99 + 3516*128 = 450147, B = 259284754, arrivals 136/136. -/
theorem cell6_arrivals :
    iter 136 259284754 = 1 ∧ iter 136 2333562785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259284754 ↔ P 2333562785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 102, value 8930. -/
theorem cell6_meet : iter 102 259284754 = iter 102 2333562785 := by
  decide +kernel
/-- Cell 7 at j = 3516: u = 35 + 3516*256 = 900131, B = 518475538, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 518475538 = 1 ∧ iter 102 4666279841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518475538 ↔ P 4666279841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 51906098. -/
theorem cell7_meet : iter 16 518475538 = iter 16 4666279841 := by
  decide +kernel
/-- Cell 8 at j = 3516: u = 419 + 3516*512 = 1800611, B = 1037152018, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 1037152018 = 1 ∧ iter 138 9334368161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1037152018 ↔ P 9334368161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 24639896. -/
theorem cell8_meet : iter 26 1037152018 = iter 26 9334368161 := by
  decide +kernel
/-- Cell 9 at j = 3516: u = 675 + 3516*1024 = 3601059, B = 2074210066, arrivals 177/177. -/
theorem cell9_arrivals :
    iter 177 2074210066 = 1 ∧ iter 177 18667890593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2074210066 ↔ P 18667890593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 46, value 308333. -/
theorem cell9_meet : iter 46 2074210066 = iter 46 18667890593 := by
  decide +kernel
/-- Cell 10 at j = 3516: u = 163 + 3516*2048 = 7200931, B = 4147736338, arrivals 70/154. -/
theorem cell10_arrivals :
    iter 70 4147736338 = 1 ∧ iter 154 37329627041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4147736338 ↔ P 37329627041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 153, value 2. -/
theorem cell10_meet : iter 153 4147736338 = iter 153 37329627041 := by
  decide +kernel
/-- Cell 11 at j = 3516: u = 1187 + 3516*4096 = 14402723, B = 8295968530, arrivals 171/122. -/
theorem cell11_arrivals :
    iter 171 8295968530 = 1 ∧ iter 122 74663716769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8295968530 ↔ P 74663716769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8295968530 ≠ iter k 74663716769 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3516: u = 7331 + 3516*8192 = 28810403, B = 16594792210, arrivals 142/142. -/
theorem cell12_arrivals :
    iter 142 16594792210 = 1 ∧ iter 142 149353129889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16594792210 ↔ P 149353129889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 108, value 8930. -/
theorem cell12_meet : iter 108 16594792210 = iter 108 149353129889 := by
  decide +kernel
/-- Cell 13 at j = 3516: u = 3235 + 3516*16384 = 57609379, B = 33183002386, arrivals 173/173. -/
theorem cell13_arrivals :
    iter 173 33183002386 = 1 ∧ iter 173 298647021473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33183002386 ↔ P 298647021473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 36, value 561228446. -/
theorem cell13_meet : iter 36 33183002386 = iter 36 298647021473 := by
  decide +kernel
/-- Cell 14 at j = 3516: u = 11427 + 3516*32768 = 115223715, B = 66368859922, arrivals 247/109. -/
theorem cell14_arrivals :
    iter 247 66368859922 = 1 ∧ iter 109 597319739297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66368859922 ↔ P 597319739297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 246, value 2. -/
theorem cell14_meet : iter 246 66368859922 = iter 246 597319739297 := by
  decide +kernel
/-- Cell 16 at j = 3516: u = 27811 + 3516*131072 = 460876963, B = 265465130770, arrivals 92/92. -/
theorem cell16_arrivals :
    iter 92 265465130770 = 1 ∧ iter 92 2389186176929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265465130770 ↔ P 2389186176929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 591255488. -/
theorem cell16_meet : iter 31 265465130770 = iter 31 2389186176929 := by
  decide +kernel
/-- Cell 17 at j = 3516: u = 224419 + 3516*262144 = 921922723, B = 531027488530, arrivals 147/193. -/
theorem cell17_arrivals :
    iter 147 531027488530 = 1 ∧ iter 193 4779247396769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531027488530 ↔ P 4779247396769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 531027488530 = iter 192 4779247396769 := by
  decide +kernel
/-- Cell 18 at j = 3516: u = 93347 + 3516*524288 = 1843489955, B = 1061850214162, arrivals 113/148. -/
theorem cell18_arrivals :
    iter 113 1061850214162 = 1 ∧ iter 148 9556651927457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1061850214162 ↔ P 9556651927457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1061850214162 ≠ iter k 9556651927457 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3516: u = 409824419 + 3516*452984832 = 1593104493731, B = 917628188389138, arrivals 210/359. -/
theorem cell28_arrivals :
    iter 210 917628188389138 = 1 ∧ iter 359 8258653695502241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 917628188389138 ↔ P 8258653695502241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 917628188389138 ≠ iter k 8258653695502241 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 3516: [5, 11, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 129615634 ≠ iter k 1166540705 ∧
    iter k 8295968530 ≠ iter k 74663716769 ∧
    iter k 1061850214162 ≠ iter k 9556651927457 ∧
    iter k 917628188389138 ≠ iter k 8258653695502241 :=
  ⟨cell5_never_meet k, cell11_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3516
