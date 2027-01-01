set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3068.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3068, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3068 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3068.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3068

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










/-- Cell 0 at j = 3068: u = 0 + 3068*2 = 6136, B = 3534418, arrivals 87/87. -/
theorem cell0_arrivals :
    iter 87 3534418 = 1 ∧ iter 87 31809761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3534418 ↔ P 31809761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 72, value 38. -/
theorem cell0_meet : iter 72 3534418 = iter 72 31809761 := by
  decide +kernel
/-- Cell 1 at j = 3068: u = 1 + 3068*4 = 12273, B = 7069330, arrivals 88/164. -/
theorem cell1_arrivals :
    iter 88 7069330 = 1 ∧ iter 164 63623969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7069330 ↔ P 63623969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 163, value 2. -/
theorem cell1_meet : iter 163 7069330 = iter 163 63623969 := by
  decide +kernel
/-- Cell 2 at j = 3068: u = 7 + 3068*8 = 24551, B = 14141458, arrivals 127/230. -/
theorem cell2_arrivals :
    iter 127 14141458 = 1 ∧ iter 230 127273121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14141458 ↔ P 127273121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14141458 ≠ iter k 127273121 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3068: u = 11 + 3068*16 = 49099, B = 28281106, arrivals 90/258. -/
theorem cell3_arrivals :
    iter 90 28281106 = 1 ∧ iter 258 254529953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28281106 ↔ P 254529953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 257, value 2. -/
theorem cell3_meet : iter 257 28281106 = iter 257 254529953 := by
  decide +kernel
/-- Cell 4 at j = 3068: u = 19 + 3068*32 = 98195, B = 56560402, arrivals 110/110. -/
theorem cell4_arrivals :
    iter 110 56560402 = 1 ∧ iter 110 509043617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56560402 ↔ P 509043617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 3023372. -/
theorem cell4_meet : iter 28 56560402 = iter 28 509043617 := by
  decide +kernel
/-- Cell 5 at j = 3068: u = 3 + 3068*64 = 196355, B = 113100562, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 113100562 = 1 ∧ iter 119 1017905057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113100562 ↔ P 1017905057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 84, value 641. -/
theorem cell5_meet : iter 84 113100562 = iter 84 1017905057 := by
  decide +kernel
/-- Cell 6 at j = 3068: u = 99 + 3068*128 = 392803, B = 226254610, arrivals 234/234. -/
theorem cell6_arrivals :
    iter 234 226254610 = 1 ∧ iter 234 2036291489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226254610 ↔ P 2036291489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 8062787. -/
theorem cell6_meet : iter 27 226254610 = iter 27 2036291489 := by
  decide +kernel
/-- Cell 7 at j = 3068: u = 35 + 3068*256 = 785443, B = 452415250, arrivals 170/170. -/
theorem cell7_arrivals :
    iter 170 452415250 = 1 ∧ iter 170 4071737249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452415250 ↔ P 4071737249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 45292610. -/
theorem cell7_meet : iter 16 452415250 = iter 16 4071737249 := by
  decide +kernel
/-- Cell 8 at j = 3068: u = 419 + 3068*512 = 1571235, B = 905031442, arrivals 190/133. -/
theorem cell8_arrivals :
    iter 190 905031442 = 1 ∧ iter 133 8145282977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 905031442 ↔ P 8145282977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 905031442 ≠ iter k 8145282977 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3068: u = 675 + 3068*1024 = 3142307, B = 1809968914, arrivals 96/123. -/
theorem cell9_arrivals :
    iter 96 1809968914 = 1 ∧ iter 123 16289720225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1809968914 ↔ P 16289720225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1809968914 ≠ iter k 16289720225 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3068: u = 163 + 3068*2048 = 6283427, B = 3619254034, arrivals 97/162. -/
theorem cell10_arrivals :
    iter 97 3619254034 = 1 ∧ iter 162 32573286305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3619254034 ↔ P 32573286305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3619254034 ≠ iter k 32573286305 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3068: u = 1187 + 3068*4096 = 12567715, B = 7239003922, arrivals 98/98. -/
theorem cell11_arrivals :
    iter 98 7239003922 = 1 ∧ iter 98 65151035297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7239003922 ↔ P 65151035297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 193476296. -/
theorem cell11_meet : iter 29 7239003922 = iter 29 65151035297 := by
  decide +kernel
/-- Cell 12 at j = 3068: u = 7331 + 3068*8192 = 25140387, B = 14480862994, arrivals 156/194. -/
theorem cell12_arrivals :
    iter 156 14480862994 = 1 ∧ iter 194 130327766945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14480862994 ↔ P 130327766945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 14480862994 = iter 193 130327766945 := by
  decide +kernel
/-- Cell 13 at j = 3068: u = 3235 + 3068*16384 = 50269347, B = 28955143954, arrivals 195/130. -/
theorem cell13_arrivals :
    iter 195 28955143954 = 1 ∧ iter 130 260596295585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28955143954 ↔ P 260596295585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28955143954 ≠ iter k 260596295585 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3068: u = 11427 + 3068*32768 = 100543651, B = 57913143058, arrivals 120/166. -/
theorem cell14_arrivals :
    iter 120 57913143058 = 1 ∧ iter 166 521218287521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57913143058 ↔ P 521218287521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 57913143058 = iter 165 521218287521 := by
  decide +kernel
/-- Cell 16 at j = 3068: u = 27811 + 3068*131072 = 402156707, B = 231642263314, arrivals 198/271. -/
theorem cell16_arrivals :
    iter 198 231642263314 = 1 ∧ iter 271 2084780369825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231642263314 ↔ P 2084780369825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 231642263314 ≠ iter k 2084780369825 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3068: u = 224419 + 3068*262144 = 804482211, B = 463381753618, arrivals 207/142. -/
theorem cell17_arrivals :
    iter 207 463381753618 = 1 ∧ iter 142 4170435782561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463381753618 ↔ P 4170435782561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 463381753618 ≠ iter k 4170435782561 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3068: u = 93347 + 3068*524288 = 1608608931, B = 926558744338, arrivals 200/170. -/
theorem cell18_arrivals :
    iter 200 926558744338 = 1 ∧ iter 170 8339028699041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 926558744338 ↔ P 8339028699041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 926558744338 = iter 199 8339028699041 := by
  decide +kernel
/-- Cell 28 at j = 3068: u = 409824419 + 3068*452984832 = 1390167288995, B = 800736358461202, arrivals 278/278. -/
theorem cell28_arrivals :
    iter 278 800736358461202 = 1 ∧ iter 278 7206627226150817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 800736358461202 ↔ P 7206627226150817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 423217449983. -/
theorem cell28_meet : iter 41 800736358461202 = iter 41 7206627226150817 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3068: [2, 8, 9, 10, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14141458 ≠ iter k 127273121 ∧
    iter k 905031442 ≠ iter k 8145282977 ∧
    iter k 1809968914 ≠ iter k 16289720225 ∧
    iter k 3619254034 ≠ iter k 32573286305 ∧
    iter k 28955143954 ≠ iter k 260596295585 ∧
    iter k 231642263314 ≠ iter k 2084780369825 ∧
    iter k 463381753618 ≠ iter k 4170435782561 :=
  ⟨cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3068
