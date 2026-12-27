set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3142.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3142, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3142 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3142.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3142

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










/-- Cell 0 at j = 3142: u = 0 + 3142*2 = 6284, B = 3619666, arrivals 133/95. -/
theorem cell0_arrivals :
    iter 133 3619666 = 1 ∧ iter 95 32576993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3619666 ↔ P 32576993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 3619666 = iter 132 32576993 := by
  decide +kernel
/-- Cell 1 at j = 3142: u = 1 + 3142*4 = 12569, B = 7239826, arrivals 115/115. -/
theorem cell1_arrivals :
    iter 115 7239826 = 1 ∧ iter 115 65158433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7239826 ↔ P 65158433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 1160993. -/
theorem cell1_meet : iter 28 7239826 = iter 28 65158433 := by
  decide +kernel
/-- Cell 2 at j = 3142: u = 7 + 3142*8 = 25143, B = 14482450, arrivals 51/116. -/
theorem cell2_arrivals :
    iter 51 14482450 = 1 ∧ iter 116 130342049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14482450 ↔ P 130342049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14482450 ≠ iter k 130342049 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3142: u = 11 + 3142*16 = 50283, B = 28963090, arrivals 136/155. -/
theorem cell3_arrivals :
    iter 136 28963090 = 1 ∧ iter 155 260667809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28963090 ↔ P 260667809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28963090 ≠ iter k 260667809 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3142: u = 19 + 3142*32 = 100563, B = 57924370, arrivals 156/99. -/
theorem cell4_arrivals :
    iter 156 57924370 = 1 ∧ iter 99 521319329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57924370 ↔ P 521319329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57924370 ≠ iter k 521319329 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3142: u = 3 + 3142*64 = 201091, B = 115828498, arrivals 157/157. -/
theorem cell5_arrivals :
    iter 157 115828498 = 1 ∧ iter 157 1042456481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115828498 ↔ P 1042456481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 4892033. -/
theorem cell5_meet : iter 22 115828498 = iter 22 1042456481 := by
  decide +kernel
/-- Cell 6 at j = 3142: u = 99 + 3142*128 = 402275, B = 231710482, arrivals 101/177. -/
theorem cell6_arrivals :
    iter 101 231710482 = 1 ∧ iter 177 2085394337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231710482 ↔ P 2085394337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 176, value 2. -/
theorem cell6_meet : iter 176 231710482 = iter 176 2085394337 := by
  decide +kernel
/-- Cell 7 at j = 3142: u = 35 + 3142*256 = 804387, B = 463326994, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 463326994 = 1 ∧ iter 94 4169942945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463326994 ↔ P 4169942945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 37, value 145118. -/
theorem cell7_meet : iter 37 463326994 = iter 37 4169942945 := by
  decide +kernel
/-- Cell 8 at j = 3142: u = 419 + 3142*512 = 1609123, B = 926854930, arrivals 122/179. -/
theorem cell8_arrivals :
    iter 122 926854930 = 1 ∧ iter 179 8341694369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 926854930 ↔ P 8341694369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 926854930 ≠ iter k 8341694369 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3142: u = 675 + 3142*1024 = 3218083, B = 1853615890, arrivals 161/237. -/
theorem cell9_arrivals :
    iter 161 1853615890 = 1 ∧ iter 237 16682543009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1853615890 ↔ P 16682543009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 236, value 2. -/
theorem cell9_meet : iter 236 1853615890 = iter 236 16682543009 := by
  decide +kernel
/-- Cell 10 at j = 3142: u = 163 + 3142*2048 = 6434979, B = 3706547986, arrivals 73/143. -/
theorem cell10_arrivals :
    iter 73 3706547986 = 1 ∧ iter 143 33358931873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3706547986 ↔ P 33358931873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 3706547986 = iter 142 33358931873 := by
  decide +kernel
/-- Cell 11 at j = 3142: u = 1187 + 3142*4096 = 12870819, B = 7413591826, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 7413591826 = 1 ∧ iter 125 66722326433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7413591826 ↔ P 66722326433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 55, value 523037. -/
theorem cell11_meet : iter 55 7413591826 = iter 55 66722326433 := by
  decide +kernel
/-- Cell 12 at j = 3142: u = 7331 + 3142*8192 = 25746595, B = 14830038802, arrivals 126/164. -/
theorem cell12_arrivals :
    iter 126 14830038802 = 1 ∧ iter 164 133470349217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14830038802 ↔ P 133470349217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 14830038802 = iter 163 133470349217 := by
  decide +kernel
/-- Cell 13 at j = 3142: u = 3235 + 3142*16384 = 51481763, B = 29653495570, arrivals 165/195. -/
theorem cell13_arrivals :
    iter 165 29653495570 = 1 ∧ iter 195 266881460129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29653495570 ↔ P 266881460129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 194, value 2. -/
theorem cell13_meet : iter 194 29653495570 = iter 194 266881460129 := by
  decide +kernel
/-- Cell 14 at j = 3142: u = 11427 + 3142*32768 = 102968483, B = 59309846290, arrivals 166/128. -/
theorem cell14_arrivals :
    iter 166 59309846290 = 1 ∧ iter 128 533788616609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59309846290 ↔ P 533788616609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 59309846290 = iter 165 533788616609 := by
  decide +kernel
/-- Cell 16 at j = 3142: u = 27811 + 3142*131072 = 411856035, B = 237229076242, arrivals 168/225. -/
theorem cell16_arrivals :
    iter 168 237229076242 = 1 ∧ iter 225 2135061686177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237229076242 ↔ P 2135061686177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 237229076242 ≠ iter k 2135061686177 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3142: u = 224419 + 3142*262144 = 823880867, B = 474555379474, arrivals 188/169. -/
theorem cell17_arrivals :
    iter 188 474555379474 = 1 ∧ iter 169 4270998415265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474555379474 ↔ P 4270998415265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 474555379474 ≠ iter k 4270998415265 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3142: u = 93347 + 3142*524288 = 1647406243, B = 948905996050, arrivals 132/200. -/
theorem cell18_arrivals :
    iter 132 948905996050 = 1 ∧ iter 200 8540153964449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 948905996050 ↔ P 8540153964449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 948905996050 = iter 199 8540153964449 := by
  decide +kernel
/-- Cell 28 at j = 3142: u = 409824419 + 3142*452984832 = 1423688166563, B = 820044383940370, arrivals 240/259. -/
theorem cell28_arrivals :
    iter 240 820044383940370 = 1 ∧ iter 259 7380399455463329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 820044383940370 ↔ P 7380399455463329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 820044383940370 ≠ iter k 7380399455463329 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3142: [2, 3, 4, 8, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14482450 ≠ iter k 130342049 ∧
    iter k 28963090 ≠ iter k 260667809 ∧
    iter k 57924370 ≠ iter k 521319329 ∧
    iter k 926854930 ≠ iter k 8341694369 ∧
    iter k 237229076242 ≠ iter k 2135061686177 ∧
    iter k 474555379474 ≠ iter k 4270998415265 ∧
    iter k 820044383940370 ≠ iter k 7380399455463329 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3142
