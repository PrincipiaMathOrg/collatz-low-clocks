set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1443.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1443, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1443 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1443.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1443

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










/-- Cell 0 at j = 1443: u = 0 + 1443*2 = 2886, B = 1662418, arrivals 116/92. -/
theorem cell0_arrivals :
    iter 116 1662418 = 1 ∧ iter 92 14961761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1662418 ↔ P 14961761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 115, value 2. -/
theorem cell0_meet : iter 115 1662418 = iter 115 14961761 := by
  decide +kernel
/-- Cell 1 at j = 1443: u = 1 + 1443*4 = 5773, B = 3325330, arrivals 136/136. -/
theorem cell1_arrivals :
    iter 136 3325330 = 1 ∧ iter 136 29927969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3325330 ↔ P 29927969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 40, value 31637. -/
theorem cell1_meet : iter 40 3325330 = iter 40 29927969 := by
  decide +kernel
/-- Cell 2 at j = 1443: u = 7 + 1443*8 = 11551, B = 6653458, arrivals 118/137. -/
theorem cell2_arrivals :
    iter 118 6653458 = 1 ∧ iter 137 59881121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6653458 ↔ P 59881121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6653458 ≠ iter k 59881121 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1443: u = 11 + 1443*16 = 23099, B = 13305106, arrivals 138/95. -/
theorem cell3_arrivals :
    iter 138 13305106 = 1 ∧ iter 95 119745953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13305106 ↔ P 119745953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13305106 ≠ iter k 119745953 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1443: u = 19 + 1443*32 = 46195, B = 26608402, arrivals 120/112. -/
theorem cell4_arrivals :
    iter 120 26608402 = 1 ∧ iter 112 239475617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26608402 ↔ P 239475617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 119, value 2. -/
theorem cell4_meet : iter 119 26608402 = iter 119 239475617 := by
  decide +kernel
/-- Cell 5 at j = 1443: u = 3 + 1443*64 = 92355, B = 53196562, arrivals 97/132. -/
theorem cell5_arrivals :
    iter 97 53196562 = 1 ∧ iter 132 478769057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53196562 ↔ P 478769057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 53196562 ≠ iter k 478769057 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1443: u = 99 + 1443*128 = 184803, B = 106446610, arrivals 160/198. -/
theorem cell6_arrivals :
    iter 160 106446610 = 1 ∧ iter 198 958019489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106446610 ↔ P 958019489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 197, value 2. -/
theorem cell6_meet : iter 197 106446610 = iter 197 958019489 := by
  decide +kernel
/-- Cell 7 at j = 1443: u = 35 + 1443*256 = 369443, B = 212799250, arrivals 77/183. -/
theorem cell7_arrivals :
    iter 77 212799250 = 1 ∧ iter 183 1915193249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212799250 ↔ P 1915193249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 182, value 2. -/
theorem cell7_meet : iter 182 212799250 = iter 182 1915193249 := by
  decide +kernel
/-- Cell 8 at j = 1443: u = 419 + 1443*512 = 739235, B = 425799442, arrivals 100/162. -/
theorem cell8_arrivals :
    iter 100 425799442 = 1 ∧ iter 162 3832194977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425799442 ↔ P 3832194977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 161, value 2. -/
theorem cell8_meet : iter 161 425799442 = iter 161 3832194977 := by
  decide +kernel
/-- Cell 9 at j = 1443: u = 675 + 1443*1024 = 1478307, B = 851504914, arrivals 117/201. -/
theorem cell9_arrivals :
    iter 117 851504914 = 1 ∧ iter 201 7663544225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 851504914 ↔ P 7663544225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 200, value 2. -/
theorem cell9_meet : iter 200 851504914 = iter 200 7663544225 := by
  decide +kernel
/-- Cell 10 at j = 1443: u = 163 + 1443*2048 = 2955427, B = 1702326034, arrivals 137/183. -/
theorem cell10_arrivals :
    iter 137 1702326034 = 1 ∧ iter 183 15320934305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1702326034 ↔ P 15320934305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 1702326034 = iter 182 15320934305 := by
  decide +kernel
/-- Cell 11 at j = 1443: u = 1187 + 1443*4096 = 5911715, B = 3405147922, arrivals 81/303. -/
theorem cell11_arrivals :
    iter 81 3405147922 = 1 ∧ iter 303 30646331297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3405147922 ↔ P 30646331297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 302, value 2. -/
theorem cell11_meet : iter 302 3405147922 = iter 302 30646331297 := by
  decide +kernel
/-- Cell 12 at j = 1443: u = 7331 + 1443*8192 = 11828387, B = 6813150994, arrivals 104/212. -/
theorem cell12_arrivals :
    iter 104 6813150994 = 1 ∧ iter 212 61318358945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6813150994 ↔ P 61318358945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 211, value 2. -/
theorem cell12_meet : iter 211 6813150994 = iter 211 61318358945 := by
  decide +kernel
/-- Cell 13 at j = 1443: u = 3235 + 1443*16384 = 23645347, B = 13619719954, arrivals 105/205. -/
theorem cell13_arrivals :
    iter 105 13619719954 = 1 ∧ iter 205 122577479585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13619719954 ↔ P 122577479585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 204, value 2. -/
theorem cell13_meet : iter 204 13619719954 = iter 204 122577479585 := by
  decide +kernel
/-- Cell 14 at j = 1443: u = 11427 + 1443*32768 = 47295651, B = 27242295058, arrivals 176/130. -/
theorem cell14_arrivals :
    iter 176 27242295058 = 1 ∧ iter 130 245180655521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27242295058 ↔ P 245180655521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 175, value 2. -/
theorem cell14_meet : iter 175 27242295058 = iter 175 245180655521 := by
  decide +kernel
/-- Cell 16 at j = 1443: u = 27811 + 1443*131072 = 189164707, B = 108958871314, arrivals 170/170. -/
theorem cell16_arrivals :
    iter 170 108958871314 = 1 ∧ iter 170 980629841825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108958871314 ↔ P 980629841825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 323570585. -/
theorem cell16_meet : iter 29 108958871314 = iter 29 980629841825 := by
  decide +kernel
/-- Cell 17 at j = 1443: u = 224419 + 1443*262144 = 378498211, B = 218014969618, arrivals 179/179. -/
theorem cell17_arrivals :
    iter 179 218014969618 = 1 ∧ iter 179 1962134726561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218014969618 ↔ P 1962134726561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 69, value 684380. -/
theorem cell17_meet : iter 69 218014969618 = iter 69 1962134726561 := by
  decide +kernel
/-- Cell 18 at j = 1443: u = 93347 + 1443*524288 = 756640931, B = 435825176338, arrivals 110/210. -/
theorem cell18_arrivals :
    iter 110 435825176338 = 1 ∧ iter 210 3922426587041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435825176338 ↔ P 3922426587041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 435825176338 = iter 209 3922426587041 := by
  decide +kernel
/-- Cell 28 at j = 1443: u = 409824419 + 1443*452984832 = 654066936995, B = 376742555709202, arrivals 177/250. -/
theorem cell28_arrivals :
    iter 177 376742555709202 = 1 ∧ iter 250 3390683001382817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376742555709202 ↔ P 3390683001382817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 376742555709202 ≠ iter k 3390683001382817 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 1443: [2, 3, 5, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6653458 ≠ iter k 59881121 ∧
    iter k 13305106 ≠ iter k 119745953 ∧
    iter k 53196562 ≠ iter k 478769057 ∧
    iter k 376742555709202 ≠ iter k 3390683001382817 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1443
