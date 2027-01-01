set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1555.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1555, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1555 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1555.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1555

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










/-- Cell 0 at j = 1555: u = 0 + 1555*2 = 3110, B = 1791442, arrivals 170/170. -/
theorem cell0_arrivals :
    iter 170 1791442 = 1 ∧ iter 170 16122977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1791442 ↔ P 16122977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 24, value 56747. -/
theorem cell0_meet : iter 24 1791442 = iter 24 16122977 := by
  decide +kernel
/-- Cell 1 at j = 1555: u = 1 + 1555*4 = 6221, B = 3583378, arrivals 68/68. -/
theorem cell1_arrivals :
    iter 68 3583378 = 1 ∧ iter 68 32250401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3583378 ↔ P 32250401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 37, value 3368. -/
theorem cell1_meet : iter 37 3583378 = iter 37 32250401 := by
  decide +kernel
/-- Cell 2 at j = 1555: u = 7 + 1555*8 = 12447, B = 7169554, arrivals 96/210. -/
theorem cell2_arrivals :
    iter 96 7169554 = 1 ∧ iter 210 64525985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7169554 ↔ P 64525985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 209, value 2. -/
theorem cell2_meet : iter 209 7169554 = iter 209 64525985 := by
  decide +kernel
/-- Cell 3 at j = 1555: u = 11 + 1555*16 = 24891, B = 14337298, arrivals 219/97. -/
theorem cell3_arrivals :
    iter 219 14337298 = 1 ∧ iter 97 129035681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14337298 ↔ P 129035681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 218, value 2. -/
theorem cell3_meet : iter 218 14337298 = iter 218 129035681 := by
  decide +kernel
/-- Cell 4 at j = 1555: u = 19 + 1555*32 = 49779, B = 28672786, arrivals 239/212. -/
theorem cell4_arrivals :
    iter 239 28672786 = 1 ∧ iter 212 258055073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28672786 ↔ P 258055073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28672786 ≠ iter k 258055073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1555: u = 3 + 1555*64 = 99523, B = 57325330, arrivals 137/167. -/
theorem cell5_arrivals :
    iter 137 57325330 = 1 ∧ iter 167 515927969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57325330 ↔ P 515927969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 166, value 2. -/
theorem cell5_meet : iter 166 57325330 = iter 166 515927969 := by
  decide +kernel
/-- Cell 6 at j = 1555: u = 99 + 1555*128 = 199139, B = 114704146, arrivals 138/92. -/
theorem cell6_arrivals :
    iter 138 114704146 = 1 ∧ iter 92 1032337313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114704146 ↔ P 1032337313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 137, value 2. -/
theorem cell6_meet : iter 137 114704146 = iter 137 1032337313 := by
  decide +kernel
/-- Cell 7 at j = 1555: u = 35 + 1555*256 = 398115, B = 229314322, arrivals 242/242. -/
theorem cell7_arrivals :
    iter 242 229314322 = 1 ∧ iter 242 2063828897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229314322 ↔ P 2063828897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 77480975. -/
theorem cell7_meet : iter 19 229314322 = iter 19 2063828897 := by
  decide +kernel
/-- Cell 8 at j = 1555: u = 419 + 1555*512 = 796579, B = 458829586, arrivals 178/140. -/
theorem cell8_arrivals :
    iter 178 458829586 = 1 ∧ iter 140 4129466273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458829586 ↔ P 4129466273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 177, value 2. -/
theorem cell8_meet : iter 177 458829586 = iter 177 4129466273 := by
  decide +kernel
/-- Cell 9 at j = 1555: u = 675 + 1555*1024 = 1592995, B = 917565202, arrivals 76/190. -/
theorem cell9_arrivals :
    iter 76 917565202 = 1 ∧ iter 190 8258086817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 917565202 ↔ P 8258086817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 189, value 2. -/
theorem cell9_meet : iter 189 917565202 = iter 189 8258086817 := by
  decide +kernel
/-- Cell 10 at j = 1555: u = 163 + 1555*2048 = 3184803, B = 1834446610, arrivals 245/172. -/
theorem cell10_arrivals :
    iter 245 1834446610 = 1 ∧ iter 172 16510019489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1834446610 ↔ P 16510019489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1834446610 ≠ iter k 16510019489 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1555: u = 1187 + 1555*4096 = 6370467, B = 3669389074, arrivals 154/219. -/
theorem cell11_arrivals :
    iter 154 3669389074 = 1 ∧ iter 219 33024501665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3669389074 ↔ P 33024501665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3669389074 ≠ iter k 33024501665 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1555: u = 7331 + 1555*8192 = 12745891, B = 7341633298, arrivals 182/136. -/
theorem cell12_arrivals :
    iter 182 7341633298 = 1 ∧ iter 136 66074699681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7341633298 ↔ P 66074699681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 181, value 2. -/
theorem cell12_meet : iter 181 7341633298 = iter 181 66074699681 := by
  decide +kernel
/-- Cell 13 at j = 1555: u = 3235 + 1555*16384 = 25480355, B = 14676684562, arrivals 248/110. -/
theorem cell13_arrivals :
    iter 248 14676684562 = 1 ∧ iter 110 132090161057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14676684562 ↔ P 132090161057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 247, value 2. -/
theorem cell13_meet : iter 247 14676684562 = iter 247 132090161057 := by
  decide +kernel
/-- Cell 14 at j = 1555: u = 11427 + 1555*32768 = 50965667, B = 29356224274, arrivals 184/184. -/
theorem cell14_arrivals :
    iter 184 29356224274 = 1 ∧ iter 184 264206018465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29356224274 ↔ P 264206018465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 91, value 1298. -/
theorem cell14_meet : iter 91 29356224274 = iter 91 264206018465 := by
  decide +kernel
/-- Cell 16 at j = 1555: u = 27811 + 1555*131072 = 203844771, B = 117414588178, arrivals 148/148. -/
theorem cell16_arrivals :
    iter 148 117414588178 = 1 ∧ iter 148 1056731293601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117414588178 ↔ P 1056731293601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 62, value 194150. -/
theorem cell16_meet : iter 62 117414588178 = iter 62 1056731293601 := by
  decide +kernel
/-- Cell 17 at j = 1555: u = 224419 + 1555*262144 = 407858339, B = 234926403346, arrivals 163/225. -/
theorem cell17_arrivals :
    iter 163 234926403346 = 1 ∧ iter 225 2114337630113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234926403346 ↔ P 2114337630113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 224, value 2. -/
theorem cell17_meet : iter 224 234926403346 = iter 224 2114337630113 := by
  decide +kernel
/-- Cell 18 at j = 1555: u = 93347 + 1555*524288 = 815361187, B = 469648043794, arrivals 112/199. -/
theorem cell18_arrivals :
    iter 112 469648043794 = 1 ∧ iter 199 4226832394145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469648043794 ↔ P 4226832394145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 469648043794 ≠ iter k 4226832394145 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1555: u = 409824419 + 1555*452984832 = 704801238179, B = 405965513191186, arrivals 155/155. -/
theorem cell28_arrivals :
    iter 155 405965513191186 = 1 ∧ iter 155 3653689618720673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405965513191186 ↔ P 3653689618720673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 128, value 209. -/
theorem cell28_meet : iter 128 405965513191186 = iter 128 3653689618720673 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1555: [4, 10, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 28672786 ≠ iter k 258055073 ∧
    iter k 1834446610 ≠ iter k 16510019489 ∧
    iter k 3669389074 ≠ iter k 33024501665 ∧
    iter k 469648043794 ≠ iter k 4226832394145 :=
  ⟨cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1555
