set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1812.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1812, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1812 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1812.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1812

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










/-- Cell 0 at j = 1812: u = 0 + 1812*2 = 3624, B = 2087506, arrivals 121/148. -/
theorem cell0_arrivals :
    iter 121 2087506 = 1 ∧ iter 148 18787553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2087506 ↔ P 18787553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2087506 ≠ iter k 18787553 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1812: u = 1 + 1812*4 = 7249, B = 4175506, arrivals 119/149. -/
theorem cell1_arrivals :
    iter 119 4175506 = 1 ∧ iter 149 37579553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4175506 ↔ P 37579553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 148, value 2. -/
theorem cell1_meet : iter 148 4175506 = iter 148 37579553 := by
  decide +kernel
/-- Cell 2 at j = 1812: u = 7 + 1812*8 = 14503, B = 8353810, arrivals 150/120. -/
theorem cell2_arrivals :
    iter 150 8353810 = 1 ∧ iter 120 75184289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8353810 ↔ P 75184289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 149, value 2. -/
theorem cell2_meet : iter 149 8353810 = iter 149 75184289 := by
  decide +kernel
/-- Cell 3 at j = 1812: u = 11 + 1812*16 = 29003, B = 16705810, arrivals 94/140. -/
theorem cell3_arrivals :
    iter 94 16705810 = 1 ∧ iter 140 150352289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16705810 ↔ P 150352289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 139, value 2. -/
theorem cell3_meet : iter 139 16705810 = iter 139 150352289 := by
  decide +kernel
/-- Cell 4 at j = 1812: u = 19 + 1812*32 = 58003, B = 33409810, arrivals 114/114. -/
theorem cell4_arrivals :
    iter 114 33409810 = 1 ∧ iter 114 300688289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33409810 ↔ P 300688289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 176384. -/
theorem cell4_meet : iter 25 33409810 = iter 25 300688289 := by
  decide +kernel
/-- Cell 5 at j = 1812: u = 3 + 1812*64 = 115971, B = 66799378, arrivals 96/77. -/
theorem cell5_arrivals :
    iter 96 66799378 = 1 ∧ iter 77 601194401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66799378 ↔ P 601194401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 66799378 ≠ iter k 601194401 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1812: u = 99 + 1812*128 = 232035, B = 133652242, arrivals 154/200. -/
theorem cell6_arrivals :
    iter 154 133652242 = 1 ∧ iter 200 1202870177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133652242 ↔ P 1202870177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 199, value 2. -/
theorem cell6_meet : iter 199 133652242 = iter 199 1202870177 := by
  decide +kernel
/-- Cell 7 at j = 1812: u = 35 + 1812*256 = 463907, B = 267210514, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 267210514 = 1 ∧ iter 125 2404894625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267210514 ↔ P 2404894625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 26751224. -/
theorem cell7_meet : iter 16 267210514 = iter 16 2404894625 := by
  decide +kernel
/-- Cell 8 at j = 1812: u = 419 + 1812*512 = 928163, B = 534621970, arrivals 129/129. -/
theorem cell8_arrivals :
    iter 129 534621970 = 1 ∧ iter 129 4811597729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534621970 ↔ P 4811597729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 70, value 67970. -/
theorem cell8_meet : iter 70 534621970 = iter 70 4811597729 := by
  decide +kernel
/-- Cell 9 at j = 1812: u = 675 + 1812*1024 = 1856163, B = 1069149970, arrivals 146/100. -/
theorem cell9_arrivals :
    iter 146 1069149970 = 1 ∧ iter 100 9622349729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1069149970 ↔ P 9622349729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 145, value 2. -/
theorem cell9_meet : iter 145 1069149970 = iter 145 9622349729 := by
  decide +kernel
/-- Cell 10 at j = 1812: u = 163 + 1812*2048 = 3711139, B = 2137616146, arrivals 204/101. -/
theorem cell10_arrivals :
    iter 204 2137616146 = 1 ∧ iter 101 19238545313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2137616146 ↔ P 19238545313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2137616146 ≠ iter k 19238545313 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1812: u = 1187 + 1812*4096 = 7423139, B = 4275728146, arrivals 159/159. -/
theorem cell11_arrivals :
    iter 159 4275728146 = 1 ∧ iter 159 38481553313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4275728146 ↔ P 38481553313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 21426950. -/
theorem cell11_meet : iter 33 4275728146 = iter 33 38481553313 := by
  decide +kernel
/-- Cell 12 at j = 1812: u = 7331 + 1812*8192 = 14851235, B = 8554311442, arrivals 130/190. -/
theorem cell12_arrivals :
    iter 130 8554311442 = 1 ∧ iter 190 76988802977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8554311442 ↔ P 76988802977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 189, value 2. -/
theorem cell12_meet : iter 189 8554311442 = iter 189 76988802977 := by
  decide +kernel
/-- Cell 13 at j = 1812: u = 3235 + 1812*16384 = 29691043, B = 17102040850, arrivals 234/207. -/
theorem cell13_arrivals :
    iter 234 17102040850 = 1 ∧ iter 207 153918367649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17102040850 ↔ P 153918367649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17102040850 ≠ iter k 153918367649 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1812: u = 11427 + 1812*32768 = 59387043, B = 34206936850, arrivals 208/311. -/
theorem cell14_arrivals :
    iter 208 34206936850 = 1 ∧ iter 311 307862431649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34206936850 ↔ P 307862431649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 34206936850 ≠ iter k 307862431649 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1812: u = 27811 + 1812*131072 = 237530275, B = 136817438482, arrivals 172/191. -/
theorem cell16_arrivals :
    iter 172 136817438482 = 1 ∧ iter 191 1231356946337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136817438482 ↔ P 1231356946337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 136817438482 ≠ iter k 1231356946337 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1812: u = 224419 + 1812*262144 = 475229347, B = 273732103954, arrivals 89/195. -/
theorem cell17_arrivals :
    iter 89 273732103954 = 1 ∧ iter 195 2463588935585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273732103954 ↔ P 2463588935585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 194, value 2. -/
theorem cell17_meet : iter 194 273732103954 = iter 194 2463588935585 := by
  decide +kernel
/-- Cell 18 at j = 1812: u = 93347 + 1812*524288 = 950103203, B = 547259445010, arrivals 139/334. -/
theorem cell18_arrivals :
    iter 139 547259445010 = 1 ∧ iter 334 4925335005089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547259445010 ↔ P 4925335005089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 547259445010 ≠ iter k 4925335005089 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1812: u = 409824419 + 1812*452984832 = 821218340003, B = 473021763841810, arrivals 431/255. -/
theorem cell28_arrivals :
    iter 431 473021763841810 = 1 ∧ iter 255 4257195874576289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473021763841810 ↔ P 4257195874576289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 430, value 2. -/
theorem cell28_meet : iter 430 473021763841810 = iter 430 4257195874576289 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1812: [0, 5, 10, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2087506 ≠ iter k 18787553 ∧
    iter k 66799378 ≠ iter k 601194401 ∧
    iter k 2137616146 ≠ iter k 19238545313 ∧
    iter k 17102040850 ≠ iter k 153918367649 ∧
    iter k 34206936850 ≠ iter k 307862431649 ∧
    iter k 136817438482 ≠ iter k 1231356946337 ∧
    iter k 547259445010 ≠ iter k 4925335005089 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1812
