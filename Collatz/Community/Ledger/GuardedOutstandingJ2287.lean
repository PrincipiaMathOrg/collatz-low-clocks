set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2287.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2287, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2287 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2287.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2287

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










/-- Cell 0 at j = 2287: u = 0 + 2287*2 = 4574, B = 2634706, arrivals 123/123. -/
theorem cell0_arrivals :
    iter 123 2634706 = 1 ∧ iter 123 23712353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2634706 ↔ P 23712353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 28, value 46946. -/
theorem cell0_meet : iter 28 2634706 = iter 28 23712353 := by
  decide +kernel
/-- Cell 1 at j = 2287: u = 1 + 2287*4 = 9149, B = 5269906, arrivals 86/154. -/
theorem cell1_arrivals :
    iter 86 5269906 = 1 ∧ iter 154 47429153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5269906 ↔ P 47429153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 153, value 2. -/
theorem cell1_meet : iter 153 5269906 = iter 153 47429153 := by
  decide +kernel
/-- Cell 2 at j = 2287: u = 7 + 2287*8 = 18303, B = 10542610, arrivals 87/101. -/
theorem cell2_arrivals :
    iter 87 10542610 = 1 ∧ iter 101 94883489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10542610 ↔ P 94883489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 100, value 2. -/
theorem cell2_meet : iter 100 10542610 = iter 100 94883489 := by
  decide +kernel
/-- Cell 3 at j = 2287: u = 11 + 2287*16 = 36603, B = 21083410, arrivals 126/69. -/
theorem cell3_arrivals :
    iter 126 21083410 = 1 ∧ iter 69 189750689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21083410 ↔ P 189750689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21083410 ≠ iter k 189750689 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2287: u = 19 + 2287*32 = 73203, B = 42165010, arrivals 119/103. -/
theorem cell4_arrivals :
    iter 119 42165010 = 1 ∧ iter 103 379485089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42165010 ↔ P 379485089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 118, value 2. -/
theorem cell4_meet : iter 118 42165010 = iter 118 379485089 := by
  decide +kernel
/-- Cell 5 at j = 2287: u = 3 + 2287*64 = 146371, B = 84309778, arrivals 120/120. -/
theorem cell5_arrivals :
    iter 120 84309778 = 1 ∧ iter 120 758788001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84309778 ↔ P 758788001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 48, value 2284085. -/
theorem cell5_meet : iter 48 84309778 = iter 48 758788001 := by
  decide +kernel
/-- Cell 6 at j = 2287: u = 99 + 2287*128 = 292835, B = 168673042, arrivals 105/121. -/
theorem cell6_arrivals :
    iter 105 168673042 = 1 ∧ iter 121 1518057377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168673042 ↔ P 1518057377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 120, value 2. -/
theorem cell6_meet : iter 120 168673042 = iter 120 1518057377 := by
  decide +kernel
/-- Cell 7 at j = 2287: u = 35 + 2287*256 = 585507, B = 337252114, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 337252114 = 1 ∧ iter 157 3035269025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337252114 ↔ P 3035269025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 75967409. -/
theorem cell7_meet : iter 18 337252114 = iter 18 3035269025 := by
  decide +kernel
/-- Cell 8 at j = 2287: u = 419 + 2287*512 = 1171363, B = 674705170, arrivals 123/299. -/
theorem cell8_arrivals :
    iter 123 674705170 = 1 ∧ iter 299 6072346529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 674705170 ↔ P 6072346529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 298, value 2. -/
theorem cell8_meet : iter 298 674705170 = iter 298 6072346529 := by
  decide +kernel
/-- Cell 9 at j = 2287: u = 675 + 2287*1024 = 2342563, B = 1349316370, arrivals 94/94. -/
theorem cell9_arrivals :
    iter 94 1349316370 = 1 ∧ iter 94 12143847329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1349316370 ↔ P 12143847329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 3803528. -/
theorem cell9_meet : iter 37 1349316370 = iter 37 12143847329 := by
  decide +kernel
/-- Cell 10 at j = 2287: u = 163 + 2287*2048 = 4683939, B = 2697948946, arrivals 125/160. -/
theorem cell10_arrivals :
    iter 125 2697948946 = 1 ∧ iter 160 24281540513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2697948946 ↔ P 24281540513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2697948946 ≠ iter k 24281540513 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2287: u = 1187 + 2287*4096 = 9368739, B = 5396393746, arrivals 126/126. -/
theorem cell11_arrivals :
    iter 126 5396393746 = 1 ∧ iter 126 48567543713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5396393746 ↔ P 48567543713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 93, value 130394. -/
theorem cell11_meet : iter 93 5396393746 = iter 93 48567543713 := by
  decide +kernel
/-- Cell 12 at j = 2287: u = 7331 + 2287*8192 = 18742435, B = 10795642642, arrivals 143/303. -/
theorem cell12_arrivals :
    iter 143 10795642642 = 1 ∧ iter 303 97160783777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10795642642 ↔ P 97160783777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 302, value 2. -/
theorem cell12_meet : iter 302 10795642642 = iter 302 97160783777 := by
  decide +kernel
/-- Cell 13 at j = 2287: u = 3235 + 2287*16384 = 37473443, B = 21584703250, arrivals 144/201. -/
theorem cell13_arrivals :
    iter 144 21584703250 = 1 ∧ iter 201 194262329249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21584703250 ↔ P 194262329249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21584703250 ≠ iter k 194262329249 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2287: u = 11427 + 2287*32768 = 74951843, B = 43172261650, arrivals 175/164. -/
theorem cell14_arrivals :
    iter 175 43172261650 = 1 ∧ iter 164 388550354849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43172261650 ↔ P 388550354849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 43172261650 ≠ iter k 388550354849 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2287: u = 27811 + 2287*131072 = 299789475, B = 172678737682, arrivals 131/204. -/
theorem cell16_arrivals :
    iter 131 172678737682 = 1 ∧ iter 204 1554108639137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172678737682 ↔ P 1554108639137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 172678737682 ≠ iter k 1554108639137 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2287: u = 224419 + 2287*262144 = 599747747, B = 345454702354, arrivals 116/224. -/
theorem cell17_arrivals :
    iter 116 345454702354 = 1 ∧ iter 224 3109092321185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345454702354 ↔ P 3109092321185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 223, value 2. -/
theorem cell17_meet : iter 223 345454702354 = iter 223 3109092321185 := by
  decide +kernel
/-- Cell 18 at j = 2287: u = 93347 + 2287*524288 = 1199140003, B = 690704641810, arrivals 244/171. -/
theorem cell18_arrivals :
    iter 244 690704641810 = 1 ∧ iter 171 6216341776289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 690704641810 ↔ P 6216341776289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 690704641810 ≠ iter k 6216341776289 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2287: u = 409824419 + 2287*452984832 = 1036386135203, B = 596958413877010, arrivals 306/211. -/
theorem cell28_arrivals :
    iter 306 596958413877010 = 1 ∧ iter 211 5372625724893089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596958413877010 ↔ P 5372625724893089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 596958413877010 ≠ iter k 5372625724893089 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2287: [3, 10, 13, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 21083410 ≠ iter k 189750689 ∧
    iter k 2697948946 ≠ iter k 24281540513 ∧
    iter k 21584703250 ≠ iter k 194262329249 ∧
    iter k 43172261650 ≠ iter k 388550354849 ∧
    iter k 172678737682 ≠ iter k 1554108639137 ∧
    iter k 690704641810 ≠ iter k 6216341776289 ∧
    iter k 596958413877010 ≠ iter k 5372625724893089 :=
  ⟨cell3_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2287
