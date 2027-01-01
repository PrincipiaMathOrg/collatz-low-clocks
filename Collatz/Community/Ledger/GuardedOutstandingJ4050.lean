set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4050.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4050, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4050 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4050.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4050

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










/-- Cell 0 at j = 4050: u = 0 + 4050*2 = 8100, B = 4665682, arrivals 165/211. -/
theorem cell0_arrivals :
    iter 165 4665682 = 1 ∧ iter 211 41991137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4665682 ↔ P 41991137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 210, value 2. -/
theorem cell0_meet : iter 210 4665682 = iter 210 41991137 := by
  decide +kernel
/-- Cell 1 at j = 4050: u = 1 + 4050*4 = 16201, B = 9331858, arrivals 90/104. -/
theorem cell1_arrivals :
    iter 90 9331858 = 1 ∧ iter 104 83986721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9331858 ↔ P 83986721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 2. -/
theorem cell1_meet : iter 103 9331858 = iter 103 83986721 := by
  decide +kernel
/-- Cell 2 at j = 4050: u = 7 + 4050*8 = 32407, B = 18666514, arrivals 56/105. -/
theorem cell2_arrivals :
    iter 56 18666514 = 1 ∧ iter 105 167998625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18666514 ↔ P 167998625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18666514 ≠ iter k 167998625 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4050: u = 11 + 4050*16 = 64811, B = 37331218, arrivals 130/92. -/
theorem cell3_arrivals :
    iter 130 37331218 = 1 ∧ iter 92 335980961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37331218 ↔ P 335980961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 129, value 2. -/
theorem cell3_meet : iter 129 37331218 = iter 129 335980961 := by
  decide +kernel
/-- Cell 4 at j = 4050: u = 19 + 4050*32 = 129619, B = 74660626, arrivals 58/123. -/
theorem cell4_arrivals :
    iter 58 74660626 = 1 ∧ iter 123 671945633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74660626 ↔ P 671945633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 74660626 ≠ iter k 671945633 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4050: u = 3 + 4050*64 = 259203, B = 149301010, arrivals 197/108. -/
theorem cell5_arrivals :
    iter 197 149301010 = 1 ∧ iter 108 1343709089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149301010 ↔ P 1343709089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 149301010 ≠ iter k 1343709089 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4050: u = 99 + 4050*128 = 518499, B = 298655506, arrivals 141/179. -/
theorem cell6_arrivals :
    iter 141 298655506 = 1 ∧ iter 179 2687899553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298655506 ↔ P 2687899553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 178, value 2. -/
theorem cell6_meet : iter 178 298655506 = iter 178 2687899553 := by
  decide +kernel
/-- Cell 7 at j = 4050: u = 35 + 4050*256 = 1036835, B = 597217042, arrivals 191/96. -/
theorem cell7_arrivals :
    iter 191 597217042 = 1 ∧ iter 96 5374953377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597217042 ↔ P 5374953377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 597217042 ≠ iter k 5374953377 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4050: u = 419 + 4050*512 = 2074019, B = 1194635026, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 1194635026 = 1 ∧ iter 135 10751715233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1194635026 ↔ P 10751715233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 201822293. -/
theorem cell8_meet : iter 20 1194635026 = iter 20 10751715233 := by
  decide +kernel
/-- Cell 9 at j = 4050: u = 675 + 4050*1024 = 4147875, B = 2389176082, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 2389176082 = 1 ∧ iter 112 21502584737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2389176082 ↔ P 21502584737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 113520575. -/
theorem cell9_meet : iter 25 2389176082 = iter 25 21502584737 := by
  decide +kernel
/-- Cell 10 at j = 4050: u = 163 + 4050*2048 = 8294563, B = 4777668370, arrivals 175/113. -/
theorem cell10_arrivals :
    iter 175 4777668370 = 1 ∧ iter 113 42999015329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4777668370 ↔ P 42999015329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 4777668370 = iter 174 42999015329 := by
  decide +kernel
/-- Cell 11 at j = 4050: u = 1187 + 4050*4096 = 16589987, B = 9555832594, arrivals 92/114. -/
theorem cell11_arrivals :
    iter 92 9555832594 = 1 ∧ iter 114 86002493345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9555832594 ↔ P 86002493345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 113, value 2. -/
theorem cell11_meet : iter 113 9555832594 = iter 113 86002493345 := by
  decide +kernel
/-- Cell 12 at j = 4050: u = 7331 + 4050*8192 = 33184931, B = 19114520338, arrivals 115/115. -/
theorem cell12_arrivals :
    iter 115 19114520338 = 1 ∧ iter 115 172030683041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19114520338 ↔ P 172030683041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 103, value 452. -/
theorem cell12_meet : iter 103 19114520338 = iter 103 172030683041 := by
  decide +kernel
/-- Cell 13 at j = 4050: u = 3235 + 4050*16384 = 66358435, B = 38222458642, arrivals 197/197. -/
theorem cell13_arrivals :
    iter 197 38222458642 = 1 ∧ iter 197 344002127777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38222458642 ↔ P 344002127777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 91, value 136829. -/
theorem cell13_meet : iter 91 38222458642 = iter 91 344002127777 := by
  decide +kernel
/-- Cell 14 at j = 4050: u = 11427 + 4050*32768 = 132721827, B = 76447772434, arrivals 141/103. -/
theorem cell14_arrivals :
    iter 141 76447772434 = 1 ∧ iter 103 688029951905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76447772434 ↔ P 688029951905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 140, value 2. -/
theorem cell14_meet : iter 140 76447772434 = iter 140 688029951905 := by
  decide +kernel
/-- Cell 16 at j = 4050: u = 27811 + 4050*131072 = 530869411, B = 305780780818, arrivals 119/208. -/
theorem cell16_arrivals :
    iter 119 305780780818 = 1 ∧ iter 208 2752027027361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305780780818 ↔ P 2752027027361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 305780780818 ≠ iter k 2752027027361 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4050: u = 224419 + 4050*262144 = 1061907619, B = 611658788626, arrivals 190/293. -/
theorem cell17_arrivals :
    iter 190 611658788626 = 1 ∧ iter 293 5504929097633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611658788626 ↔ P 5504929097633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 611658788626 ≠ iter k 5504929097633 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4050: u = 93347 + 4050*524288 = 2123459747, B = 1223112814354, arrivals 99/153. -/
theorem cell18_arrivals :
    iter 99 1223112814354 = 1 ∧ iter 153 11008015329185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1223112814354 ↔ P 11008015329185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 152, value 2. -/
theorem cell18_meet : iter 152 1223112814354 = iter 152 11008015329185 := by
  decide +kernel
/-- Cell 28 at j = 4050: u = 409824419 + 4050*452984832 = 1834998394019, B = 1056959074955026, arrivals 126/299. -/
theorem cell28_arrivals :
    iter 126 1056959074955026 = 1 ∧ iter 299 9512631674595233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1056959074955026 ↔ P 9512631674595233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1056959074955026 ≠ iter k 9512631674595233 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 4050: [2, 4, 5, 7, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18666514 ≠ iter k 167998625 ∧
    iter k 74660626 ≠ iter k 671945633 ∧
    iter k 149301010 ≠ iter k 1343709089 ∧
    iter k 597217042 ≠ iter k 5374953377 ∧
    iter k 305780780818 ≠ iter k 2752027027361 ∧
    iter k 611658788626 ≠ iter k 5504929097633 ∧
    iter k 1056959074955026 ≠ iter k 9512631674595233 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4050
