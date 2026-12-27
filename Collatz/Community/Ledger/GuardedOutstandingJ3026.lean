set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3026.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3026, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3026 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3026.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3026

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










/-- Cell 0 at j = 3026: u = 0 + 3026*2 = 6052, B = 3486034, arrivals 125/163. -/
theorem cell0_arrivals :
    iter 125 3486034 = 1 ∧ iter 163 31374305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3486034 ↔ P 31374305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 3486034 = iter 162 31374305 := by
  decide +kernel
/-- Cell 1 at j = 3026: u = 1 + 3026*4 = 12105, B = 6972562, arrivals 99/126. -/
theorem cell1_arrivals :
    iter 99 6972562 = 1 ∧ iter 126 62753057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6972562 ↔ P 62753057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6972562 ≠ iter k 62753057 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3026: u = 7 + 3026*8 = 24215, B = 13947922, arrivals 108/108. -/
theorem cell2_arrivals :
    iter 108 13947922 = 1 ∧ iter 108 125531297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13947922 ↔ P 125531297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 90, value 101. -/
theorem cell2_meet : iter 90 13947922 = iter 90 125531297 := by
  decide +kernel
/-- Cell 3 at j = 3026: u = 11 + 3026*16 = 48427, B = 27894034, arrivals 74/74. -/
theorem cell3_arrivals :
    iter 74 27894034 = 1 ∧ iter 74 251046305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27894034 ↔ P 251046305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 46, value 12440. -/
theorem cell3_meet : iter 46 27894034 = iter 46 251046305 := by
  decide +kernel
/-- Cell 4 at j = 3026: u = 19 + 3026*32 = 96851, B = 55786258, arrivals 129/129. -/
theorem cell4_arrivals :
    iter 129 55786258 = 1 ∧ iter 129 502076321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55786258 ↔ P 502076321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 63, value 47. -/
theorem cell4_meet : iter 63 55786258 = iter 63 502076321 := by
  decide +kernel
/-- Cell 5 at j = 3026: u = 3 + 3026*64 = 193667, B = 111552274, arrivals 92/214. -/
theorem cell5_arrivals :
    iter 92 111552274 = 1 ∧ iter 214 1003970465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111552274 ↔ P 1003970465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 213, value 2. -/
theorem cell5_meet : iter 213 111552274 = iter 213 1003970465 := by
  decide +kernel
/-- Cell 6 at j = 3026: u = 99 + 3026*128 = 387427, B = 223158034, arrivals 131/112. -/
theorem cell6_arrivals :
    iter 131 223158034 = 1 ∧ iter 112 2008422305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223158034 ↔ P 2008422305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 223158034 ≠ iter k 2008422305 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3026: u = 35 + 3026*256 = 774691, B = 446222098, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 446222098 = 1 ∧ iter 178 4015998881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446222098 ↔ P 4015998881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 74, value 95735. -/
theorem cell7_meet : iter 74 446222098 = iter 74 4015998881 := by
  decide +kernel
/-- Cell 8 at j = 3026: u = 419 + 3026*512 = 1549731, B = 892645138, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 892645138 = 1 ∧ iter 114 8033806241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 892645138 ↔ P 8033806241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 150803957. -/
theorem cell8_meet : iter 20 892645138 = iter 20 8033806241 := by
  decide +kernel
/-- Cell 9 at j = 3026: u = 675 + 3026*1024 = 3099299, B = 1785196306, arrivals 340/340. -/
theorem cell9_arrivals :
    iter 340 1785196306 = 1 ∧ iter 340 16066766753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1785196306 ↔ P 16066766753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 84822761. -/
theorem cell9_meet : iter 25 1785196306 = iter 25 16066766753 := by
  decide +kernel
/-- Cell 10 at j = 3026: u = 163 + 3026*2048 = 6197411, B = 3569708818, arrivals 116/135. -/
theorem cell10_arrivals :
    iter 116 3569708818 = 1 ∧ iter 135 32127379361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3569708818 ↔ P 32127379361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3569708818 ≠ iter k 32127379361 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3026: u = 1187 + 3026*4096 = 12395683, B = 7139913490, arrivals 128/117. -/
theorem cell11_arrivals :
    iter 128 7139913490 = 1 ∧ iter 117 64259221409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7139913490 ↔ P 64259221409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7139913490 ≠ iter k 64259221409 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3026: u = 7331 + 3026*8192 = 24796323, B = 14282682130, arrivals 145/148. -/
theorem cell12_arrivals :
    iter 145 14282682130 = 1 ∧ iter 148 128544139169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14282682130 ↔ P 128544139169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14282682130 ≠ iter k 128544139169 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3026: u = 3235 + 3026*16384 = 49581219, B = 28558782226, arrivals 130/176. -/
theorem cell13_arrivals :
    iter 130 28558782226 = 1 ∧ iter 176 257029040033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28558782226 ↔ P 257029040033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 175, value 2. -/
theorem cell13_meet : iter 175 28558782226 = iter 175 257029040033 := by
  decide +kernel
/-- Cell 14 at j = 3026: u = 11427 + 3026*32768 = 99167395, B = 57120419602, arrivals 185/185. -/
theorem cell14_arrivals :
    iter 185 57120419602 = 1 ∧ iter 185 514083776417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57120419602 ↔ P 514083776417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 112, value 17273. -/
theorem cell14_meet : iter 112 57120419602 = iter 112 514083776417 := by
  decide +kernel
/-- Cell 16 at j = 3026: u = 27811 + 3026*131072 = 396651683, B = 228471369490, arrivals 125/125. -/
theorem cell16_arrivals :
    iter 125 228471369490 = 1 ∧ iter 125 2056242325409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228471369490 ↔ P 2056242325409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 100, value 43130. -/
theorem cell16_meet : iter 100 228471369490 = iter 100 2056242325409 := by
  decide +kernel
/-- Cell 17 at j = 3026: u = 224419 + 3026*262144 = 793472163, B = 457039965970, arrivals 123/264. -/
theorem cell17_arrivals :
    iter 123 457039965970 = 1 ∧ iter 264 4113359693729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457039965970 ↔ P 4113359693729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 457039965970 ≠ iter k 4113359693729 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3026: u = 93347 + 3026*524288 = 1586588835, B = 913875169042, arrivals 208/227. -/
theorem cell18_arrivals :
    iter 208 913875169042 = 1 ∧ iter 227 8224876521377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 913875169042 ↔ P 8224876521377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 913875169042 ≠ iter k 8224876521377 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3026: u = 409824419 + 3026*452984832 = 1371141926051, B = 789777749405458, arrivals 213/213. -/
theorem cell28_arrivals :
    iter 213 789777749405458 = 1 ∧ iter 213 7107999744649121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 789777749405458 ↔ P 7107999744649121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 132076017497. -/
theorem cell28_meet : iter 49 789777749405458 = iter 49 7107999744649121 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3026: [1, 6, 10, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6972562 ≠ iter k 62753057 ∧
    iter k 223158034 ≠ iter k 2008422305 ∧
    iter k 3569708818 ≠ iter k 32127379361 ∧
    iter k 7139913490 ≠ iter k 64259221409 ∧
    iter k 14282682130 ≠ iter k 128544139169 ∧
    iter k 457039965970 ≠ iter k 4113359693729 ∧
    iter k 913875169042 ≠ iter k 8224876521377 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3026
