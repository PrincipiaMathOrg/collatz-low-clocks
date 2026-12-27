set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2938.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2938, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2938 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2938.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2938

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










/-- Cell 0 at j = 2938: u = 0 + 2938*2 = 5876, B = 3384658, arrivals 74/144. -/
theorem cell0_arrivals :
    iter 74 3384658 = 1 ∧ iter 144 30461921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3384658 ↔ P 30461921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 143, value 2. -/
theorem cell0_meet : iter 143 3384658 = iter 143 30461921 := by
  decide +kernel
/-- Cell 1 at j = 2938: u = 1 + 2938*4 = 11753, B = 6769810, arrivals 107/99. -/
theorem cell1_arrivals :
    iter 107 6769810 = 1 ∧ iter 99 60928289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6769810 ↔ P 60928289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 6769810 = iter 106 60928289 := by
  decide +kernel
/-- Cell 2 at j = 2938: u = 7 + 2938*8 = 23511, B = 13542418, arrivals 46/146. -/
theorem cell2_arrivals :
    iter 46 13542418 = 1 ∧ iter 146 121881761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13542418 ↔ P 121881761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 13542418 = iter 145 121881761 := by
  decide +kernel
/-- Cell 3 at j = 2938: u = 11 + 2938*16 = 47019, B = 27083026, arrivals 101/101. -/
theorem cell3_arrivals :
    iter 101 27083026 = 1 ∧ iter 101 243747233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27083026 ↔ P 243747233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 4343078. -/
theorem cell3_meet : iter 28 27083026 = iter 28 243747233 := by
  decide +kernel
/-- Cell 4 at j = 2938: u = 19 + 2938*32 = 94035, B = 54164242, arrivals 121/110. -/
theorem cell4_arrivals :
    iter 121 54164242 = 1 ∧ iter 110 487478177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54164242 ↔ P 487478177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54164242 ≠ iter k 487478177 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2938: u = 3 + 2938*64 = 188035, B = 108308242, arrivals 111/79. -/
theorem cell5_arrivals :
    iter 111 108308242 = 1 ∧ iter 79 974774177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108308242 ↔ P 974774177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 110, value 2. -/
theorem cell5_meet : iter 110 108308242 = iter 110 974774177 := by
  decide +kernel
/-- Cell 6 at j = 2938: u = 99 + 2938*128 = 376163, B = 216669970, arrivals 104/207. -/
theorem cell6_arrivals :
    iter 104 216669970 = 1 ∧ iter 207 1950029729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216669970 ↔ P 1950029729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 216669970 ≠ iter k 1950029729 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2938: u = 35 + 2938*256 = 752163, B = 433245970, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 433245970 = 1 ∧ iter 113 3899213729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433245970 ↔ P 3899213729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 48, value 1304147. -/
theorem cell7_meet : iter 48 433245970 = iter 48 3899213729 := by
  decide +kernel
/-- Cell 8 at j = 2938: u = 419 + 2938*512 = 1504675, B = 866692882, arrivals 182/182. -/
theorem cell8_arrivals :
    iter 182 866692882 = 1 ∧ iter 182 7800235937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 866692882 ↔ P 7800235937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 329444030. -/
theorem cell8_meet : iter 22 866692882 = iter 22 7800235937 := by
  decide +kernel
/-- Cell 9 at j = 2938: u = 675 + 2938*1024 = 3009187, B = 1733291794, arrivals 153/153. -/
theorem cell9_arrivals :
    iter 153 1733291794 = 1 ∧ iter 153 15599626145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1733291794 ↔ P 15599626145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 35, value 58630781. -/
theorem cell9_meet : iter 35 1733291794 = iter 35 15599626145 := by
  decide +kernel
/-- Cell 10 at j = 2938: u = 163 + 2938*2048 = 6017187, B = 3465899794, arrivals 84/138. -/
theorem cell10_arrivals :
    iter 84 3465899794 = 1 ∧ iter 138 31193098145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3465899794 ↔ P 31193098145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 137, value 2. -/
theorem cell10_meet : iter 137 3465899794 = iter 137 31193098145 := by
  decide +kernel
/-- Cell 11 at j = 2938: u = 1187 + 2938*4096 = 12035235, B = 6932295442, arrivals 85/117. -/
theorem cell11_arrivals :
    iter 85 6932295442 = 1 ∧ iter 117 62390658977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6932295442 ↔ P 62390658977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 116, value 2. -/
theorem cell11_meet : iter 116 6932295442 = iter 116 62390658977 := by
  decide +kernel
/-- Cell 12 at j = 2938: u = 7331 + 2938*8192 = 24075427, B = 13867446034, arrivals 156/259. -/
theorem cell12_arrivals :
    iter 156 13867446034 = 1 ∧ iter 259 124807014305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13867446034 ↔ P 124807014305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13867446034 ≠ iter k 124807014305 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2938: u = 3235 + 2938*16384 = 48139427, B = 27728310034, arrivals 119/119. -/
theorem cell13_arrivals :
    iter 119 27728310034 = 1 ∧ iter 119 249554790305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27728310034 ↔ P 249554790305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 686972. -/
theorem cell13_meet : iter 47 27728310034 = iter 47 249554790305 := by
  decide +kernel
/-- Cell 14 at j = 2938: u = 11427 + 2938*32768 = 96283811, B = 55459475218, arrivals 88/120. -/
theorem cell14_arrivals :
    iter 88 55459475218 = 1 ∧ iter 120 499135276961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55459475218 ↔ P 499135276961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 119, value 2. -/
theorem cell14_meet : iter 119 55459475218 = iter 119 499135276961 := by
  decide +kernel
/-- Cell 16 at j = 2938: u = 27811 + 2938*131072 = 385117347, B = 221827591954, arrivals 122/209. -/
theorem cell16_arrivals :
    iter 122 221827591954 = 1 ∧ iter 209 1996448327585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221827591954 ↔ P 1996448327585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 221827591954 ≠ iter k 1996448327585 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2938: u = 224419 + 2938*262144 = 770403491, B = 443752410898, arrivals 107/310. -/
theorem cell17_arrivals :
    iter 107 443752410898 = 1 ∧ iter 310 3993771698081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443752410898 ↔ P 3993771698081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 443752410898 ≠ iter k 3993771698081 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2938: u = 93347 + 2938*524288 = 1540451491, B = 887300058898, arrivals 124/181. -/
theorem cell18_arrivals :
    iter 124 887300058898 = 1 ∧ iter 181 7985700530081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 887300058898 ↔ P 7985700530081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 887300058898 ≠ iter k 7985700530081 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2938: u = 409824419 + 2938*452984832 = 1331279260835, B = 766816854241042, arrivals 251/251. -/
theorem cell28_arrivals :
    iter 251 766816854241042 = 1 ∧ iter 251 6901351688169377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 766816854241042 ↔ P 6901351688169377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 236, value 38. -/
theorem cell28_meet : iter 236 766816854241042 = iter 236 6901351688169377 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2938: [4, 6, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 54164242 ≠ iter k 487478177 ∧
    iter k 216669970 ≠ iter k 1950029729 ∧
    iter k 13867446034 ≠ iter k 124807014305 ∧
    iter k 221827591954 ≠ iter k 1996448327585 ∧
    iter k 443752410898 ≠ iter k 3993771698081 ∧
    iter k 887300058898 ≠ iter k 7985700530081 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2938
