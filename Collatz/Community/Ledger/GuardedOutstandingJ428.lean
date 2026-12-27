set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 428.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 428, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 428 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 428.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ428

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










/-- Cell 0 at j = 428: u = 0 + 428*2 = 856, B = 493138, arrivals 184/138. -/
theorem cell0_arrivals :
    iter 184 493138 = 1 ∧ iter 138 4438241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493138 ↔ P 4438241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 183, value 2. -/
theorem cell0_meet : iter 183 493138 = iter 183 4438241 := by
  decide +kernel
/-- Cell 1 at j = 428: u = 1 + 428*4 = 1713, B = 986770, arrivals 55/112. -/
theorem cell1_arrivals :
    iter 55 986770 = 1 ∧ iter 112 8880929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 986770 ↔ P 8880929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 986770 ≠ iter k 8880929 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 428: u = 7 + 428*8 = 3431, B = 1976338, arrivals 64/113. -/
theorem cell2_arrivals :
    iter 64 1976338 = 1 ∧ iter 113 17787041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1976338 ↔ P 17787041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1976338 ≠ iter k 17787041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 428: u = 11 + 428*16 = 6859, B = 3950866, arrivals 187/98. -/
theorem cell3_arrivals :
    iter 187 3950866 = 1 ∧ iter 98 35557793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3950866 ↔ P 35557793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3950866 ≠ iter k 35557793 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 428: u = 19 + 428*32 = 13715, B = 7899922, arrivals 188/188. -/
theorem cell4_arrivals :
    iter 188 7899922 = 1 ∧ iter 188 71099297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7899922 ↔ P 71099297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 11135. -/
theorem cell4_meet : iter 38 7899922 = iter 38 71099297 := by
  decide +kernel
/-- Cell 5 at j = 428: u = 3 + 428*64 = 27395, B = 15779602, arrivals 189/189. -/
theorem cell5_arrivals :
    iter 189 15779602 = 1 ∧ iter 189 142016417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15779602 ↔ P 142016417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 39, value 100082. -/
theorem cell5_meet : iter 39 15779602 = iter 39 142016417 := by
  decide +kernel
/-- Cell 6 at j = 428: u = 99 + 428*128 = 54883, B = 31612690, arrivals 125/152. -/
theorem cell6_arrivals :
    iter 125 31612690 = 1 ∧ iter 152 284514209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31612690 ↔ P 284514209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 31612690 ≠ iter k 284514209 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 428: u = 35 + 428*256 = 109603, B = 63131410, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 63131410 = 1 ∧ iter 118 568182689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63131410 ↔ P 568182689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 6320270. -/
theorem cell7_meet : iter 16 63131410 = iter 16 568182689 := by
  decide +kernel
/-- Cell 8 at j = 428: u = 419 + 428*512 = 219555, B = 126463762, arrivals 119/127. -/
theorem cell8_arrivals :
    iter 119 126463762 = 1 ∧ iter 127 1138173857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126463762 ↔ P 1138173857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 126, value 2. -/
theorem cell8_meet : iter 126 126463762 = iter 126 1138173857 := by
  decide +kernel
/-- Cell 9 at j = 428: u = 675 + 428*1024 = 438947, B = 252833554, arrivals 185/185. -/
theorem cell9_arrivals :
    iter 185 252833554 = 1 ∧ iter 185 2275501985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252833554 ↔ P 2275501985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 121, value 26453. -/
theorem cell9_meet : iter 121 252833554 = iter 121 2275501985 := by
  decide +kernel
/-- Cell 10 at j = 428: u = 163 + 428*2048 = 876707, B = 504983314, arrivals 121/194. -/
theorem cell10_arrivals :
    iter 121 504983314 = 1 ∧ iter 194 4544849825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504983314 ↔ P 4544849825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 504983314 ≠ iter k 4544849825 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 428: u = 1187 + 428*4096 = 1754275, B = 1010462482, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 1010462482 = 1 ∧ iter 122 9094162337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1010462482 ↔ P 9094162337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 93, value 911. -/
theorem cell11_meet : iter 93 1010462482 = iter 93 9094162337 := by
  decide +kernel
/-- Cell 12 at j = 428: u = 7331 + 428*8192 = 3513507, B = 2023780114, arrivals 139/196. -/
theorem cell12_arrivals :
    iter 139 2023780114 = 1 ∧ iter 196 18214021025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2023780114 ↔ P 18214021025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2023780114 ≠ iter k 18214021025 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 428: u = 3235 + 428*16384 = 7015587, B = 4040978194, arrivals 197/140. -/
theorem cell13_arrivals :
    iter 197 4040978194 = 1 ∧ iter 140 36368803745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4040978194 ↔ P 36368803745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4040978194 ≠ iter k 36368803745 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 428: u = 11427 + 428*32768 = 14036131, B = 8084811538, arrivals 163/163. -/
theorem cell14_arrivals :
    iter 163 8084811538 = 1 ∧ iter 163 72763303841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8084811538 ↔ P 72763303841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 64, value 2436419. -/
theorem cell14_meet : iter 64 8084811538 = iter 64 72763303841 := by
  decide +kernel
/-- Cell 16 at j = 428: u = 27811 + 428*131072 = 56126627, B = 32328937234, arrivals 200/219. -/
theorem cell16_arrivals :
    iter 200 32328937234 = 1 ∧ iter 219 290960435105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32328937234 ↔ P 290960435105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 32328937234 ≠ iter k 290960435105 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 428: u = 224419 + 428*262144 = 112422051, B = 64755101458, arrivals 98/247. -/
theorem cell17_arrivals :
    iter 98 64755101458 = 1 ∧ iter 247 582795913121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64755101458 ↔ P 582795913121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 64755101458 ≠ iter k 582795913121 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 428: u = 93347 + 428*524288 = 224488611, B = 129305440018, arrivals 202/202. -/
theorem cell18_arrivals :
    iter 202 129305440018 = 1 ∧ iter 202 1163748960161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129305440018 ↔ P 1163748960161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 73, value 2054909. -/
theorem cell18_meet : iter 73 129305440018 = iter 73 1163748960161 := by
  decide +kernel
/-- Cell 28 at j = 428: u = 409824419 + 428*452984832 = 194287332515, B = 111909503528722, arrivals 283/172. -/
theorem cell28_arrivals :
    iter 283 111909503528722 = 1 ∧ iter 172 1007185531758497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111909503528722 ↔ P 1007185531758497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 111909503528722 ≠ iter k 1007185531758497 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 428: [1, 2, 3, 6, 10, 12, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 986770 ≠ iter k 8880929 ∧
    iter k 1976338 ≠ iter k 17787041 ∧
    iter k 3950866 ≠ iter k 35557793 ∧
    iter k 31612690 ≠ iter k 284514209 ∧
    iter k 504983314 ≠ iter k 4544849825 ∧
    iter k 2023780114 ≠ iter k 18214021025 ∧
    iter k 4040978194 ≠ iter k 36368803745 ∧
    iter k 32328937234 ≠ iter k 290960435105 ∧
    iter k 64755101458 ≠ iter k 582795913121 ∧
    iter k 111909503528722 ≠ iter k 1007185531758497 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ428
