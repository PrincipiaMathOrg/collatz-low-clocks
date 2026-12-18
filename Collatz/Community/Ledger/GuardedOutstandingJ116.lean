set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 116.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 116, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 116 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 116.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ116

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










/-- Cell 0 at j = 116: u = 0 + 116*2 = 232, B = 133714, arrivals 63/95. -/
theorem cell0_arrivals :
    iter 63 133714 = 1 ∧ iter 95 1203425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133714 ↔ P 1203425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 94, value 2. -/
theorem cell0_meet : iter 94 133714 = iter 94 1203425 := by
  decide +kernel
/-- Cell 1 at j = 116: u = 1 + 116*4 = 465, B = 267922, arrivals 50/50. -/
theorem cell1_arrivals :
    iter 50 267922 = 1 ∧ iter 50 2411297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267922 ↔ P 2411297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 1415. -/
theorem cell1_meet : iter 25 267922 = iter 25 2411297 := by
  decide +kernel
/-- Cell 2 at j = 116: u = 7 + 116*8 = 935, B = 538642, arrivals 78/81. -/
theorem cell2_arrivals :
    iter 78 538642 = 1 ∧ iter 81 4847777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538642 ↔ P 4847777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 538642 ≠ iter k 4847777 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 116: u = 11 + 116*16 = 1867, B = 1075474, arrivals 90/117. -/
theorem cell3_arrivals :
    iter 90 1075474 = 1 ∧ iter 117 9679265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1075474 ↔ P 9679265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1075474 ≠ iter k 9679265 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 116: u = 19 + 116*32 = 3731, B = 2149138, arrivals 129/156. -/
theorem cell4_arrivals :
    iter 129 2149138 = 1 ∧ iter 156 19342241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2149138 ↔ P 19342241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2149138 ≠ iter k 19342241 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 116: u = 3 + 116*64 = 7427, B = 4278034, arrivals 157/119. -/
theorem cell5_arrivals :
    iter 157 4278034 = 1 ∧ iter 119 38502305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4278034 ↔ P 38502305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 4278034 = iter 156 38502305 := by
  decide +kernel
/-- Cell 6 at j = 116: u = 99 + 116*128 = 14947, B = 8609554, arrivals 82/204. -/
theorem cell6_arrivals :
    iter 82 8609554 = 1 ∧ iter 204 77485985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8609554 ↔ P 77485985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 203, value 2. -/
theorem cell6_meet : iter 203 8609554 = iter 203 77485985 := by
  decide +kernel
/-- Cell 7 at j = 116: u = 35 + 116*256 = 29731, B = 17125138, arrivals 56/56. -/
theorem cell7_arrivals :
    iter 56 17125138 = 1 ∧ iter 56 154126241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17125138 ↔ P 154126241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 1714448. -/
theorem cell7_meet : iter 16 17125138 = iter 16 154126241 := by
  decide +kernel
/-- Cell 8 at j = 116: u = 419 + 116*512 = 59811, B = 34451218, arrivals 76/122. -/
theorem cell8_arrivals :
    iter 76 34451218 = 1 ∧ iter 122 310060961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34451218 ↔ P 310060961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 121, value 2. -/
theorem cell8_meet : iter 121 34451218 = iter 121 310060961 := by
  decide +kernel
/-- Cell 9 at j = 116: u = 675 + 116*1024 = 119459, B = 68808466, arrivals 169/169. -/
theorem cell9_arrivals :
    iter 169 68808466 = 1 ∧ iter 169 619276193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68808466 ↔ P 619276193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 74, value 871696100. -/
theorem cell9_meet : iter 74 68808466 = iter 74 619276193 := by
  decide +kernel
/-- Cell 10 at j = 116: u = 163 + 116*2048 = 237731, B = 136933138, arrivals 73/162. -/
theorem cell10_arrivals :
    iter 73 136933138 = 1 ∧ iter 162 1232398241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136933138 ↔ P 1232398241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 136933138 ≠ iter k 1232398241 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 116: u = 1187 + 116*4096 = 476323, B = 274362130, arrivals 106/106. -/
theorem cell11_arrivals :
    iter 106 274362130 = 1 ∧ iter 106 2469259169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274362130 ↔ P 2469259169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 2896931. -/
theorem cell11_meet : iter 24 274362130 = iter 24 2469259169 := by
  decide +kernel
/-- Cell 12 at j = 116: u = 7331 + 116*8192 = 957603, B = 551579410, arrivals 88/118. -/
theorem cell12_arrivals :
    iter 88 551579410 = 1 ∧ iter 118 4964214689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551579410 ↔ P 4964214689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 117, value 2. -/
theorem cell12_meet : iter 117 551579410 = iter 117 4964214689 := by
  decide +kernel
/-- Cell 13 at j = 116: u = 3235 + 116*16384 = 1903779, B = 1096576786, arrivals 76/108. -/
theorem cell13_arrivals :
    iter 76 1096576786 = 1 ∧ iter 108 9869191073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1096576786 ↔ P 9869191073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 107, value 2. -/
theorem cell13_meet : iter 107 1096576786 = iter 107 9869191073 := by
  decide +kernel
/-- Cell 14 at j = 116: u = 11427 + 116*32768 = 3812515, B = 2196008722, arrivals 166/166. -/
theorem cell14_arrivals :
    iter 166 2196008722 = 1 ∧ iter 166 19764078497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2196008722 ↔ P 19764078497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 48, value 244829. -/
theorem cell14_meet : iter 48 2196008722 = iter 48 19764078497 := by
  decide +kernel
/-- Cell 16 at j = 116: u = 27811 + 116*131072 = 15232163, B = 8773725970, arrivals 176/187. -/
theorem cell16_arrivals :
    iter 176 8773725970 = 1 ∧ iter 187 78963533729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8773725970 ↔ P 78963533729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 8773725970 ≠ iter k 78963533729 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 116: u = 224419 + 116*262144 = 30633123, B = 17644678930, arrivals 123/131. -/
theorem cell17_arrivals :
    iter 123 17644678930 = 1 ∧ iter 131 158802110369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17644678930 ↔ P 158802110369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 130, value 2. -/
theorem cell17_meet : iter 130 17644678930 = iter 130 158802110369 := by
  decide +kernel
/-- Cell 18 at j = 116: u = 93347 + 116*524288 = 60910755, B = 35084594962, arrivals 116/116. -/
theorem cell18_arrivals :
    iter 116 35084594962 = 1 ∧ iter 116 315761354657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35084594962 ↔ P 315761354657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 74, value 836345. -/
theorem cell18_meet : iter 74 35084594962 = iter 74 315761354657 := by
  decide +kernel
/-- Cell 28 at j = 116: u = 409824419 + 116*452984832 = 52956064931, B = 30502693400338, arrivals 156/156. -/
theorem cell28_arrivals :
    iter 156 30502693400338 = 1 ∧ iter 156 274524240603041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30502693400338 ↔ P 274524240603041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 119, value 24020. -/
theorem cell28_meet : iter 119 30502693400338 = iter 119 274524240603041 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 116: [2, 3, 4, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 538642 ≠ iter k 4847777 ∧
    iter k 1075474 ≠ iter k 9679265 ∧
    iter k 2149138 ≠ iter k 19342241 ∧
    iter k 136933138 ≠ iter k 1232398241 ∧
    iter k 8773725970 ≠ iter k 78963533729 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ116
