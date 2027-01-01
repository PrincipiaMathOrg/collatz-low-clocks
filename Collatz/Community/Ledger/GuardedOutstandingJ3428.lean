set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3428.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3428, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3428 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3428.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3428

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










/-- Cell 0 at j = 3428: u = 0 + 3428*2 = 6856, B = 3949138, arrivals 114/114. -/
theorem cell0_arrivals :
    iter 114 3949138 = 1 ∧ iter 114 35542241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3949138 ↔ P 35542241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 57, value 1883. -/
theorem cell0_meet : iter 57 3949138 = iter 57 35542241 := by
  decide +kernel
/-- Cell 1 at j = 3428: u = 1 + 3428*4 = 13713, B = 7898770, arrivals 88/58. -/
theorem cell1_arrivals :
    iter 88 7898770 = 1 ∧ iter 58 71088929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7898770 ↔ P 71088929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 87, value 2. -/
theorem cell1_meet : iter 87 7898770 = iter 87 71088929 := by
  decide +kernel
/-- Cell 2 at j = 3428: u = 7 + 3428*8 = 27431, B = 15800338, arrivals 86/86. -/
theorem cell2_arrivals :
    iter 86 15800338 = 1 ∧ iter 86 142203041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15800338 ↔ P 142203041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 38, value 66809. -/
theorem cell2_meet : iter 38 15800338 = iter 38 142203041 := by
  decide +kernel
/-- Cell 3 at j = 3428: u = 11 + 3428*16 = 54859, B = 31598866, arrivals 87/185. -/
theorem cell3_arrivals :
    iter 87 31598866 = 1 ∧ iter 185 284389793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31598866 ↔ P 284389793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 184, value 2. -/
theorem cell3_meet : iter 184 31598866 = iter 184 284389793 := by
  decide +kernel
/-- Cell 4 at j = 3428: u = 19 + 3428*32 = 109715, B = 63195922, arrivals 88/210. -/
theorem cell4_arrivals :
    iter 88 63195922 = 1 ∧ iter 210 568763297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63195922 ↔ P 568763297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 209, value 2. -/
theorem cell4_meet : iter 209 63195922 = iter 209 568763297 := by
  decide +kernel
/-- Cell 5 at j = 3428: u = 3 + 3428*64 = 219395, B = 126371602, arrivals 192/119. -/
theorem cell5_arrivals :
    iter 192 126371602 = 1 ∧ iter 119 1137344417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126371602 ↔ P 1137344417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 126371602 ≠ iter k 1137344417 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3428: u = 99 + 3428*128 = 438883, B = 252796690, arrivals 93/136. -/
theorem cell6_arrivals :
    iter 93 252796690 = 1 ∧ iter 136 2275170209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252796690 ↔ P 2275170209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 252796690 ≠ iter k 2275170209 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3428: u = 35 + 3428*256 = 877603, B = 505499410, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 505499410 = 1 ∧ iter 137 4549494689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505499410 ↔ P 4549494689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 50607020. -/
theorem cell7_meet : iter 16 505499410 = iter 16 4549494689 := by
  decide +kernel
/-- Cell 8 at j = 3428: u = 419 + 3428*512 = 1755555, B = 1011199762, arrivals 195/195. -/
theorem cell8_arrivals :
    iter 195 1011199762 = 1 ∧ iter 195 9100797857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1011199762 ↔ P 9100797857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 45, value 11135. -/
theorem cell8_meet : iter 45 1011199762 = iter 45 9100797857 := by
  decide +kernel
/-- Cell 9 at j = 3428: u = 675 + 3428*1024 = 3510947, B = 2022305554, arrivals 215/107. -/
theorem cell9_arrivals :
    iter 215 2022305554 = 1 ∧ iter 107 18200749985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2022305554 ↔ P 18200749985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 214, value 2. -/
theorem cell9_meet : iter 214 2022305554 = iter 214 18200749985 := by
  decide +kernel
/-- Cell 10 at j = 3428: u = 163 + 3428*2048 = 7020707, B = 4043927314, arrivals 124/140. -/
theorem cell10_arrivals :
    iter 124 4043927314 = 1 ∧ iter 140 36395345825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4043927314 ↔ P 36395345825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 4043927314 = iter 139 36395345825 := by
  decide +kernel
/-- Cell 11 at j = 3428: u = 1187 + 3428*4096 = 14042275, B = 8088350482, arrivals 141/125. -/
theorem cell11_arrivals :
    iter 141 8088350482 = 1 ∧ iter 125 72795154337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8088350482 ↔ P 72795154337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 8088350482 = iter 140 72795154337 := by
  decide +kernel
/-- Cell 12 at j = 3428: u = 7331 + 3428*8192 = 28089507, B = 16179556114, arrivals 99/142. -/
theorem cell12_arrivals :
    iter 99 16179556114 = 1 ∧ iter 142 145616005025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16179556114 ↔ P 145616005025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16179556114 ≠ iter k 145616005025 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3428: u = 3235 + 3428*16384 = 56167587, B = 32352530194, arrivals 200/165. -/
theorem cell13_arrivals :
    iter 200 32352530194 = 1 ∧ iter 165 291172771745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32352530194 ↔ P 291172771745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32352530194 ≠ iter k 291172771745 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3428: u = 11427 + 3428*32768 = 112340131, B = 64707915538, arrivals 201/361. -/
theorem cell14_arrivals :
    iter 201 64707915538 = 1 ∧ iter 361 582371239841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64707915538 ↔ P 582371239841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 360, value 2. -/
theorem cell14_meet : iter 360 64707915538 = iter 360 582371239841 := by
  decide +kernel
/-- Cell 16 at j = 3428: u = 27811 + 3428*131072 = 449342627, B = 258821353234, arrivals 168/203. -/
theorem cell16_arrivals :
    iter 168 258821353234 = 1 ∧ iter 203 2329392179105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258821353234 ↔ P 2329392179105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 258821353234 ≠ iter k 2329392179105 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3428: u = 224419 + 3428*262144 = 898854051, B = 517739933458, arrivals 131/204. -/
theorem cell17_arrivals :
    iter 131 517739933458 = 1 ∧ iter 204 4659659401121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517739933458 ↔ P 4659659401121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 517739933458 ≠ iter k 4659659401121 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3428: u = 93347 + 3428*524288 = 1797352611, B = 1035275104018, arrivals 224/205. -/
theorem cell18_arrivals :
    iter 224 1035275104018 = 1 ∧ iter 205 9317475936161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1035275104018 ↔ P 9317475936161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1035275104018 ≠ iter k 9317475936161 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3428: u = 409824419 + 3428*452984832 = 1553241828515, B = 894667293224722, arrivals 305/175. -/
theorem cell28_arrivals :
    iter 305 894667293224722 = 1 ∧ iter 175 8052005639022497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 894667293224722 ↔ P 8052005639022497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 304, value 2. -/
theorem cell28_meet : iter 304 894667293224722 = iter 304 8052005639022497 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3428: [5, 6, 12, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 126371602 ≠ iter k 1137344417 ∧
    iter k 252796690 ≠ iter k 2275170209 ∧
    iter k 16179556114 ≠ iter k 145616005025 ∧
    iter k 32352530194 ≠ iter k 291172771745 ∧
    iter k 258821353234 ≠ iter k 2329392179105 ∧
    iter k 517739933458 ≠ iter k 4659659401121 ∧
    iter k 1035275104018 ≠ iter k 9317475936161 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3428
