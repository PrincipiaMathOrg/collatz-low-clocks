set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2524.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2524, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2524 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2524.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2524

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










/-- Cell 0 at j = 2524: u = 0 + 2524*2 = 5048, B = 2907730, arrivals 101/204. -/
theorem cell0_arrivals :
    iter 101 2907730 = 1 ∧ iter 204 26169569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2907730 ↔ P 26169569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2907730 ≠ iter k 26169569 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2524: u = 1 + 2524*4 = 10097, B = 5815954, arrivals 140/121. -/
theorem cell1_arrivals :
    iter 140 5815954 = 1 ∧ iter 121 52343585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5815954 ↔ P 52343585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5815954 ≠ iter k 52343585 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2524: u = 7 + 2524*8 = 20199, B = 11634706, arrivals 133/114. -/
theorem cell2_arrivals :
    iter 133 11634706 = 1 ∧ iter 114 104712353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11634706 ↔ P 104712353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11634706 ≠ iter k 104712353 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2524: u = 11 + 2524*16 = 40395, B = 23267602, arrivals 104/142. -/
theorem cell3_arrivals :
    iter 104 23267602 = 1 ∧ iter 142 209408417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23267602 ↔ P 209408417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 23267602 = iter 141 209408417 := by
  decide +kernel
/-- Cell 4 at j = 2524: u = 19 + 2524*32 = 80787, B = 46533394, arrivals 143/124. -/
theorem cell4_arrivals :
    iter 143 46533394 = 1 ∧ iter 124 418800545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46533394 ↔ P 418800545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 46533394 ≠ iter k 418800545 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2524: u = 3 + 2524*64 = 161539, B = 93046546, arrivals 106/79. -/
theorem cell5_arrivals :
    iter 106 93046546 = 1 ∧ iter 79 837418913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93046546 ↔ P 837418913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 93046546 ≠ iter k 837418913 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2524: u = 99 + 2524*128 = 323171, B = 186146578, arrivals 137/137. -/
theorem cell6_arrivals :
    iter 137 186146578 = 1 ∧ iter 137 1675319201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186146578 ↔ P 1675319201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 38, value 2361242. -/
theorem cell6_meet : iter 38 186146578 = iter 38 1675319201 := by
  decide +kernel
/-- Cell 7 at j = 2524: u = 35 + 2524*256 = 646179, B = 372199186, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 372199186 = 1 ∧ iter 119 3349792673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372199186 ↔ P 3349792673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 37261946. -/
theorem cell7_meet : iter 16 372199186 = iter 16 3349792673 := by
  decide +kernel
/-- Cell 8 at j = 2524: u = 419 + 2524*512 = 1292707, B = 744599314, arrivals 82/120. -/
theorem cell8_arrivals :
    iter 82 744599314 = 1 ∧ iter 120 6701393825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 744599314 ↔ P 6701393825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 119, value 2. -/
theorem cell8_meet : iter 119 744599314 = iter 119 6701393825 := by
  decide +kernel
/-- Cell 9 at j = 2524: u = 675 + 2524*1024 = 2585251, B = 1489104658, arrivals 110/110. -/
theorem cell9_arrivals :
    iter 110 1489104658 = 1 ∧ iter 110 13401941921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1489104658 ↔ P 13401941921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 12592712. -/
theorem cell9_meet : iter 37 1489104658 = iter 37 13401941921 := by
  decide +kernel
/-- Cell 10 at j = 2524: u = 163 + 2524*2048 = 5169315, B = 2977525522, arrivals 187/214. -/
theorem cell10_arrivals :
    iter 187 2977525522 = 1 ∧ iter 214 26797729697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2977525522 ↔ P 26797729697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2977525522 ≠ iter k 26797729697 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2524: u = 1187 + 2524*4096 = 10339491, B = 5955546898, arrivals 169/169. -/
theorem cell11_arrivals :
    iter 169 5955546898 = 1 ∧ iter 169 53599922081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5955546898 ↔ P 53599922081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 3730628. -/
theorem cell11_meet : iter 36 5955546898 = iter 36 53599922081 := by
  decide +kernel
/-- Cell 12 at j = 2524: u = 7331 + 2524*8192 = 20683939, B = 11913948946, arrivals 143/143. -/
theorem cell12_arrivals :
    iter 143 11913948946 = 1 ∧ iter 143 107225540513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11913948946 ↔ P 107225540513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 77, value 11834. -/
theorem cell12_meet : iter 77 11913948946 = iter 77 107225540513 := by
  decide +kernel
/-- Cell 13 at j = 2524: u = 3235 + 2524*16384 = 41356451, B = 23821315858, arrivals 190/236. -/
theorem cell13_arrivals :
    iter 190 23821315858 = 1 ∧ iter 236 214391842721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23821315858 ↔ P 214391842721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 235, value 2. -/
theorem cell13_meet : iter 235 23821315858 = iter 235 214391842721 := by
  decide +kernel
/-- Cell 14 at j = 2524: u = 11427 + 2524*32768 = 82717859, B = 47645486866, arrivals 153/199. -/
theorem cell14_arrivals :
    iter 153 47645486866 = 1 ∧ iter 199 428809381793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47645486866 ↔ P 428809381793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 198, value 2. -/
theorem cell14_meet : iter 198 47645486866 = iter 198 428809381793 := by
  decide +kernel
/-- Cell 16 at j = 2524: u = 27811 + 2524*131072 = 330853539, B = 190571638546, arrivals 117/136. -/
theorem cell16_arrivals :
    iter 117 190571638546 = 1 ∧ iter 136 1715144746913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190571638546 ↔ P 1715144746913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 190571638546 ≠ iter k 1715144746913 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2524: u = 224419 + 2524*262144 = 661875875, B = 381240504082, arrivals 118/286. -/
theorem cell17_arrivals :
    iter 118 381240504082 = 1 ∧ iter 286 3431164536737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381240504082 ↔ P 3431164536737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 285, value 2. -/
theorem cell17_meet : iter 285 381240504082 = iter 285 3431164536737 := by
  decide +kernel
/-- Cell 18 at j = 2524: u = 93347 + 2524*524288 = 1323396259, B = 762276245266, arrivals 138/222. -/
theorem cell18_arrivals :
    iter 138 762276245266 = 1 ∧ iter 222 6860486207393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 762276245266 ↔ P 6860486207393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 221, value 2. -/
theorem cell18_meet : iter 221 762276245266 = iter 221 6860486207393 := by
  decide +kernel
/-- Cell 28 at j = 2524: u = 409824419 + 2524*452984832 = 1143743540387, B = 658796279262994, arrivals 284/284. -/
theorem cell28_arrivals :
    iter 284 658796279262994 = 1 ∧ iter 284 5929166513366945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 658796279262994 ↔ P 5929166513366945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 9180978338. -/
theorem cell28_meet : iter 51 658796279262994 = iter 51 5929166513366945 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2524: [0, 1, 2, 4, 5, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2907730 ≠ iter k 26169569 ∧
    iter k 5815954 ≠ iter k 52343585 ∧
    iter k 11634706 ≠ iter k 104712353 ∧
    iter k 46533394 ≠ iter k 418800545 ∧
    iter k 93046546 ≠ iter k 837418913 ∧
    iter k 2977525522 ≠ iter k 26797729697 ∧
    iter k 190571638546 ≠ iter k 1715144746913 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2524
