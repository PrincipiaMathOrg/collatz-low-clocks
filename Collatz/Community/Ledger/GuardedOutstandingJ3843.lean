set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3843.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3843, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3843 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3843.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3843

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










/-- Cell 0 at j = 3843: u = 0 + 3843*2 = 7686, B = 4427218, arrivals 95/95. -/
theorem cell0_arrivals :
    iter 95 4427218 = 1 ∧ iter 95 39844961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4427218 ↔ P 39844961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 76, value 713. -/
theorem cell0_meet : iter 76 4427218 = iter 76 39844961 := by
  decide +kernel
/-- Cell 1 at j = 3843: u = 1 + 3843*4 = 15373, B = 8854930, arrivals 74/74. -/
theorem cell1_arrivals :
    iter 74 8854930 = 1 ∧ iter 74 79694369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8854930 ↔ P 79694369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 52, value 1667. -/
theorem cell1_meet : iter 52 8854930 = iter 52 79694369 := by
  decide +kernel
/-- Cell 2 at j = 3843: u = 7 + 3843*8 = 30751, B = 17712658, arrivals 83/113. -/
theorem cell2_arrivals :
    iter 83 17712658 = 1 ∧ iter 113 159413921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17712658 ↔ P 159413921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 17712658 = iter 112 159413921 := by
  decide +kernel
/-- Cell 3 at j = 3843: u = 11 + 3843*16 = 61499, B = 35423506, arrivals 103/225. -/
theorem cell3_arrivals :
    iter 103 35423506 = 1 ∧ iter 225 318811553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35423506 ↔ P 318811553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 224, value 2. -/
theorem cell3_meet : iter 224 35423506 = iter 224 318811553 := by
  decide +kernel
/-- Cell 4 at j = 3843: u = 19 + 3843*32 = 122995, B = 70845202, arrivals 123/123. -/
theorem cell4_arrivals :
    iter 123 70845202 = 1 ∧ iter 123 637606817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70845202 ↔ P 637606817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 34, value 14378573. -/
theorem cell4_meet : iter 34 70845202 = iter 34 637606817 := by
  decide +kernel
/-- Cell 5 at j = 3843: u = 3 + 3843*64 = 245955, B = 141670162, arrivals 189/189. -/
theorem cell5_arrivals :
    iter 189 141670162 = 1 ∧ iter 189 1275031457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141670162 ↔ P 1275031457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 84, value 194744. -/
theorem cell5_meet : iter 84 141670162 = iter 84 1275031457 := by
  decide +kernel
/-- Cell 6 at j = 3843: u = 99 + 3843*128 = 492003, B = 283393810, arrivals 228/101. -/
theorem cell6_arrivals :
    iter 228 283393810 = 1 ∧ iter 101 2550544289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283393810 ↔ P 2550544289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 283393810 ≠ iter k 2550544289 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3843: u = 35 + 3843*256 = 983843, B = 566693650, arrivals 172/191. -/
theorem cell7_arrivals :
    iter 172 566693650 = 1 ∧ iter 191 5100242849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566693650 ↔ P 5100242849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 566693650 ≠ iter k 5100242849 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3843: u = 419 + 3843*512 = 1968035, B = 1133588242, arrivals 81/103. -/
theorem cell8_arrivals :
    iter 81 1133588242 = 1 ∧ iter 103 10202294177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1133588242 ↔ P 10202294177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 102, value 2. -/
theorem cell8_meet : iter 102 1133588242 = iter 102 10202294177 := by
  decide +kernel
/-- Cell 9 at j = 3843: u = 675 + 3843*1024 = 3935907, B = 2267082514, arrivals 82/104. -/
theorem cell9_arrivals :
    iter 82 2267082514 = 1 ∧ iter 104 20403742625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2267082514 ↔ P 20403742625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 103, value 2. -/
theorem cell9_meet : iter 103 2267082514 = iter 103 20403742625 := by
  decide +kernel
/-- Cell 10 at j = 3843: u = 163 + 3843*2048 = 7870627, B = 4533481234, arrivals 121/186. -/
theorem cell10_arrivals :
    iter 121 4533481234 = 1 ∧ iter 186 40801331105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4533481234 ↔ P 40801331105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4533481234 ≠ iter k 40801331105 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3843: u = 1187 + 3843*4096 = 15742115, B = 9067458322, arrivals 106/122. -/
theorem cell11_arrivals :
    iter 106 9067458322 = 1 ∧ iter 122 81607124897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9067458322 ↔ P 81607124897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 121, value 2. -/
theorem cell11_meet : iter 121 9067458322 = iter 121 81607124897 := by
  decide +kernel
/-- Cell 12 at j = 3843: u = 7331 + 3843*8192 = 31489187, B = 18137771794, arrivals 123/85. -/
theorem cell12_arrivals :
    iter 123 18137771794 = 1 ∧ iter 85 163239946145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18137771794 ↔ P 163239946145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 122, value 2. -/
theorem cell12_meet : iter 122 18137771794 = iter 122 163239946145 := by
  decide +kernel
/-- Cell 13 at j = 3843: u = 3235 + 3843*16384 = 62966947, B = 36268961554, arrivals 216/197. -/
theorem cell13_arrivals :
    iter 216 36268961554 = 1 ∧ iter 197 326420653985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36268961554 ↔ P 326420653985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36268961554 ≠ iter k 326420653985 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3843: u = 11427 + 3843*32768 = 125938851, B = 72540778258, arrivals 144/133. -/
theorem cell14_arrivals :
    iter 144 72540778258 = 1 ∧ iter 133 652867004321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72540778258 ↔ P 652867004321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 72540778258 ≠ iter k 652867004321 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3843: u = 27811 + 3843*131072 = 503737507, B = 290152804114, arrivals 219/111. -/
theorem cell16_arrivals :
    iter 219 290152804114 = 1 ∧ iter 111 2611375237025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290152804114 ↔ P 2611375237025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 218, value 2. -/
theorem cell16_meet : iter 218 290152804114 = iter 218 2611375237025 := by
  decide +kernel
/-- Cell 17 at j = 3843: u = 224419 + 3843*262144 = 1007643811, B = 580402835218, arrivals 174/193. -/
theorem cell17_arrivals :
    iter 174 580402835218 = 1 ∧ iter 193 5223625516961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580402835218 ↔ P 5223625516961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 580402835218 ≠ iter k 5223625516961 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3843: u = 93347 + 3843*524288 = 2014932131, B = 1160600907538, arrivals 113/240. -/
theorem cell18_arrivals :
    iter 113 1160600907538 = 1 ∧ iter 240 10445408167841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1160600907538 ↔ P 10445408167841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1160600907538 ≠ iter k 10445408167841 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3843: u = 409824419 + 3843*452984832 = 1741230533795, B = 1002948787466002, arrivals 142/218. -/
theorem cell28_arrivals :
    iter 142 1002948787466002 = 1 ∧ iter 218 9026539087194017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1002948787466002 ↔ P 9026539087194017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 217, value 2. -/
theorem cell28_meet : iter 217 1002948787466002 = iter 217 9026539087194017 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3843: [6, 7, 10, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 283393810 ≠ iter k 2550544289 ∧
    iter k 566693650 ≠ iter k 5100242849 ∧
    iter k 4533481234 ≠ iter k 40801331105 ∧
    iter k 36268961554 ≠ iter k 326420653985 ∧
    iter k 72540778258 ≠ iter k 652867004321 ∧
    iter k 580402835218 ≠ iter k 5223625516961 ∧
    iter k 1160600907538 ≠ iter k 10445408167841 :=
  ⟨cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3843
