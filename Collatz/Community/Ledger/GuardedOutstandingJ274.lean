set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 274.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 274, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 274 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 274.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ274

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










/-- Cell 0 at j = 274: u = 0 + 274*2 = 548, B = 315730, arrivals 101/47. -/
theorem cell0_arrivals :
    iter 101 315730 = 1 ∧ iter 47 2841569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315730 ↔ P 2841569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 315730 = iter 100 2841569 := by
  decide +kernel
/-- Cell 1 at j = 274: u = 1 + 274*4 = 1097, B = 631954, arrivals 140/140. -/
theorem cell1_arrivals :
    iter 140 631954 = 1 ∧ iter 140 5687585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631954 ↔ P 5687585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 50672. -/
theorem cell1_meet : iter 29 631954 = iter 29 5687585 := by
  decide +kernel
/-- Cell 2 at j = 274: u = 7 + 274*8 = 2199, B = 1266706, arrivals 87/60. -/
theorem cell2_arrivals :
    iter 87 1266706 = 1 ∧ iter 60 11400353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1266706 ↔ P 11400353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1266706 ≠ iter k 11400353 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 274: u = 11 + 274*16 = 4395, B = 2531602, arrivals 161/107. -/
theorem cell3_arrivals :
    iter 161 2531602 = 1 ∧ iter 107 22784417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2531602 ↔ P 22784417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 160, value 2. -/
theorem cell3_meet : iter 160 2531602 = iter 160 22784417 := by
  decide +kernel
/-- Cell 4 at j = 274: u = 19 + 274*32 = 8787, B = 5061394, arrivals 89/105. -/
theorem cell4_arrivals :
    iter 89 5061394 = 1 ∧ iter 105 45552545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5061394 ↔ P 45552545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 104, value 2. -/
theorem cell4_meet : iter 104 5061394 = iter 104 45552545 := by
  decide +kernel
/-- Cell 5 at j = 274: u = 3 + 274*64 = 17539, B = 10102546, arrivals 136/247. -/
theorem cell5_arrivals :
    iter 136 10102546 = 1 ∧ iter 247 90922913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10102546 ↔ P 90922913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 10102546 ≠ iter k 90922913 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 274: u = 99 + 274*128 = 35171, B = 20258578, arrivals 129/129. -/
theorem cell6_arrivals :
    iter 129 20258578 = 1 ∧ iter 129 182327201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20258578 ↔ P 182327201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 106, value 3530. -/
theorem cell6_meet : iter 106 20258578 = iter 106 182327201 := by
  decide +kernel
/-- Cell 7 at j = 274: u = 35 + 274*256 = 70179, B = 40423186, arrivals 92/76. -/
theorem cell7_arrivals :
    iter 92 40423186 = 1 ∧ iter 76 363808673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40423186 ↔ P 363808673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 91, value 2. -/
theorem cell7_meet : iter 91 40423186 = iter 91 363808673 := by
  decide +kernel
/-- Cell 8 at j = 274: u = 419 + 274*512 = 140707, B = 81047314, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 81047314 = 1 ∧ iter 131 729425825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81047314 ↔ P 729425825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 13692179. -/
theorem cell8_meet : iter 20 81047314 = iter 20 729425825 := by
  decide +kernel
/-- Cell 9 at j = 274: u = 675 + 274*1024 = 281251, B = 162000658, arrivals 78/78. -/
theorem cell9_arrivals :
    iter 78 162000658 = 1 ∧ iter 78 1458005921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162000658 ↔ P 1458005921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 1369973. -/
theorem cell9_meet : iter 37 162000658 = iter 37 1458005921 := by
  decide +kernel
/-- Cell 10 at j = 274: u = 163 + 274*2048 = 561315, B = 323317522, arrivals 111/252. -/
theorem cell10_arrivals :
    iter 111 323317522 = 1 ∧ iter 252 2909857697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323317522 ↔ P 2909857697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 323317522 ≠ iter k 2909857697 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 274: u = 1187 + 274*4096 = 1123491, B = 647130898, arrivals 131/131. -/
theorem cell11_arrivals :
    iter 131 647130898 = 1 ∧ iter 131 5824178081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 647130898 ↔ P 5824178081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 66, value 48755. -/
theorem cell11_meet : iter 66 647130898 = iter 66 5824178081 := by
  decide +kernel
/-- Cell 12 at j = 274: u = 7331 + 274*8192 = 2251939, B = 1297116946, arrivals 97/235. -/
theorem cell12_arrivals :
    iter 97 1297116946 = 1 ∧ iter 235 11674052513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1297116946 ↔ P 11674052513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 234, value 2. -/
theorem cell12_meet : iter 234 1297116946 = iter 234 11674052513 := by
  decide +kernel
/-- Cell 13 at j = 274: u = 3235 + 274*16384 = 4492451, B = 2587651858, arrivals 98/98. -/
theorem cell13_arrivals :
    iter 98 2587651858 = 1 ∧ iter 98 23288866721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2587651858 ↔ P 23288866721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 43, value 1025750. -/
theorem cell13_meet : iter 43 2587651858 = iter 43 23288866721 := by
  decide +kernel
/-- Cell 14 at j = 274: u = 11427 + 274*32768 = 8989859, B = 5178158866, arrivals 107/256. -/
theorem cell14_arrivals :
    iter 107 5178158866 = 1 ∧ iter 256 46603429793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5178158866 ↔ P 46603429793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5178158866 ≠ iter k 46603429793 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 274: u = 27811 + 274*131072 = 35941539, B = 20702326546, arrivals 185/185. -/
theorem cell16_arrivals :
    iter 185 20702326546 = 1 ∧ iter 185 186320938913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20702326546 ↔ P 186320938913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 83090144. -/
theorem cell16_meet : iter 46 20702326546 = iter 46 186320938913 := by
  decide +kernel
/-- Cell 17 at j = 274: u = 224419 + 274*262144 = 72051875, B = 41501880082, arrivals 75/202. -/
theorem cell17_arrivals :
    iter 75 41501880082 = 1 ∧ iter 202 373516920737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41501880082 ↔ P 373516920737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 41501880082 ≠ iter k 373516920737 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 274: u = 93347 + 274*524288 = 143748259, B = 82798997266, arrivals 119/103. -/
theorem cell18_arrivals :
    iter 119 82798997266 = 1 ∧ iter 103 745190975393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82798997266 ↔ P 745190975393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 118, value 2. -/
theorem cell18_meet : iter 118 82798997266 = iter 118 745190975393 := by
  decide +kernel
/-- Cell 28 at j = 274: u = 409824419 + 274*452984832 = 124527668387, B = 71727936990994, arrivals 200/200. -/
theorem cell28_arrivals :
    iter 200 71727936990994 = 1 ∧ iter 200 645551432918945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71727936990994 ↔ P 645551432918945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 160, value 7256. -/
theorem cell28_meet : iter 160 71727936990994 = iter 160 645551432918945 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 274: [2, 5, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1266706 ≠ iter k 11400353 ∧
    iter k 10102546 ≠ iter k 90922913 ∧
    iter k 323317522 ≠ iter k 2909857697 ∧
    iter k 5178158866 ≠ iter k 46603429793 ∧
    iter k 41501880082 ≠ iter k 373516920737 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ274
