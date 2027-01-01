set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2533.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2533, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2533 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2533.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2533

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










/-- Cell 0 at j = 2533: u = 0 + 2533*2 = 5066, B = 2918098, arrivals 120/139. -/
theorem cell0_arrivals :
    iter 120 2918098 = 1 ∧ iter 139 26262881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2918098 ↔ P 26262881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2918098 ≠ iter k 26262881 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2533: u = 1 + 2533*4 = 10133, B = 5836690, arrivals 140/205. -/
theorem cell1_arrivals :
    iter 140 5836690 = 1 ∧ iter 205 52530209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5836690 ↔ P 52530209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5836690 ≠ iter k 52530209 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2533: u = 7 + 2533*8 = 20271, B = 11676178, arrivals 206/201. -/
theorem cell2_arrivals :
    iter 206 11676178 = 1 ∧ iter 201 105085601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11676178 ↔ P 105085601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11676178 ≠ iter k 105085601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2533: u = 11 + 2533*16 = 40539, B = 23350546, arrivals 142/142. -/
theorem cell3_arrivals :
    iter 142 23350546 = 1 ∧ iter 142 210154913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23350546 ↔ P 210154913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 20, value 3944855. -/
theorem cell3_meet : iter 20 23350546 = iter 20 210154913 := by
  decide +kernel
/-- Cell 4 at j = 2533: u = 19 + 2533*32 = 81075, B = 46699282, arrivals 208/162. -/
theorem cell4_arrivals :
    iter 208 46699282 = 1 ∧ iter 162 420293537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46699282 ↔ P 420293537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 207, value 2. -/
theorem cell4_meet : iter 207 46699282 = iter 207 420293537 := by
  decide +kernel
/-- Cell 5 at j = 2533: u = 3 + 2533*64 = 162115, B = 93378322, arrivals 106/106. -/
theorem cell5_arrivals :
    iter 106 93378322 = 1 ∧ iter 106 840404897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93378322 ↔ P 840404897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 6655241. -/
theorem cell5_meet : iter 26 93378322 = iter 26 840404897 := by
  decide +kernel
/-- Cell 6 at j = 2533: u = 99 + 2533*128 = 324323, B = 186810130, arrivals 137/210. -/
theorem cell6_arrivals :
    iter 137 186810130 = 1 ∧ iter 210 1681291169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186810130 ↔ P 1681291169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 186810130 ≠ iter k 1681291169 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2533: u = 35 + 2533*256 = 648483, B = 373526290, arrivals 138/138. -/
theorem cell7_arrivals :
    iter 138 373526290 = 1 ∧ iter 138 3361736609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373526290 ↔ P 3361736609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 11831951. -/
theorem cell7_meet : iter 24 373526290 = iter 24 3361736609 := by
  decide +kernel
/-- Cell 8 at j = 2533: u = 419 + 2533*512 = 1297315, B = 747253522, arrivals 123/123. -/
theorem cell8_arrivals :
    iter 123 747253522 = 1 ∧ iter 123 6725281697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 747253522 ↔ P 6725281697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 17752700. -/
theorem cell8_meet : iter 26 747253522 = iter 26 6725281697 := by
  decide +kernel
/-- Cell 9 at j = 2533: u = 675 + 2533*1024 = 2594467, B = 1494413074, arrivals 121/121. -/
theorem cell9_arrivals :
    iter 121 1494413074 = 1 ∧ iter 121 13449717665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1494413074 ↔ P 13449717665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 23668778. -/
theorem cell9_meet : iter 25 1494413074 = iter 25 13449717665 := by
  decide +kernel
/-- Cell 10 at j = 2533: u = 163 + 2533*2048 = 5187747, B = 2988142354, arrivals 141/168. -/
theorem cell10_arrivals :
    iter 141 2988142354 = 1 ∧ iter 168 26893281185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2988142354 ↔ P 26893281185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2988142354 ≠ iter k 26893281185 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2533: u = 1187 + 2533*4096 = 10376355, B = 5976780562, arrivals 215/215. -/
theorem cell11_arrivals :
    iter 215 5976780562 = 1 ∧ iter 215 53791025057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5976780562 ↔ P 53791025057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 79870475. -/
theorem cell11_meet : iter 30 5976780562 = iter 30 53791025057 := by
  decide +kernel
/-- Cell 12 at j = 2533: u = 7331 + 2533*8192 = 20757667, B = 11956416274, arrivals 143/216. -/
theorem cell12_arrivals :
    iter 143 11956416274 = 1 ∧ iter 216 107607746465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11956416274 ↔ P 107607746465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11956416274 ≠ iter k 107607746465 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2533: u = 3235 + 2533*16384 = 41503907, B = 23906250514, arrivals 79/144. -/
theorem cell13_arrivals :
    iter 79 23906250514 = 1 ∧ iter 144 215156254625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23906250514 ↔ P 215156254625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23906250514 ≠ iter k 215156254625 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2533: u = 11427 + 2533*32768 = 83012771, B = 47815356178, arrivals 172/237. -/
theorem cell14_arrivals :
    iter 172 47815356178 = 1 ∧ iter 237 430338205601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47815356178 ↔ P 430338205601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 47815356178 ≠ iter k 430338205601 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2533: u = 27811 + 2533*131072 = 332033187, B = 191251115794, arrivals 155/239. -/
theorem cell16_arrivals :
    iter 155 191251115794 = 1 ∧ iter 239 1721260042145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191251115794 ↔ P 1721260042145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 238, value 2. -/
theorem cell16_meet : iter 238 191251115794 = iter 238 1721260042145 := by
  decide +kernel
/-- Cell 17 at j = 2533: u = 224419 + 2533*262144 = 664235171, B = 382599458578, arrivals 240/132. -/
theorem cell17_arrivals :
    iter 240 382599458578 = 1 ∧ iter 132 3443395127201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382599458578 ↔ P 3443395127201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 239, value 2. -/
theorem cell17_meet : iter 239 382599458578 = iter 239 3443395127201 := by
  decide +kernel
/-- Cell 18 at j = 2533: u = 93347 + 2533*524288 = 1328114851, B = 764994154258, arrivals 176/233. -/
theorem cell18_arrivals :
    iter 176 764994154258 = 1 ∧ iter 233 6884947388321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 764994154258 ↔ P 6884947388321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 764994154258 ≠ iter k 6884947388321 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2533: u = 409824419 + 2533*452984832 = 1147820403875, B = 661144552632082, arrivals 222/154. -/
theorem cell28_arrivals :
    iter 222 661144552632082 = 1 ∧ iter 154 5950300973688737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 661144552632082 ↔ P 5950300973688737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 221, value 2. -/
theorem cell28_meet : iter 221 661144552632082 = iter 221 5950300973688737 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2533: [0, 1, 2, 6, 10, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2918098 ≠ iter k 26262881 ∧
    iter k 5836690 ≠ iter k 52530209 ∧
    iter k 11676178 ≠ iter k 105085601 ∧
    iter k 186810130 ≠ iter k 1681291169 ∧
    iter k 2988142354 ≠ iter k 26893281185 ∧
    iter k 11956416274 ≠ iter k 107607746465 ∧
    iter k 23906250514 ≠ iter k 215156254625 ∧
    iter k 47815356178 ≠ iter k 430338205601 ∧
    iter k 764994154258 ≠ iter k 6884947388321 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2533
