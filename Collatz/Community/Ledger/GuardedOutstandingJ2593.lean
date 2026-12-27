set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2593.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2593, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2593 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2593.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2593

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










/-- Cell 0 at j = 2593: u = 0 + 2593*2 = 5186, B = 2987218, arrivals 139/185. -/
theorem cell0_arrivals :
    iter 139 2987218 = 1 ∧ iter 185 26884961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2987218 ↔ P 26884961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 184, value 2. -/
theorem cell0_meet : iter 184 2987218 = iter 184 26884961 := by
  decide +kernel
/-- Cell 1 at j = 2593: u = 1 + 2593*4 = 10373, B = 5974930, arrivals 83/121. -/
theorem cell1_arrivals :
    iter 83 5974930 = 1 ∧ iter 121 53774369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5974930 ↔ P 53774369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 5974930 = iter 120 53774369 := by
  decide +kernel
/-- Cell 2 at j = 2593: u = 7 + 2593*8 = 20751, B = 11952658, arrivals 49/84. -/
theorem cell2_arrivals :
    iter 49 11952658 = 1 ∧ iter 84 107573921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11952658 ↔ P 107573921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11952658 ≠ iter k 107573921 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2593: u = 11 + 2593*16 = 41499, B = 23903506, arrivals 104/112. -/
theorem cell3_arrivals :
    iter 104 23903506 = 1 ∧ iter 112 215131553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23903506 ↔ P 215131553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 111, value 2. -/
theorem cell3_meet : iter 111 23903506 = iter 111 215131553 := by
  decide +kernel
/-- Cell 4 at j = 2593: u = 19 + 2593*32 = 82995, B = 47805202, arrivals 86/86. -/
theorem cell4_arrivals :
    iter 86 47805202 = 1 ∧ iter 86 430246817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47805202 ↔ P 430246817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 26, value 10221491. -/
theorem cell4_meet : iter 26 47805202 = iter 26 430246817 := by
  decide +kernel
/-- Cell 5 at j = 2593: u = 3 + 2593*64 = 165955, B = 95590162, arrivals 171/171. -/
theorem cell5_arrivals :
    iter 171 95590162 = 1 ∧ iter 171 860311457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95590162 ↔ P 860311457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 39, value 1818821. -/
theorem cell5_meet : iter 39 95590162 = iter 39 860311457 := by
  decide +kernel
/-- Cell 6 at j = 2593: u = 99 + 2593*128 = 332003, B = 191233810, arrivals 88/191. -/
theorem cell6_arrivals :
    iter 88 191233810 = 1 ∧ iter 191 1721104289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191233810 ↔ P 1721104289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 191233810 ≠ iter k 1721104289 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2593: u = 35 + 2593*256 = 663843, B = 382373650, arrivals 192/192. -/
theorem cell7_arrivals :
    iter 192 382373650 = 1 ∧ iter 192 3441362849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382373650 ↔ P 3441362849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 57420812. -/
theorem cell7_meet : iter 17 382373650 = iter 17 3441362849 := by
  decide +kernel
/-- Cell 8 at j = 2593: u = 419 + 2593*512 = 1328035, B = 764948242, arrivals 90/90. -/
theorem cell8_arrivals :
    iter 90 764948242 = 1 ∧ iter 90 6884534177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 764948242 ↔ P 6884534177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 96923081. -/
theorem cell8_meet : iter 22 764948242 = iter 22 6884534177 := by
  decide +kernel
/-- Cell 9 at j = 2593: u = 675 + 2593*1024 = 2655907, B = 1529802514, arrivals 240/118. -/
theorem cell9_arrivals :
    iter 240 1529802514 = 1 ∧ iter 118 13768222625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1529802514 ↔ P 13768222625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 239, value 2. -/
theorem cell9_meet : iter 239 1529802514 = iter 239 13768222625 := by
  decide +kernel
/-- Cell 10 at j = 2593: u = 163 + 2593*2048 = 5310627, B = 3058921234, arrivals 111/157. -/
theorem cell10_arrivals :
    iter 111 3058921234 = 1 ∧ iter 157 27530291105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3058921234 ↔ P 27530291105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 156, value 2. -/
theorem cell10_meet : iter 156 3058921234 = iter 156 27530291105 := by
  decide +kernel
/-- Cell 11 at j = 2593: u = 1187 + 2593*4096 = 10622115, B = 6118338322, arrivals 177/215. -/
theorem cell11_arrivals :
    iter 177 6118338322 = 1 ∧ iter 215 55065044897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6118338322 ↔ P 55065044897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 214, value 2. -/
theorem cell11_meet : iter 214 6118338322 = iter 214 55065044897 := by
  decide +kernel
/-- Cell 12 at j = 2593: u = 7331 + 2593*8192 = 21249187, B = 12239531794, arrivals 94/124. -/
theorem cell12_arrivals :
    iter 94 12239531794 = 1 ∧ iter 124 110155786145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12239531794 ↔ P 110155786145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 123, value 2. -/
theorem cell12_meet : iter 123 12239531794 = iter 123 110155786145 := by
  decide +kernel
/-- Cell 13 at j = 2593: u = 3235 + 2593*16384 = 42486947, B = 24472481554, arrivals 217/179. -/
theorem cell13_arrivals :
    iter 217 24472481554 = 1 ∧ iter 179 220252333985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24472481554 ↔ P 220252333985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 24472481554 = iter 216 220252333985 := by
  decide +kernel
/-- Cell 14 at j = 2593: u = 11427 + 2593*32768 = 84978851, B = 48947818258, arrivals 161/161. -/
theorem cell14_arrivals :
    iter 161 48947818258 = 1 ∧ iter 161 440530364321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48947818258 ↔ P 440530364321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 52, value 3069614. -/
theorem cell14_meet : iter 52 48947818258 = iter 52 440530364321 := by
  decide +kernel
/-- Cell 16 at j = 2593: u = 27811 + 2593*131072 = 339897507, B = 195780964114, arrivals 163/128. -/
theorem cell16_arrivals :
    iter 163 195780964114 = 1 ∧ iter 128 1762028677025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195780964114 ↔ P 1762028677025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 195780964114 ≠ iter k 1762028677025 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2593: u = 224419 + 2593*262144 = 679963811, B = 391659155218, arrivals 202/248. -/
theorem cell17_arrivals :
    iter 202 391659155218 = 1 ∧ iter 248 3524932396961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391659155218 ↔ P 3524932396961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 247, value 2. -/
theorem cell17_meet : iter 247 391659155218 = iter 247 3524932396961 := by
  decide +kernel
/-- Cell 18 at j = 2593: u = 93347 + 2593*524288 = 1359572131, B = 783113547538, arrivals 130/211. -/
theorem cell18_arrivals :
    iter 130 783113547538 = 1 ∧ iter 211 7048021927841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 783113547538 ↔ P 7048021927841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 783113547538 ≠ iter k 7048021927841 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2593: u = 409824419 + 2593*452984832 = 1174999493795, B = 676799708426002, arrivals 132/273. -/
theorem cell28_arrivals :
    iter 132 676799708426002 = 1 ∧ iter 273 6091197375834017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 676799708426002 ↔ P 6091197375834017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 676799708426002 ≠ iter k 6091197375834017 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2593: [2, 6, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11952658 ≠ iter k 107573921 ∧
    iter k 191233810 ≠ iter k 1721104289 ∧
    iter k 195780964114 ≠ iter k 1762028677025 ∧
    iter k 783113547538 ≠ iter k 7048021927841 ∧
    iter k 676799708426002 ≠ iter k 6091197375834017 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2593
