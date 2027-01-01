set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4068.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4068, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4068 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4068.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4068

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










/-- Cell 0 at j = 4068: u = 0 + 4068*2 = 8136, B = 4686418, arrivals 103/135. -/
theorem cell0_arrivals :
    iter 103 4686418 = 1 ∧ iter 135 42177761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4686418 ↔ P 42177761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 134, value 2. -/
theorem cell0_meet : iter 134 4686418 = iter 134 42177761 := by
  decide +kernel
/-- Cell 1 at j = 4068: u = 1 + 4068*4 = 16273, B = 9373330, arrivals 120/136. -/
theorem cell1_arrivals :
    iter 120 9373330 = 1 ∧ iter 136 84359969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9373330 ↔ P 84359969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 2. -/
theorem cell1_meet : iter 135 9373330 = iter 135 84359969 := by
  decide +kernel
/-- Cell 2 at j = 4068: u = 7 + 4068*8 = 32551, B = 18749458, arrivals 121/175. -/
theorem cell2_arrivals :
    iter 121 18749458 = 1 ∧ iter 175 168745121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18749458 ↔ P 168745121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 174, value 2. -/
theorem cell2_meet : iter 174 18749458 = iter 174 168745121 := by
  decide +kernel
/-- Cell 3 at j = 4068: u = 11 + 4068*16 = 65099, B = 37497106, arrivals 122/122. -/
theorem cell3_arrivals :
    iter 122 37497106 = 1 ∧ iter 122 337473953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37497106 ↔ P 337473953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 93, value 911. -/
theorem cell3_meet : iter 93 37497106 = iter 93 337473953 := by
  decide +kernel
/-- Cell 4 at j = 4068: u = 19 + 4068*32 = 130195, B = 74992402, arrivals 112/112. -/
theorem cell4_arrivals :
    iter 112 74992402 = 1 ∧ iter 112 674931617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74992402 ↔ P 674931617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 19, value 2815391. -/
theorem cell4_meet : iter 19 74992402 = iter 19 674931617 := by
  decide +kernel
/-- Cell 5 at j = 4068: u = 3 + 4068*64 = 260355, B = 149964562, arrivals 205/208. -/
theorem cell5_arrivals :
    iter 205 149964562 = 1 ∧ iter 208 1349681057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149964562 ↔ P 1349681057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 149964562 ≠ iter k 1349681057 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4068: u = 99 + 4068*128 = 520803, B = 299982610, arrivals 141/125. -/
theorem cell6_arrivals :
    iter 141 299982610 = 1 ∧ iter 125 2699843489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299982610 ↔ P 2699843489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 140, value 2. -/
theorem cell6_meet : iter 140 299982610 = iter 140 2699843489 := by
  decide +kernel
/-- Cell 7 at j = 4068: u = 35 + 4068*256 = 1041443, B = 599871250, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 599871250 = 1 ∧ iter 142 5398841249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599871250 ↔ P 5398841249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 60054860. -/
theorem cell7_meet : iter 16 599871250 = iter 16 5398841249 := by
  decide +kernel
/-- Cell 8 at j = 4068: u = 419 + 4068*512 = 2083235, B = 1199943442, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 1199943442 = 1 ∧ iter 143 10799490977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1199943442 ↔ P 10799490977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 75, value 14303. -/
theorem cell8_meet : iter 75 1199943442 = iter 75 10799490977 := by
  decide +kernel
/-- Cell 9 at j = 4068: u = 675 + 4068*1024 = 4166307, B = 2399792914, arrivals 201/201. -/
theorem cell9_arrivals :
    iter 201 2399792914 = 1 ∧ iter 201 21598136225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2399792914 ↔ P 21598136225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 32069540. -/
theorem cell9_meet : iter 30 2399792914 = iter 30 21598136225 := by
  decide +kernel
/-- Cell 10 at j = 4068: u = 163 + 4068*2048 = 8331427, B = 4798902034, arrivals 113/202. -/
theorem cell10_arrivals :
    iter 113 4798902034 = 1 ∧ iter 202 43190118305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4798902034 ↔ P 43190118305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4798902034 ≠ iter k 43190118305 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4068: u = 1187 + 4068*4096 = 16663715, B = 9598299922, arrivals 114/146. -/
theorem cell11_arrivals :
    iter 114 9598299922 = 1 ∧ iter 146 86384699297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9598299922 ↔ P 86384699297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 145, value 2. -/
theorem cell11_meet : iter 145 9598299922 = iter 145 86384699297 := by
  decide +kernel
/-- Cell 12 at j = 4068: u = 7331 + 4068*8192 = 33332387, B = 19199454994, arrivals 131/204. -/
theorem cell12_arrivals :
    iter 131 19199454994 = 1 ∧ iter 204 172795094945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19199454994 ↔ P 172795094945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19199454994 ≠ iter k 172795094945 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4068: u = 3235 + 4068*16384 = 66653347, B = 38392327954, arrivals 102/224. -/
theorem cell13_arrivals :
    iter 102 38392327954 = 1 ∧ iter 224 345530951585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38392327954 ↔ P 345530951585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 223, value 2. -/
theorem cell13_meet : iter 223 38392327954 = iter 223 345530951585 := by
  decide +kernel
/-- Cell 14 at j = 4068: u = 11427 + 4068*32768 = 133311651, B = 76787511058, arrivals 168/320. -/
theorem cell14_arrivals :
    iter 168 76787511058 = 1 ∧ iter 320 691087599521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76787511058 ↔ P 691087599521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 319, value 2. -/
theorem cell14_meet : iter 319 76787511058 = iter 319 691087599521 := by
  decide +kernel
/-- Cell 16 at j = 4068: u = 27811 + 4068*131072 = 533228707, B = 307139735314, arrivals 219/151. -/
theorem cell16_arrivals :
    iter 219 307139735314 = 1 ∧ iter 151 2764257617825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307139735314 ↔ P 2764257617825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 218, value 2. -/
theorem cell16_meet : iter 218 307139735314 = iter 218 2764257617825 := by
  decide +kernel
/-- Cell 17 at j = 4068: u = 224419 + 4068*262144 = 1066626211, B = 614376697618, arrivals 209/190. -/
theorem cell17_arrivals :
    iter 209 614376697618 = 1 ∧ iter 190 5529390278561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614376697618 ↔ P 5529390278561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 614376697618 ≠ iter k 5529390278561 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4068: u = 93347 + 4068*524288 = 2132896931, B = 1228548632338, arrivals 107/175. -/
theorem cell18_arrivals :
    iter 107 1228548632338 = 1 ∧ iter 175 11056937691041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1228548632338 ↔ P 11056937691041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 174, value 2. -/
theorem cell18_meet : iter 174 1228548632338 = iter 174 11056937691041 := by
  decide +kernel
/-- Cell 28 at j = 4068: u = 409824419 + 4068*452984832 = 1843152120995, B = 1061655621693202, arrivals 196/215. -/
theorem cell28_arrivals :
    iter 196 1061655621693202 = 1 ∧ iter 215 9554900595238817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1061655621693202 ↔ P 9554900595238817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1061655621693202 ≠ iter k 9554900595238817 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 4068: [5, 10, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 149964562 ≠ iter k 1349681057 ∧
    iter k 4798902034 ≠ iter k 43190118305 ∧
    iter k 19199454994 ≠ iter k 172795094945 ∧
    iter k 614376697618 ≠ iter k 5529390278561 ∧
    iter k 1061655621693202 ≠ iter k 9554900595238817 :=
  ⟨cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4068
