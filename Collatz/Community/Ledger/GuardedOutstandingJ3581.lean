set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3581.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3581, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3581 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3581.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3581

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










/-- Cell 0 at j = 3581: u = 0 + 3581*2 = 7162, B = 4125394, arrivals 73/111. -/
theorem cell0_arrivals :
    iter 73 4125394 = 1 ∧ iter 111 37128545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4125394 ↔ P 37128545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 4125394 = iter 110 37128545 := by
  decide +kernel
/-- Cell 1 at j = 3581: u = 1 + 3581*4 = 14325, B = 8251282, arrivals 74/139. -/
theorem cell1_arrivals :
    iter 74 8251282 = 1 ∧ iter 139 74261537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8251282 ↔ P 74261537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8251282 ≠ iter k 74261537 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3581: u = 7 + 3581*8 = 28655, B = 16505362, arrivals 75/170. -/
theorem cell2_arrivals :
    iter 75 16505362 = 1 ∧ iter 170 148548257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16505362 ↔ P 148548257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16505362 ≠ iter k 148548257 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3581: u = 11 + 3581*16 = 57307, B = 33008914, arrivals 133/68. -/
theorem cell3_arrivals :
    iter 133 33008914 = 1 ∧ iter 68 297080225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33008914 ↔ P 297080225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33008914 ≠ iter k 297080225 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3581: u = 19 + 3581*32 = 114611, B = 66016018, arrivals 77/77. -/
theorem cell4_arrivals :
    iter 77 66016018 = 1 ∧ iter 77 594144161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66016018 ↔ P 594144161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 30, value 294068. -/
theorem cell4_meet : iter 30 66016018 = iter 30 594144161 := by
  decide +kernel
/-- Cell 5 at j = 3581: u = 3 + 3581*64 = 229187, B = 132011794, arrivals 116/116. -/
theorem cell5_arrivals :
    iter 116 132011794 = 1 ∧ iter 116 1188106145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132011794 ↔ P 1188106145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 37634870. -/
theorem cell5_meet : iter 24 132011794 = iter 24 1188106145 := by
  decide +kernel
/-- Cell 6 at j = 3581: u = 99 + 3581*128 = 458467, B = 264077074, arrivals 117/155. -/
theorem cell6_arrivals :
    iter 117 264077074 = 1 ∧ iter 155 2376693665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264077074 ↔ P 2376693665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 154, value 2. -/
theorem cell6_meet : iter 154 264077074 = iter 154 2376693665 := by
  decide +kernel
/-- Cell 7 at j = 3581: u = 35 + 3581*256 = 916771, B = 528060178, arrivals 202/129. -/
theorem cell7_arrivals :
    iter 202 528060178 = 1 ∧ iter 129 4752541601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528060178 ↔ P 4752541601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 528060178 ≠ iter k 4752541601 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3581: u = 419 + 3581*512 = 1833891, B = 1056321298, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 1056321298 = 1 ∧ iter 157 9506891681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1056321298 ↔ P 9506891681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 25095305. -/
theorem cell8_meet : iter 26 1056321298 = iter 26 9506891681 := by
  decide +kernel
/-- Cell 9 at j = 3581: u = 675 + 3581*1024 = 3667619, B = 2112548626, arrivals 82/166. -/
theorem cell9_arrivals :
    iter 82 2112548626 = 1 ∧ iter 166 19012937633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2112548626 ↔ P 19012937633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 165, value 2. -/
theorem cell9_meet : iter 165 2112548626 = iter 165 19012937633 := by
  decide +kernel
/-- Cell 10 at j = 3581: u = 163 + 3581*2048 = 7334051, B = 4224413458, arrivals 121/121. -/
theorem cell10_arrivals :
    iter 121 4224413458 = 1 ∧ iter 121 38019721121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4224413458 ↔ P 38019721121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 55, value 8046983. -/
theorem cell10_meet : iter 55 4224413458 = iter 55 38019721121 := by
  decide +kernel
/-- Cell 11 at j = 3581: u = 1187 + 3581*4096 = 14668963, B = 8449322770, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 8449322770 = 1 ∧ iter 149 76043904929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8449322770 ↔ P 76043904929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 100, value 14357. -/
theorem cell11_meet : iter 100 8449322770 = iter 100 76043904929 := by
  decide +kernel
/-- Cell 12 at j = 3581: u = 7331 + 3581*8192 = 29342883, B = 16901500690, arrivals 85/180. -/
theorem cell12_arrivals :
    iter 85 16901500690 = 1 ∧ iter 180 152113506209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16901500690 ↔ P 152113506209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16901500690 ≠ iter k 152113506209 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3581: u = 3235 + 3581*16384 = 58674339, B = 33796419346, arrivals 151/151. -/
theorem cell13_arrivals :
    iter 151 33796419346 = 1 ∧ iter 151 304167774113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33796419346 ↔ P 304167774113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 106, value 2693. -/
theorem cell13_meet : iter 106 33796419346 = iter 106 304167774113 := by
  decide +kernel
/-- Cell 14 at j = 3581: u = 11427 + 3581*32768 = 117353635, B = 67595693842, arrivals 155/209. -/
theorem cell14_arrivals :
    iter 155 67595693842 = 1 ∧ iter 209 608361244577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67595693842 ↔ P 608361244577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 67595693842 = iter 208 608361244577 := by
  decide +kernel
/-- Cell 16 at j = 3581: u = 27811 + 3581*131072 = 469396643, B = 270372466450, arrivals 165/314. -/
theorem cell16_arrivals :
    iter 165 270372466450 = 1 ∧ iter 314 2433352198049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270372466450 ↔ P 2433352198049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 270372466450 ≠ iter k 2433352198049 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3581: u = 224419 + 3581*262144 = 938962083, B = 540842159890, arrivals 155/128. -/
theorem cell17_arrivals :
    iter 155 540842159890 = 1 ∧ iter 128 4867579439009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540842159890 ↔ P 4867579439009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 540842159890 ≠ iter k 4867579439009 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3581: u = 93347 + 3581*524288 = 1877568675, B = 1081479556882, arrivals 251/213. -/
theorem cell18_arrivals :
    iter 251 1081479556882 = 1 ∧ iter 213 9733316011937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1081479556882 ↔ P 9733316011937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 250, value 2. -/
theorem cell18_meet : iter 250 1081479556882 = iter 250 9733316011937 := by
  decide +kernel
/-- Cell 28 at j = 3581: u = 409824419 + 3581*452984832 = 1622548507811, B = 934587940499218, arrivals 218/237. -/
theorem cell28_arrivals :
    iter 218 934587940499218 = 1 ∧ iter 237 8411291464492961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 934587940499218 ↔ P 8411291464492961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 934587940499218 ≠ iter k 8411291464492961 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3581: [1, 2, 3, 7, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8251282 ≠ iter k 74261537 ∧
    iter k 16505362 ≠ iter k 148548257 ∧
    iter k 33008914 ≠ iter k 297080225 ∧
    iter k 528060178 ≠ iter k 4752541601 ∧
    iter k 16901500690 ≠ iter k 152113506209 ∧
    iter k 270372466450 ≠ iter k 2433352198049 ∧
    iter k 540842159890 ≠ iter k 4867579439009 ∧
    iter k 934587940499218 ≠ iter k 8411291464492961 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3581
