set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 955.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 955, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 955 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 955.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ955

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










/-- Cell 0 at j = 955: u = 0 + 955*2 = 1910, B = 1100242, arrivals 60/125. -/
theorem cell0_arrivals :
    iter 60 1100242 = 1 ∧ iter 125 9902177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1100242 ↔ P 9902177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1100242 ≠ iter k 9902177 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 955: u = 1 + 955*4 = 3821, B = 2200978, arrivals 129/99. -/
theorem cell1_arrivals :
    iter 129 2200978 = 1 ∧ iter 99 19808801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2200978 ↔ P 19808801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 128, value 2. -/
theorem cell1_meet : iter 128 2200978 = iter 128 19808801 := by
  decide +kernel
/-- Cell 2 at j = 955: u = 7 + 955*8 = 7647, B = 4404754, arrivals 138/111. -/
theorem cell2_arrivals :
    iter 138 4404754 = 1 ∧ iter 111 39642785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4404754 ↔ P 39642785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4404754 ≠ iter k 39642785 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 955: u = 11 + 955*16 = 15291, B = 8807698, arrivals 139/115. -/
theorem cell3_arrivals :
    iter 139 8807698 = 1 ∧ iter 115 79269281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8807698 ↔ P 79269281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 8807698 = iter 138 79269281 := by
  decide +kernel
/-- Cell 4 at j = 955: u = 19 + 955*32 = 30579, B = 17613586, arrivals 102/186. -/
theorem cell4_arrivals :
    iter 102 17613586 = 1 ∧ iter 186 158522273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17613586 ↔ P 158522273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 185, value 2. -/
theorem cell4_meet : iter 185 17613586 = iter 185 158522273 := by
  decide +kernel
/-- Cell 5 at j = 955: u = 3 + 955*64 = 61123, B = 35206930, arrivals 130/206. -/
theorem cell5_arrivals :
    iter 130 35206930 = 1 ∧ iter 206 316862369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35206930 ↔ P 316862369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 205, value 2. -/
theorem cell5_meet : iter 205 35206930 = iter 205 316862369 := by
  decide +kernel
/-- Cell 6 at j = 955: u = 99 + 955*128 = 122339, B = 70467346, arrivals 153/118. -/
theorem cell6_arrivals :
    iter 153 70467346 = 1 ∧ iter 118 634206113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70467346 ↔ P 634206113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 70467346 ≠ iter k 634206113 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 955: u = 35 + 955*256 = 244515, B = 140840722, arrivals 216/105. -/
theorem cell7_arrivals :
    iter 216 140840722 = 1 ∧ iter 105 1267566497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140840722 ↔ P 1267566497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 140840722 ≠ iter k 1267566497 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 955: u = 419 + 955*512 = 489379, B = 281882386, arrivals 190/209. -/
theorem cell8_arrivals :
    iter 190 281882386 = 1 ∧ iter 209 2536941473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281882386 ↔ P 2536941473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 281882386 ≠ iter k 2536941473 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 955: u = 675 + 955*1024 = 978595, B = 563670802, arrivals 126/137. -/
theorem cell9_arrivals :
    iter 126 563670802 = 1 ∧ iter 137 5073037217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563670802 ↔ P 5073037217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 563670802 ≠ iter k 5073037217 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 955: u = 163 + 955*2048 = 1956003, B = 1126657810, arrivals 127/211. -/
theorem cell10_arrivals :
    iter 127 1126657810 = 1 ∧ iter 211 10139920289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1126657810 ↔ P 10139920289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 210, value 2. -/
theorem cell10_meet : iter 210 1126657810 = iter 210 10139920289 := by
  decide +kernel
/-- Cell 11 at j = 955: u = 1187 + 955*4096 = 3912867, B = 2253811474, arrivals 193/158. -/
theorem cell11_arrivals :
    iter 193 2253811474 = 1 ∧ iter 158 20284303265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2253811474 ↔ P 20284303265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2253811474 ≠ iter k 20284303265 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 955: u = 7331 + 955*8192 = 7830691, B = 4510478098, arrivals 140/156. -/
theorem cell12_arrivals :
    iter 140 4510478098 = 1 ∧ iter 156 40594302881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4510478098 ↔ P 40594302881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 2. -/
theorem cell12_meet : iter 155 4510478098 = iter 155 40594302881 := by
  decide +kernel
/-- Cell 13 at j = 955: u = 3235 + 955*16384 = 15649955, B = 9014374162, arrivals 149/95. -/
theorem cell13_arrivals :
    iter 149 9014374162 = 1 ∧ iter 95 81129367457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9014374162 ↔ P 81129367457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 148, value 2. -/
theorem cell13_meet : iter 148 9014374162 = iter 148 81129367457 := by
  decide +kernel
/-- Cell 14 at j = 955: u = 11427 + 955*32768 = 31304867, B = 18031603474, arrivals 158/215. -/
theorem cell14_arrivals :
    iter 158 18031603474 = 1 ∧ iter 215 162284431265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18031603474 ↔ P 162284431265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18031603474 ≠ iter k 162284431265 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 955: u = 27811 + 955*131072 = 125201571, B = 72116104978, arrivals 217/217. -/
theorem cell16_arrivals :
    iter 217 72116104978 = 1 ∧ iter 217 649044944801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72116104978 ↔ P 649044944801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 142773446. -/
theorem cell16_meet : iter 28 72116104978 = iter 28 649044944801 := by
  decide +kernel
/-- Cell 17 at j = 955: u = 224419 + 955*262144 = 250571939, B = 144329436946, arrivals 129/153. -/
theorem cell17_arrivals :
    iter 129 144329436946 = 1 ∧ iter 153 1298964932513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144329436946 ↔ P 1298964932513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 152, value 2. -/
theorem cell17_meet : iter 152 144329436946 = iter 152 1298964932513 := by
  decide +kernel
/-- Cell 18 at j = 955: u = 93347 + 955*524288 = 500788387, B = 288454110994, arrivals 100/162. -/
theorem cell18_arrivals :
    iter 100 288454110994 = 1 ∧ iter 162 2596086998945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288454110994 ↔ P 2596086998945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 288454110994 = iter 161 2596086998945 := by
  decide +kernel
/-- Cell 28 at j = 955: u = 409824419 + 955*452984832 = 433010338979, B = 249413955251986, arrivals 205/159. -/
theorem cell28_arrivals :
    iter 205 249413955251986 = 1 ∧ iter 159 2244725597267873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249413955251986 ↔ P 2244725597267873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 204, value 2. -/
theorem cell28_meet : iter 204 249413955251986 = iter 204 2244725597267873 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 955: [0, 2, 6, 7, 8, 9, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1100242 ≠ iter k 9902177 ∧
    iter k 4404754 ≠ iter k 39642785 ∧
    iter k 70467346 ≠ iter k 634206113 ∧
    iter k 140840722 ≠ iter k 1267566497 ∧
    iter k 281882386 ≠ iter k 2536941473 ∧
    iter k 563670802 ≠ iter k 5073037217 ∧
    iter k 2253811474 ≠ iter k 20284303265 ∧
    iter k 18031603474 ≠ iter k 162284431265 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ955
