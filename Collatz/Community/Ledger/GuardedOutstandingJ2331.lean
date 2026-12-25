set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2331.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2331, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2331 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2331.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2331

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










/-- Cell 0 at j = 2331: u = 0 + 2331*2 = 4662, B = 2685394, arrivals 123/104. -/
theorem cell0_arrivals :
    iter 123 2685394 = 1 ∧ iter 104 24168545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2685394 ↔ P 24168545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2685394 ≠ iter k 24168545 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2331: u = 1 + 2331*4 = 9325, B = 5371282, arrivals 67/143. -/
theorem cell1_arrivals :
    iter 67 5371282 = 1 ∧ iter 143 48341537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5371282 ↔ P 48341537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 5371282 = iter 142 48341537 := by
  decide +kernel
/-- Cell 2 at j = 2331: u = 7 + 2331*8 = 18655, B = 10745362, arrivals 144/152. -/
theorem cell2_arrivals :
    iter 144 10745362 = 1 ∧ iter 152 96708257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10745362 ↔ P 96708257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 151, value 2. -/
theorem cell2_meet : iter 151 10745362 = iter 151 96708257 := by
  decide +kernel
/-- Cell 3 at j = 2331: u = 11 + 2331*16 = 37307, B = 21488914, arrivals 72/134. -/
theorem cell3_arrivals :
    iter 72 21488914 = 1 ∧ iter 134 193400225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21488914 ↔ P 193400225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 133, value 2. -/
theorem cell3_meet : iter 133 21488914 = iter 133 193400225 := by
  decide +kernel
/-- Cell 4 at j = 2331: u = 19 + 2331*32 = 74611, B = 42976018, arrivals 135/184. -/
theorem cell4_arrivals :
    iter 135 42976018 = 1 ∧ iter 184 386784161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42976018 ↔ P 386784161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 42976018 ≠ iter k 386784161 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2331: u = 3 + 2331*64 = 149187, B = 85931794, arrivals 109/128. -/
theorem cell5_arrivals :
    iter 109 85931794 = 1 ∧ iter 128 773386145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85931794 ↔ P 773386145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 85931794 ≠ iter k 773386145 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2331: u = 99 + 2331*128 = 298467, B = 171917074, arrivals 175/110. -/
theorem cell6_arrivals :
    iter 175 171917074 = 1 ∧ iter 110 1547253665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171917074 ↔ P 1547253665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 171917074 ≠ iter k 1547253665 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2331: u = 35 + 2331*256 = 596771, B = 343740178, arrivals 138/103. -/
theorem cell7_arrivals :
    iter 138 343740178 = 1 ∧ iter 103 3093661601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343740178 ↔ P 3093661601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 343740178 ≠ iter k 3093661601 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2331: u = 419 + 2331*512 = 1193891, B = 687681298, arrivals 74/139. -/
theorem cell8_arrivals :
    iter 74 687681298 = 1 ∧ iter 139 6189131681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 687681298 ↔ P 6189131681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 687681298 ≠ iter k 6189131681 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2331: u = 675 + 2331*1024 = 2387619, B = 1375268626, arrivals 140/151. -/
theorem cell9_arrivals :
    iter 140 1375268626 = 1 ∧ iter 151 12377417633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1375268626 ↔ P 12377417633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1375268626 ≠ iter k 12377417633 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2331: u = 163 + 2331*2048 = 4774051, B = 2749853458, arrivals 106/133. -/
theorem cell10_arrivals :
    iter 106 2749853458 = 1 ∧ iter 133 24748681121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2749853458 ↔ P 24748681121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2749853458 ≠ iter k 24748681121 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2331: u = 1187 + 2331*4096 = 9548963, B = 5500202770, arrivals 126/153. -/
theorem cell11_arrivals :
    iter 126 5500202770 = 1 ∧ iter 153 49501824929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5500202770 ↔ P 49501824929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5500202770 ≠ iter k 49501824929 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2331: u = 7331 + 2331*8192 = 19102883, B = 11003260690, arrivals 154/154. -/
theorem cell12_arrivals :
    iter 154 11003260690 = 1 ∧ iter 154 99029346209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11003260690 ↔ P 99029346209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 36, value 62033195. -/
theorem cell12_meet : iter 36 11003260690 = iter 36 99029346209 := by
  decide +kernel
/-- Cell 13 at j = 2331: u = 3235 + 2331*16384 = 38194339, B = 21999939346, arrivals 163/163. -/
theorem cell13_arrivals :
    iter 163 21999939346 = 1 ∧ iter 163 197999454113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21999939346 ↔ P 197999454113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 112, value 6653. -/
theorem cell13_meet : iter 112 21999939346 = iter 112 197999454113 := by
  decide +kernel
/-- Cell 14 at j = 2331: u = 11427 + 2331*32768 = 76393635, B = 44002733842, arrivals 129/129. -/
theorem cell14_arrivals :
    iter 129 44002733842 = 1 ∧ iter 129 396024604577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44002733842 ↔ P 396024604577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 78, value 590024. -/
theorem cell14_meet : iter 78 44002733842 = iter 78 396024604577 := by
  decide +kernel
/-- Cell 16 at j = 2331: u = 27811 + 2331*131072 = 305556643, B = 176000626450, arrivals 109/109. -/
theorem cell16_arrivals :
    iter 109 176000626450 = 1 ∧ iter 109 1584005638049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176000626450 ↔ P 1584005638049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 348441113. -/
theorem cell16_meet : iter 28 176000626450 = iter 28 1584005638049 := by
  decide +kernel
/-- Cell 17 at j = 2331: u = 224419 + 2331*262144 = 611282083, B = 352098479890, arrivals 186/186. -/
theorem cell17_arrivals :
    iter 186 352098479890 = 1 ∧ iter 186 3168886319009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352098479890 ↔ P 3168886319009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 180, value 20. -/
theorem cell17_meet : iter 180 352098479890 = iter 180 3168886319009 := by
  decide +kernel
/-- Cell 18 at j = 2331: u = 93347 + 2331*524288 = 1222208675, B = 703992196882, arrivals 111/271. -/
theorem cell18_arrivals :
    iter 111 703992196882 = 1 ∧ iter 271 6335929771937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 703992196882 ↔ P 6335929771937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 270, value 2. -/
theorem cell18_meet : iter 270 703992196882 = iter 270 6335929771937 := by
  decide +kernel
/-- Cell 28 at j = 2331: u = 409824419 + 2331*452984832 = 1056317467811, B = 608438861459218, arrivals 211/211. -/
theorem cell28_arrivals :
    iter 211 608438861459218 = 1 ∧ iter 211 5475949753132961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608438861459218 ↔ P 5475949753132961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 86, value 860458673. -/
theorem cell28_meet : iter 86 608438861459218 = iter 86 5475949753132961 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2331: [0, 4, 5, 6, 7, 8, 9, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2685394 ≠ iter k 24168545 ∧
    iter k 42976018 ≠ iter k 386784161 ∧
    iter k 85931794 ≠ iter k 773386145 ∧
    iter k 171917074 ≠ iter k 1547253665 ∧
    iter k 343740178 ≠ iter k 3093661601 ∧
    iter k 687681298 ≠ iter k 6189131681 ∧
    iter k 1375268626 ≠ iter k 12377417633 ∧
    iter k 2749853458 ≠ iter k 24748681121 ∧
    iter k 5500202770 ≠ iter k 49501824929 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ2331
