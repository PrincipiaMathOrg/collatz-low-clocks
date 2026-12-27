set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3059.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3059, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3059 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3059.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3059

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










/-- Cell 0 at j = 3059: u = 0 + 3059*2 = 6118, B = 3524050, arrivals 52/190. -/
theorem cell0_arrivals :
    iter 52 3524050 = 1 ∧ iter 190 31716449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3524050 ↔ P 31716449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 189, value 2. -/
theorem cell0_meet : iter 189 3524050 = iter 189 31716449 := by
  decide +kernel
/-- Cell 1 at j = 3059: u = 1 + 3059*4 = 12237, B = 7048594, arrivals 115/153. -/
theorem cell1_arrivals :
    iter 115 7048594 = 1 ∧ iter 153 63437345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7048594 ↔ P 63437345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 152, value 2. -/
theorem cell1_meet : iter 152 7048594 = iter 152 63437345 := by
  decide +kernel
/-- Cell 2 at j = 3059: u = 7 + 3059*8 = 24479, B = 14099986, arrivals 70/135. -/
theorem cell2_arrivals :
    iter 70 14099986 = 1 ∧ iter 135 126899873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14099986 ↔ P 126899873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14099986 ≠ iter k 126899873 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3059: u = 11 + 3059*16 = 48955, B = 28198162, arrivals 74/120. -/
theorem cell3_arrivals :
    iter 74 28198162 = 1 ∧ iter 120 253783457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28198162 ↔ P 253783457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 119, value 2. -/
theorem cell3_meet : iter 119 28198162 = iter 119 253783457 := by
  decide +kernel
/-- Cell 4 at j = 3059: u = 19 + 3059*32 = 97907, B = 56394514, arrivals 118/148. -/
theorem cell4_arrivals :
    iter 118 56394514 = 1 ∧ iter 148 507550625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56394514 ↔ P 507550625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 56394514 = iter 147 507550625 := by
  decide +kernel
/-- Cell 5 at j = 3059: u = 3 + 3059*64 = 195779, B = 112768786, arrivals 130/195. -/
theorem cell5_arrivals :
    iter 130 112768786 = 1 ∧ iter 195 1014919073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112768786 ↔ P 1014919073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 112768786 ≠ iter k 1014919073 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3059: u = 99 + 3059*128 = 391651, B = 225591058, arrivals 150/123. -/
theorem cell6_arrivals :
    iter 150 225591058 = 1 ∧ iter 123 2030319521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225591058 ↔ P 2030319521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 225591058 ≠ iter k 2030319521 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3059: u = 35 + 3059*256 = 783139, B = 451088146, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 451088146 = 1 ∧ iter 124 4059793313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451088146 ↔ P 4059793313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 152414156. -/
theorem cell7_meet : iter 19 451088146 = iter 19 4059793313 := by
  decide +kernel
/-- Cell 8 at j = 3059: u = 419 + 3059*512 = 1566627, B = 902377234, arrivals 152/133. -/
theorem cell8_arrivals :
    iter 152 902377234 = 1 ∧ iter 133 8121395105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 902377234 ↔ P 8121395105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 902377234 ≠ iter k 8121395105 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3059: u = 675 + 3059*1024 = 3133091, B = 1804660498, arrivals 123/153. -/
theorem cell9_arrivals :
    iter 123 1804660498 = 1 ∧ iter 153 16241944481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1804660498 ↔ P 16241944481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 152, value 2. -/
theorem cell9_meet : iter 152 1804660498 = iter 152 16241944481 := by
  decide +kernel
/-- Cell 10 at j = 3059: u = 163 + 3059*2048 = 6264995, B = 3608637202, arrivals 127/127. -/
theorem cell10_arrivals :
    iter 127 3608637202 = 1 ∧ iter 127 32477734817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3608637202 ↔ P 32477734817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 48, value 402320. -/
theorem cell10_meet : iter 48 3608637202 = iter 48 32477734817 := by
  decide +kernel
/-- Cell 11 at j = 3059: u = 1187 + 3059*4096 = 12530851, B = 7217770258, arrivals 128/185. -/
theorem cell11_arrivals :
    iter 128 7217770258 = 1 ∧ iter 185 64959932321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7217770258 ↔ P 64959932321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7217770258 ≠ iter k 64959932321 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3059: u = 7331 + 3059*8192 = 25066659, B = 14438395666, arrivals 137/297. -/
theorem cell12_arrivals :
    iter 137 14438395666 = 1 ∧ iter 297 129945560993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14438395666 ↔ P 129945560993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 296, value 2. -/
theorem cell12_meet : iter 296 14438395666 = iter 296 129945560993 := by
  decide +kernel
/-- Cell 13 at j = 3059: u = 3235 + 3059*16384 = 50121891, B = 28870209298, arrivals 130/130. -/
theorem cell13_arrivals :
    iter 130 28870209298 = 1 ∧ iter 130 259831883681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28870209298 ↔ P 259831883681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 94, value 479. -/
theorem cell13_meet : iter 94 28870209298 = iter 94 259831883681 := by
  decide +kernel
/-- Cell 14 at j = 3059: u = 11427 + 3059*32768 = 100248739, B = 57743273746, arrivals 85/204. -/
theorem cell14_arrivals :
    iter 85 57743273746 = 1 ∧ iter 204 519689463713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57743273746 ↔ P 519689463713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 57743273746 ≠ iter k 519689463713 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3059: u = 27811 + 3059*131072 = 400977059, B = 230962786066, arrivals 168/190. -/
theorem cell16_arrivals :
    iter 168 230962786066 = 1 ∧ iter 190 2078665074593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230962786066 ↔ P 2078665074593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 189, value 2. -/
theorem cell16_meet : iter 189 230962786066 = iter 189 2078665074593 := by
  decide +kernel
/-- Cell 17 at j = 3059: u = 224419 + 3059*262144 = 802122915, B = 462022799122, arrivals 134/134. -/
theorem cell17_arrivals :
    iter 134 462022799122 = 1 ∧ iter 134 4158205192097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462022799122 ↔ P 4158205192097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 65, value 23205656. -/
theorem cell17_meet : iter 65 462022799122 = iter 65 4158205192097 := by
  decide +kernel
/-- Cell 18 at j = 3059: u = 93347 + 3059*524288 = 1603890339, B = 923840835346, arrivals 151/192. -/
theorem cell18_arrivals :
    iter 151 923840835346 = 1 ∧ iter 192 8314567518113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 923840835346 ↔ P 8314567518113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 923840835346 ≠ iter k 8314567518113 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3059: u = 409824419 + 3059*452984832 = 1386090425507, B = 798388085092114, arrivals 197/221. -/
theorem cell28_arrivals :
    iter 197 798388085092114 = 1 ∧ iter 221 7185492765829025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 798388085092114 ↔ P 7185492765829025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 220, value 2. -/
theorem cell28_meet : iter 220 798388085092114 = iter 220 7185492765829025 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3059: [2, 5, 6, 8, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14099986 ≠ iter k 126899873 ∧
    iter k 112768786 ≠ iter k 1014919073 ∧
    iter k 225591058 ≠ iter k 2030319521 ∧
    iter k 902377234 ≠ iter k 8121395105 ∧
    iter k 7217770258 ≠ iter k 64959932321 ∧
    iter k 57743273746 ≠ iter k 519689463713 ∧
    iter k 923840835346 ≠ iter k 8314567518113 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3059
