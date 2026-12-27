set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2925.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2925, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2925 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2925.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2925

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










/-- Cell 0 at j = 2925: u = 0 + 2925*2 = 5850, B = 3369682, arrivals 74/125. -/
theorem cell0_arrivals :
    iter 74 3369682 = 1 ∧ iter 125 30327137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3369682 ↔ P 30327137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3369682 ≠ iter k 30327137 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2925: u = 1 + 2925*4 = 11701, B = 6739858, arrivals 191/175. -/
theorem cell1_arrivals :
    iter 191 6739858 = 1 ∧ iter 175 60658721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6739858 ↔ P 60658721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 190, value 2. -/
theorem cell1_meet : iter 190 6739858 = iter 190 60658721 := by
  decide +kernel
/-- Cell 2 at j = 2925: u = 7 + 2925*8 = 23407, B = 13482514, arrivals 157/119. -/
theorem cell2_arrivals :
    iter 157 13482514 = 1 ∧ iter 119 121342625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13482514 ↔ P 121342625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 156, value 2. -/
theorem cell2_meet : iter 156 13482514 = iter 156 121342625 := by
  decide +kernel
/-- Cell 3 at j = 2925: u = 11 + 2925*16 = 46811, B = 26963218, arrivals 128/109. -/
theorem cell3_arrivals :
    iter 128 26963218 = 1 ∧ iter 109 242668961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26963218 ↔ P 242668961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26963218 ≠ iter k 242668961 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2925: u = 19 + 2925*32 = 93619, B = 53924626, arrivals 162/140. -/
theorem cell4_arrivals :
    iter 162 53924626 = 1 ∧ iter 140 485321633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53924626 ↔ P 485321633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 53924626 = iter 161 485321633 := by
  decide +kernel
/-- Cell 5 at j = 2925: u = 3 + 2925*64 = 187203, B = 107829010, arrivals 103/103. -/
theorem cell5_arrivals :
    iter 103 107829010 = 1 ∧ iter 103 970461089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107829010 ↔ P 970461089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 50, value 730316. -/
theorem cell5_meet : iter 50 107829010 = iter 50 970461089 := by
  decide +kernel
/-- Cell 6 at j = 2925: u = 99 + 2925*128 = 374499, B = 215711506, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 215711506 = 1 ∧ iter 115 1941403553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215711506 ↔ P 1941403553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 60, value 3120302. -/
theorem cell6_meet : iter 60 215711506 = iter 60 1941403553 := by
  decide +kernel
/-- Cell 7 at j = 2925: u = 35 + 2925*256 = 748835, B = 431329042, arrivals 181/113. -/
theorem cell7_arrivals :
    iter 181 431329042 = 1 ∧ iter 113 3881961377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431329042 ↔ P 3881961377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 180, value 2. -/
theorem cell7_meet : iter 180 431329042 = iter 180 3881961377 := by
  decide +kernel
/-- Cell 8 at j = 2925: u = 419 + 2925*512 = 1498019, B = 862859026, arrivals 82/163. -/
theorem cell8_arrivals :
    iter 82 862859026 = 1 ∧ iter 163 7765731233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 862859026 ↔ P 7765731233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 862859026 ≠ iter k 7765731233 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2925: u = 675 + 2925*1024 = 2995875, B = 1725624082, arrivals 115/164. -/
theorem cell9_arrivals :
    iter 115 1725624082 = 1 ∧ iter 164 15530616737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1725624082 ↔ P 15530616737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1725624082 ≠ iter k 15530616737 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2925: u = 163 + 2925*2048 = 5990563, B = 3450564370, arrivals 127/222. -/
theorem cell10_arrivals :
    iter 127 3450564370 = 1 ∧ iter 222 31055079329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3450564370 ↔ P 31055079329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3450564370 ≠ iter k 31055079329 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2925: u = 1187 + 2925*4096 = 11981987, B = 6901624594, arrivals 185/101. -/
theorem cell11_arrivals :
    iter 185 6901624594 = 1 ∧ iter 101 62114621345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6901624594 ↔ P 62114621345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 184, value 2. -/
theorem cell11_meet : iter 184 6901624594 = iter 184 62114621345 := by
  decide +kernel
/-- Cell 12 at j = 2925: u = 7331 + 2925*8192 = 23968931, B = 13806104338, arrivals 159/186. -/
theorem cell12_arrivals :
    iter 159 13806104338 = 1 ∧ iter 186 124254939041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13806104338 ↔ P 124254939041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13806104338 ≠ iter k 124254939041 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2925: u = 3235 + 2925*16384 = 47926435, B = 27605626642, arrivals 187/287. -/
theorem cell13_arrivals :
    iter 187 27605626642 = 1 ∧ iter 287 248450639777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27605626642 ↔ P 248450639777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 286, value 2. -/
theorem cell13_meet : iter 286 27605626642 = iter 286 248450639777 := by
  decide +kernel
/-- Cell 14 at j = 2925: u = 11427 + 2925*32768 = 95857827, B = 55214108434, arrivals 139/123. -/
theorem cell14_arrivals :
    iter 139 55214108434 = 1 ∧ iter 123 496926975905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55214108434 ↔ P 496926975905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 138, value 2. -/
theorem cell14_meet : iter 138 55214108434 = iter 138 496926975905 := by
  decide +kernel
/-- Cell 16 at j = 2925: u = 27811 + 2925*131072 = 383413411, B = 220846124818, arrivals 90/106. -/
theorem cell16_arrivals :
    iter 90 220846124818 = 1 ∧ iter 106 1987615123361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220846124818 ↔ P 1987615123361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 105, value 2. -/
theorem cell16_meet : iter 105 220846124818 = iter 105 1987615123361 := by
  decide +kernel
/-- Cell 17 at j = 2925: u = 224419 + 2925*262144 = 766995619, B = 441789476626, arrivals 123/264. -/
theorem cell17_arrivals :
    iter 123 441789476626 = 1 ∧ iter 264 3976105289633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441789476626 ↔ P 3976105289633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 441789476626 ≠ iter k 3976105289633 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2925: u = 93347 + 2925*524288 = 1533635747, B = 883374190354, arrivals 330/292. -/
theorem cell18_arrivals :
    iter 330 883374190354 = 1 ∧ iter 292 7950367713185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 883374190354 ↔ P 7950367713185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 329, value 2. -/
theorem cell18_meet : iter 329 883374190354 = iter 329 7950367713185 := by
  decide +kernel
/-- Cell 28 at j = 2925: u = 409824419 + 2925*452984832 = 1325390458019, B = 763424903819026, arrivals 140/170. -/
theorem cell28_arrivals :
    iter 140 763424903819026 = 1 ∧ iter 170 6870824134371233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 763424903819026 ↔ P 6870824134371233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 169, value 2. -/
theorem cell28_meet : iter 169 763424903819026 = iter 169 6870824134371233 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2925: [0, 3, 8, 9, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3369682 ≠ iter k 30327137 ∧
    iter k 26963218 ≠ iter k 242668961 ∧
    iter k 862859026 ≠ iter k 7765731233 ∧
    iter k 1725624082 ≠ iter k 15530616737 ∧
    iter k 3450564370 ≠ iter k 31055079329 ∧
    iter k 13806104338 ≠ iter k 124254939041 ∧
    iter k 441789476626 ≠ iter k 3976105289633 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2925
