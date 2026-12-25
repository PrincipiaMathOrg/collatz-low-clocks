set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2779.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2779, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2779 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2779.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2779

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










/-- Cell 0 at j = 2779: u = 0 + 2779*2 = 5558, B = 3201490, arrivals 109/66. -/
theorem cell0_arrivals :
    iter 109 3201490 = 1 ∧ iter 66 28813409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3201490 ↔ P 28813409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3201490 ≠ iter k 28813409 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2779: u = 1 + 2779*4 = 11117, B = 6403474, arrivals 156/156. -/
theorem cell1_arrivals :
    iter 156 6403474 = 1 ∧ iter 156 57631265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6403474 ↔ P 57631265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 40, value 6770. -/
theorem cell1_meet : iter 40 6403474 = iter 40 57631265 := by
  decide +kernel
/-- Cell 2 at j = 2779: u = 7 + 2779*8 = 22239, B = 12809746, arrivals 157/103. -/
theorem cell2_arrivals :
    iter 157 12809746 = 1 ∧ iter 103 115287713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12809746 ↔ P 115287713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 156, value 2. -/
theorem cell2_meet : iter 156 12809746 = iter 156 115287713 := by
  decide +kernel
/-- Cell 3 at j = 2779: u = 11 + 2779*16 = 44475, B = 25617682, arrivals 85/139. -/
theorem cell3_arrivals :
    iter 85 25617682 = 1 ∧ iter 139 230559137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25617682 ↔ P 230559137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 25617682 = iter 138 230559137 := by
  decide +kernel
/-- Cell 4 at j = 2779: u = 19 + 2779*32 = 88947, B = 51233554, arrivals 140/243. -/
theorem cell4_arrivals :
    iter 140 51233554 = 1 ∧ iter 243 461101985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51233554 ↔ P 461101985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51233554 ≠ iter k 461101985 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2779: u = 3 + 2779*64 = 177859, B = 102446866, arrivals 141/133. -/
theorem cell5_arrivals :
    iter 141 102446866 = 1 ∧ iter 133 922021793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102446866 ↔ P 922021793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 140, value 2. -/
theorem cell5_meet : iter 140 102446866 = iter 140 922021793 := by
  decide +kernel
/-- Cell 6 at j = 2779: u = 99 + 2779*128 = 355811, B = 204947218, arrivals 142/142. -/
theorem cell6_arrivals :
    iter 142 204947218 = 1 ∧ iter 142 1844524961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204947218 ↔ P 1844524961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 108, value 8930. -/
theorem cell6_meet : iter 108 204947218 = iter 108 1844524961 := by
  decide +kernel
/-- Cell 7 at j = 2779: u = 35 + 2779*256 = 711459, B = 409800466, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 409800466 = 1 ∧ iter 124 3688204193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409800466 ↔ P 3688204193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 467315426. -/
theorem cell7_meet : iter 22 409800466 = iter 22 3688204193 := by
  decide +kernel
/-- Cell 8 at j = 2779: u = 419 + 2779*512 = 1423267, B = 819801874, arrivals 163/144. -/
theorem cell8_arrivals :
    iter 163 819801874 = 1 ∧ iter 144 7378216865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 819801874 ↔ P 7378216865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 819801874 ≠ iter k 7378216865 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2779: u = 675 + 2779*1024 = 2846371, B = 1639509778, arrivals 164/159. -/
theorem cell9_arrivals :
    iter 164 1639509778 = 1 ∧ iter 159 14755588001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1639509778 ↔ P 14755588001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1639509778 ≠ iter k 14755588001 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2779: u = 163 + 2779*2048 = 5691555, B = 3278335762, arrivals 146/160. -/
theorem cell10_arrivals :
    iter 146 3278335762 = 1 ∧ iter 160 29505021857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3278335762 ↔ P 29505021857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 159, value 2. -/
theorem cell10_meet : iter 159 3278335762 = iter 159 29505021857 := by
  decide +kernel
/-- Cell 11 at j = 2779: u = 1187 + 2779*4096 = 11383971, B = 6557167378, arrivals 185/185. -/
theorem cell11_arrivals :
    iter 185 6557167378 = 1 ∧ iter 185 59014506401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6557167378 ↔ P 59014506401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 39, value 41588336. -/
theorem cell11_meet : iter 39 6557167378 = iter 39 59014506401 := by
  decide +kernel
/-- Cell 12 at j = 2779: u = 7331 + 2779*8192 = 22772899, B = 13117189906, arrivals 186/162. -/
theorem cell12_arrivals :
    iter 186 13117189906 = 1 ∧ iter 162 118054709153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13117189906 ↔ P 118054709153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 13117189906 = iter 185 118054709153 := by
  decide +kernel
/-- Cell 13 at j = 2779: u = 3235 + 2779*16384 = 45534371, B = 26227797778, arrivals 130/187. -/
theorem cell13_arrivals :
    iter 130 26227797778 = 1 ∧ iter 187 236050180001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26227797778 ↔ P 236050180001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26227797778 ≠ iter k 236050180001 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2779: u = 11427 + 2779*32768 = 91073699, B = 52458450706, arrivals 188/115. -/
theorem cell14_arrivals :
    iter 188 52458450706 = 1 ∧ iter 115 472126056353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52458450706 ↔ P 472126056353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 52458450706 ≠ iter k 472126056353 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2779: u = 27811 + 2779*131072 = 364276899, B = 209823493906, arrivals 98/98. -/
theorem cell16_arrivals :
    iter 98 209823493906 = 1 ∧ iter 98 1888411445153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209823493906 ↔ P 1888411445153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 415402679. -/
theorem cell16_meet : iter 28 209823493906 = iter 28 1888411445153 := by
  decide +kernel
/-- Cell 17 at j = 2779: u = 224419 + 2779*262144 = 728722595, B = 419744214802, arrivals 118/199. -/
theorem cell17_arrivals :
    iter 118 419744214802 = 1 ∧ iter 199 3777697933217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419744214802 ↔ P 3777697933217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 419744214802 ≠ iter k 3777697933217 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2779: u = 93347 + 2779*524288 = 1457089699, B = 839283666706, arrivals 100/154. -/
theorem cell18_arrivals :
    iter 100 839283666706 = 1 ∧ iter 154 7553553000353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 839283666706 ↔ P 7553553000353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 153, value 2. -/
theorem cell18_meet : iter 153 839283666706 = iter 153 7553553000353 := by
  decide +kernel
/-- Cell 28 at j = 2779: u = 409824419 + 2779*452984832 = 1259254672547, B = 725330691387154, arrivals 205/189. -/
theorem cell28_arrivals :
    iter 205 725330691387154 = 1 ∧ iter 189 6527976222484385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 725330691387154 ↔ P 6527976222484385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 204, value 2. -/
theorem cell28_meet : iter 204 725330691387154 = iter 204 6527976222484385 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2779: [0, 4, 8, 9, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3201490 ≠ iter k 28813409 ∧
    iter k 51233554 ≠ iter k 461101985 ∧
    iter k 819801874 ≠ iter k 7378216865 ∧
    iter k 1639509778 ≠ iter k 14755588001 ∧
    iter k 26227797778 ≠ iter k 236050180001 ∧
    iter k 52458450706 ≠ iter k 472126056353 ∧
    iter k 419744214802 ≠ iter k 3777697933217 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2779
