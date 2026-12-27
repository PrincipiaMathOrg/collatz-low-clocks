set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 620.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 620, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 620 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 620.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ620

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










/-- Cell 0 at j = 620: u = 0 + 620*2 = 1240, B = 714322, arrivals 99/175. -/
theorem cell0_arrivals :
    iter 99 714322 = 1 ∧ iter 175 6428897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 714322 ↔ P 6428897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 174, value 2. -/
theorem cell0_meet : iter 174 714322 = iter 174 6428897 := by
  decide +kernel
/-- Cell 1 at j = 620: u = 1 + 620*4 = 2481, B = 1429138, arrivals 54/100. -/
theorem cell1_arrivals :
    iter 54 1429138 = 1 ∧ iter 100 12862241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1429138 ↔ P 12862241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 99, value 2. -/
theorem cell1_meet : iter 99 1429138 = iter 99 12862241 := by
  decide +kernel
/-- Cell 2 at j = 620: u = 7 + 620*8 = 4967, B = 2861074, arrivals 112/101. -/
theorem cell2_arrivals :
    iter 112 2861074 = 1 ∧ iter 101 25749665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2861074 ↔ P 25749665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2861074 ≠ iter k 25749665 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 620: u = 11 + 620*16 = 9931, B = 5720338, arrivals 102/140. -/
theorem cell3_arrivals :
    iter 102 5720338 = 1 ∧ iter 140 51483041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5720338 ↔ P 51483041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 139, value 2. -/
theorem cell3_meet : iter 139 5720338 = iter 139 51483041 := by
  decide +kernel
/-- Cell 4 at j = 620: u = 19 + 620*32 = 19859, B = 11438866, arrivals 103/103. -/
theorem cell4_arrivals :
    iter 103 11438866 = 1 ∧ iter 103 102949793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11438866 ↔ P 102949793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 31, value 229295. -/
theorem cell4_meet : iter 31 11438866 = iter 31 102949793 := by
  decide +kernel
/-- Cell 5 at j = 620: u = 3 + 620*64 = 39683, B = 22857490, arrivals 180/104. -/
theorem cell5_arrivals :
    iter 180 22857490 = 1 ∧ iter 104 205717409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22857490 ↔ P 205717409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 179, value 2. -/
theorem cell5_meet : iter 179 22857490 = iter 179 205717409 := by
  decide +kernel
/-- Cell 6 at j = 620: u = 99 + 620*128 = 79459, B = 45768466, arrivals 124/124. -/
theorem cell6_arrivals :
    iter 124 45768466 = 1 ∧ iter 124 411916193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45768466 ↔ P 411916193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 61, value 993080. -/
theorem cell6_meet : iter 61 45768466 = iter 61 411916193 := by
  decide +kernel
/-- Cell 7 at j = 620: u = 35 + 620*256 = 158755, B = 91442962, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 91442962 = 1 ∧ iter 106 822986657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91442962 ↔ P 822986657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 9154622. -/
theorem cell7_meet : iter 16 91442962 = iter 16 822986657 := by
  decide +kernel
/-- Cell 8 at j = 620: u = 419 + 620*512 = 317859, B = 183086866, arrivals 126/107. -/
theorem cell8_arrivals :
    iter 126 183086866 = 1 ∧ iter 107 1647781793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183086866 ↔ P 1647781793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 183086866 ≠ iter k 1647781793 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 620: u = 675 + 620*1024 = 635555, B = 366079762, arrivals 192/146. -/
theorem cell9_arrivals :
    iter 192 366079762 = 1 ∧ iter 146 3294717857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366079762 ↔ P 3294717857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 191, value 2. -/
theorem cell9_meet : iter 191 366079762 = iter 191 3294717857 := by
  decide +kernel
/-- Cell 10 at j = 620: u = 163 + 620*2048 = 1269923, B = 731475730, arrivals 185/161. -/
theorem cell10_arrivals :
    iter 185 731475730 = 1 ∧ iter 161 6583281569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 731475730 ↔ P 6583281569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 184, value 2. -/
theorem cell10_meet : iter 184 731475730 = iter 184 6583281569 := by
  decide +kernel
/-- Cell 11 at j = 620: u = 1187 + 620*4096 = 2540707, B = 1463447314, arrivals 197/159. -/
theorem cell11_arrivals :
    iter 197 1463447314 = 1 ∧ iter 159 13171025825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1463447314 ↔ P 13171025825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 196, value 2. -/
theorem cell11_meet : iter 196 1463447314 = iter 196 13171025825 := by
  decide +kernel
/-- Cell 12 at j = 620: u = 7331 + 620*8192 = 5086371, B = 2929749778, arrivals 95/111. -/
theorem cell12_arrivals :
    iter 95 2929749778 = 1 ∧ iter 111 26367748001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2929749778 ↔ P 26367748001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 110, value 2. -/
theorem cell12_meet : iter 110 2929749778 = iter 110 26367748001 := by
  decide +kernel
/-- Cell 13 at j = 620: u = 3235 + 620*16384 = 10161315, B = 5852917522, arrivals 188/234. -/
theorem cell13_arrivals :
    iter 188 5852917522 = 1 ∧ iter 234 52676257697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5852917522 ↔ P 52676257697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 233, value 2. -/
theorem cell13_meet : iter 233 5852917522 = iter 233 52676257697 := by
  decide +kernel
/-- Cell 14 at j = 620: u = 11427 + 620*32768 = 20327587, B = 11708690194, arrivals 189/189. -/
theorem cell14_arrivals :
    iter 189 11708690194 = 1 ∧ iter 189 105378211745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11708690194 ↔ P 105378211745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 38, value 49507652. -/
theorem cell14_meet : iter 38 11708690194 = iter 38 105378211745 := by
  decide +kernel
/-- Cell 16 at j = 620: u = 27811 + 620*131072 = 81292451, B = 46824451858, arrivals 191/145. -/
theorem cell16_arrivals :
    iter 191 46824451858 = 1 ∧ iter 145 421420066721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46824451858 ↔ P 421420066721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 190, value 2. -/
theorem cell16_meet : iter 190 46824451858 = iter 190 421420066721 := by
  decide +kernel
/-- Cell 17 at j = 620: u = 224419 + 620*262144 = 162753699, B = 93746130706, arrivals 173/238. -/
theorem cell17_arrivals :
    iter 173 93746130706 = 1 ∧ iter 238 843715176353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93746130706 ↔ P 843715176353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 93746130706 ≠ iter k 843715176353 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 620: u = 93347 + 620*524288 = 325151907, B = 187287498514, arrivals 239/147. -/
theorem cell18_arrivals :
    iter 239 187287498514 = 1 ∧ iter 147 1685587486625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187287498514 ↔ P 1685587486625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 238, value 2. -/
theorem cell18_meet : iter 238 187287498514 = iter 238 1685587486625 := by
  decide +kernel
/-- Cell 28 at j = 620: u = 409824419 + 620*452984832 = 281260420259, B = 162006002069266, arrivals 163/225. -/
theorem cell28_arrivals :
    iter 163 162006002069266 = 1 ∧ iter 225 1458054018623393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162006002069266 ↔ P 1458054018623393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 224, value 2. -/
theorem cell28_meet : iter 224 162006002069266 = iter 224 1458054018623393 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 620: [2, 8, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2861074 ≠ iter k 25749665 ∧
    iter k 183086866 ≠ iter k 1647781793 ∧
    iter k 93746130706 ≠ iter k 843715176353 :=
  ⟨cell2_never_meet k, cell8_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ620
