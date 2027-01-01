set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3486.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3486, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3486 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3486.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3486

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










/-- Cell 0 at j = 3486: u = 0 + 3486*2 = 6972, B = 4015954, arrivals 103/103. -/
theorem cell0_arrivals :
    iter 103 4015954 = 1 ∧ iter 103 36143585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4015954 ↔ P 36143585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 26, value 858674. -/
theorem cell0_meet : iter 26 4015954 = iter 26 36143585 := by
  decide +kernel
/-- Cell 1 at j = 3486: u = 1 + 3486*4 = 13945, B = 8032402, arrivals 112/112. -/
theorem cell1_arrivals :
    iter 112 8032402 = 1 ∧ iter 112 72291617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8032402 ↔ P 72291617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 3434906. -/
theorem cell1_meet : iter 25 8032402 = iter 25 72291617 := by
  decide +kernel
/-- Cell 2 at j = 3486: u = 7 + 3486*8 = 27895, B = 16067602, arrivals 113/170. -/
theorem cell2_arrivals :
    iter 113 16067602 = 1 ∧ iter 170 144608417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16067602 ↔ P 144608417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16067602 ≠ iter k 144608417 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3486: u = 11 + 3486*16 = 55787, B = 32133394, arrivals 114/114. -/
theorem cell3_arrivals :
    iter 114 32133394 = 1 ∧ iter 114 289200545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32133394 ↔ P 289200545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 71, value 2045. -/
theorem cell3_meet : iter 71 32133394 = iter 71 289200545 := by
  decide +kernel
/-- Cell 4 at j = 3486: u = 19 + 3486*32 = 111571, B = 64264978, arrivals 115/115. -/
theorem cell4_arrivals :
    iter 115 64264978 = 1 ∧ iter 115 578384801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64264978 ↔ P 578384801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 72, value 2045. -/
theorem cell4_meet : iter 72 64264978 = iter 72 578384801 := by
  decide +kernel
/-- Cell 5 at j = 3486: u = 3 + 3486*64 = 223107, B = 128509714, arrivals 100/135. -/
theorem cell5_arrivals :
    iter 100 128509714 = 1 ∧ iter 135 1156587425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128509714 ↔ P 1156587425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 128509714 ≠ iter k 1156587425 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3486: u = 99 + 3486*128 = 446307, B = 257072914, arrivals 204/155. -/
theorem cell6_arrivals :
    iter 204 257072914 = 1 ∧ iter 155 2313656225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257072914 ↔ P 2313656225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 257072914 ≠ iter k 2313656225 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3486: u = 35 + 3486*256 = 892451, B = 514051858, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 514051858 = 1 ∧ iter 118 4626466721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514051858 ↔ P 4626466721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 94, value 692. -/
theorem cell7_meet : iter 94 514051858 = iter 94 4626466721 := by
  decide +kernel
/-- Cell 8 at j = 3486: u = 419 + 3486*512 = 1785251, B = 1028304658, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 1028304658 = 1 ∧ iter 157 9254741921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1028304658 ↔ P 9254741921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 115814900. -/
theorem cell8_meet : iter 19 1028304658 = iter 19 9254741921 := by
  decide +kernel
/-- Cell 9 at j = 3486: u = 675 + 3486*1024 = 3570339, B = 2056515346, arrivals 196/196. -/
theorem cell9_arrivals :
    iter 196 2056515346 = 1 ∧ iter 196 18508638113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2056515346 ↔ P 18508638113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 51, value 20892836. -/
theorem cell9_meet : iter 51 2056515346 = iter 51 18508638113 := by
  decide +kernel
/-- Cell 10 at j = 3486: u = 163 + 3486*2048 = 7139491, B = 4112346898, arrivals 121/159. -/
theorem cell10_arrivals :
    iter 121 4112346898 = 1 ∧ iter 159 37011122081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4112346898 ↔ P 37011122081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 4112346898 = iter 158 37011122081 := by
  decide +kernel
/-- Cell 11 at j = 3486: u = 1187 + 3486*4096 = 14279843, B = 8225189650, arrivals 198/198. -/
theorem cell11_arrivals :
    iter 198 8225189650 = 1 ∧ iter 198 74026706849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8225189650 ↔ P 74026706849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 97704002. -/
theorem cell11_meet : iter 27 8225189650 = iter 27 74026706849 := by
  decide +kernel
/-- Cell 12 at j = 3486: u = 7331 + 3486*8192 = 28564643, B = 16453234450, arrivals 123/161. -/
theorem cell12_arrivals :
    iter 123 16453234450 = 1 ∧ iter 161 148079110049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16453234450 ↔ P 148079110049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 16453234450 = iter 160 148079110049 := by
  decide +kernel
/-- Cell 13 at j = 3486: u = 3235 + 3486*16384 = 57117859, B = 32899886866, arrivals 116/200. -/
theorem cell13_arrivals :
    iter 116 32899886866 = 1 ∧ iter 200 296098981793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32899886866 ↔ P 296098981793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 32899886866 = iter 199 296098981793 := by
  decide +kernel
/-- Cell 14 at j = 3486: u = 11427 + 3486*32768 = 114240675, B = 65802628882, arrivals 125/125. -/
theorem cell14_arrivals :
    iter 125 65802628882 = 1 ∧ iter 125 592223659937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65802628882 ↔ P 592223659937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 73, value 1045730. -/
theorem cell14_meet : iter 73 65802628882 = iter 73 592223659937 := by
  decide +kernel
/-- Cell 16 at j = 3486: u = 27811 + 3486*131072 = 456944803, B = 263200206610, arrivals 203/203. -/
theorem cell16_arrivals :
    iter 203 263200206610 = 1 ∧ iter 203 2368801859489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263200206610 ↔ P 2368801859489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 110, value 318350. -/
theorem cell16_meet : iter 110 263200206610 = iter 110 2368801859489 := by
  decide +kernel
/-- Cell 17 at j = 3486: u = 224419 + 3486*262144 = 914058403, B = 526497640210, arrivals 128/166. -/
theorem cell17_arrivals :
    iter 128 526497640210 = 1 ∧ iter 166 4738478761889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526497640210 ↔ P 4738478761889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 165, value 2. -/
theorem cell17_meet : iter 165 526497640210 = iter 165 4738478761889 := by
  decide +kernel
/-- Cell 18 at j = 3486: u = 93347 + 3486*524288 = 1827761315, B = 1052790517522, arrivals 129/251. -/
theorem cell18_arrivals :
    iter 129 1052790517522 = 1 ∧ iter 251 9475114657697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1052790517522 ↔ P 9475114657697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 250, value 2. -/
theorem cell18_meet : iter 250 1052790517522 = iter 250 9475114657697 := by
  decide +kernel
/-- Cell 28 at j = 3486: u = 409824419 + 3486*452984832 = 1579514948771, B = 909800610492178, arrivals 256/221. -/
theorem cell28_arrivals :
    iter 256 909800610492178 = 1 ∧ iter 221 8188205494429601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 909800610492178 ↔ P 8188205494429601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 909800610492178 ≠ iter k 8188205494429601 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 3486: [2, 5, 6, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16067602 ≠ iter k 144608417 ∧
    iter k 128509714 ≠ iter k 1156587425 ∧
    iter k 257072914 ≠ iter k 2313656225 ∧
    iter k 909800610492178 ≠ iter k 8188205494429601 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3486
