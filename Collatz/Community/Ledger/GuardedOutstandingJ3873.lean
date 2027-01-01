set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3873.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3873, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3873 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3873.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3873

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










/-- Cell 0 at j = 3873: u = 0 + 3873*2 = 7746, B = 4461778, arrivals 81/111. -/
theorem cell0_arrivals :
    iter 81 4461778 = 1 ∧ iter 111 40156001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4461778 ↔ P 40156001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 4461778 = iter 110 40156001 := by
  decide +kernel
/-- Cell 1 at j = 3873: u = 1 + 3873*4 = 15493, B = 8924050, arrivals 93/82. -/
theorem cell1_arrivals :
    iter 93 8924050 = 1 ∧ iter 82 80316449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8924050 ↔ P 80316449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8924050 ≠ iter k 80316449 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3873: u = 7 + 3873*8 = 30991, B = 17850898, arrivals 140/113. -/
theorem cell2_arrivals :
    iter 140 17850898 = 1 ∧ iter 113 160658081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17850898 ↔ P 160658081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17850898 ≠ iter k 160658081 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3873: u = 11 + 3873*16 = 61979, B = 35699986, arrivals 187/114. -/
theorem cell3_arrivals :
    iter 187 35699986 = 1 ∧ iter 114 321299873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35699986 ↔ P 321299873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35699986 ≠ iter k 321299873 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3873: u = 19 + 3873*32 = 123955, B = 71398162, arrivals 112/115. -/
theorem cell4_arrivals :
    iter 112 71398162 = 1 ∧ iter 115 642583457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71398162 ↔ P 642583457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71398162 ≠ iter k 642583457 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3873: u = 3 + 3873*64 = 247875, B = 142776082, arrivals 143/143. -/
theorem cell5_arrivals :
    iter 143 142776082 = 1 ∧ iter 143 1284984737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142776082 ↔ P 1284984737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 83, value 182. -/
theorem cell5_meet : iter 83 142776082 = iter 83 1284984737 := by
  decide +kernel
/-- Cell 6 at j = 3873: u = 99 + 3873*128 = 495843, B = 285605650, arrivals 117/117. -/
theorem cell6_arrivals :
    iter 117 285605650 = 1 ∧ iter 117 2570450849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285605650 ↔ P 2570450849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 51, value 322400. -/
theorem cell6_meet : iter 51 285605650 = iter 51 2570450849 := by
  decide +kernel
/-- Cell 7 at j = 3873: u = 35 + 3873*256 = 991523, B = 571117330, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 571117330 = 1 ∧ iter 145 5140055969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571117330 ↔ P 5140055969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 85764332. -/
theorem cell7_meet : iter 17 571117330 = iter 17 5140055969 := by
  decide +kernel
/-- Cell 8 at j = 3873: u = 419 + 3873*512 = 1983395, B = 1142435602, arrivals 192/192. -/
theorem cell8_arrivals :
    iter 192 1142435602 = 1 ∧ iter 192 10281920417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1142435602 ↔ P 10281920417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 144752771. -/
theorem cell8_meet : iter 22 1142435602 = iter 22 10281920417 := by
  decide +kernel
/-- Cell 9 at j = 3873: u = 675 + 3873*1024 = 3966627, B = 2284777234, arrivals 120/136. -/
theorem cell9_arrivals :
    iter 120 2284777234 = 1 ∧ iter 136 20562995105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2284777234 ↔ P 20562995105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 135, value 2. -/
theorem cell9_meet : iter 135 2284777234 = iter 135 20562995105 := by
  decide +kernel
/-- Cell 10 at j = 3873: u = 163 + 3873*2048 = 7932067, B = 4568870674, arrivals 232/175. -/
theorem cell10_arrivals :
    iter 232 4568870674 = 1 ∧ iter 175 41119836065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4568870674 ↔ P 41119836065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4568870674 ≠ iter k 41119836065 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3873: u = 1187 + 3873*4096 = 15864995, B = 9138237202, arrivals 141/141. -/
theorem cell11_arrivals :
    iter 141 9138237202 = 1 ∧ iter 141 82244134817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9138237202 ↔ P 82244134817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 24451274. -/
theorem cell11_meet : iter 45 9138237202 = iter 45 82244134817 := by
  decide +kernel
/-- Cell 12 at j = 3873: u = 7331 + 3873*8192 = 31734947, B = 18279329554, arrivals 177/196. -/
theorem cell12_arrivals :
    iter 177 18279329554 = 1 ∧ iter 196 164513965985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18279329554 ↔ P 164513965985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18279329554 ≠ iter k 164513965985 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3873: u = 3235 + 3873*16384 = 63458467, B = 36552077074, arrivals 197/140. -/
theorem cell13_arrivals :
    iter 197 36552077074 = 1 ∧ iter 140 328968693665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36552077074 ↔ P 328968693665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36552077074 ≠ iter k 328968693665 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3873: u = 11427 + 3873*32768 = 126921891, B = 73107009298, arrivals 190/263. -/
theorem cell14_arrivals :
    iter 190 73107009298 = 1 ∧ iter 263 657963083681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73107009298 ↔ P 657963083681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 73107009298 ≠ iter k 657963083681 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3873: u = 27811 + 3873*131072 = 507669667, B = 292417728274, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 292417728274 = 1 ∧ iter 181 2631759554465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292417728274 ↔ P 2631759554465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 118, value 1007174. -/
theorem cell16_meet : iter 118 292417728274 = iter 118 2631759554465 := by
  decide +kernel
/-- Cell 17 at j = 3873: u = 224419 + 3873*262144 = 1015508131, B = 584932683538, arrivals 182/201. -/
theorem cell17_arrivals :
    iter 182 584932683538 = 1 ∧ iter 201 5264394151841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584932683538 ↔ P 5264394151841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 584932683538 ≠ iter k 5264394151841 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3873: u = 93347 + 3873*524288 = 2030660771, B = 1169660604178, arrivals 129/248. -/
theorem cell18_arrivals :
    iter 129 1169660604178 = 1 ∧ iter 248 10526945437601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1169660604178 ↔ P 10526945437601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1169660604178 ≠ iter k 10526945437601 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3873: u = 409824419 + 3873*452984832 = 1754820078755, B = 1010776365362962, arrivals 245/188. -/
theorem cell28_arrivals :
    iter 245 1010776365362962 = 1 ∧ iter 188 9096987288266657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1010776365362962 ↔ P 9096987288266657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1010776365362962 ≠ iter k 9096987288266657 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3873: [1, 2, 3, 4, 10, 12, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8924050 ≠ iter k 80316449 ∧
    iter k 17850898 ≠ iter k 160658081 ∧
    iter k 35699986 ≠ iter k 321299873 ∧
    iter k 71398162 ≠ iter k 642583457 ∧
    iter k 4568870674 ≠ iter k 41119836065 ∧
    iter k 18279329554 ≠ iter k 164513965985 ∧
    iter k 36552077074 ≠ iter k 328968693665 ∧
    iter k 73107009298 ≠ iter k 657963083681 ∧
    iter k 584932683538 ≠ iter k 5264394151841 ∧
    iter k 1169660604178 ≠ iter k 10526945437601 ∧
    iter k 1010776365362962 ≠ iter k 9096987288266657 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3873
