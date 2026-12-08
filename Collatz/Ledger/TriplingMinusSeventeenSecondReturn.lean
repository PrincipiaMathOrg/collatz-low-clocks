import Collatz.Ledger.TriplingRevisedRank

namespace CollatzConjecture

open Function

private theorem secondReturnLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {j a b : ℕ} (h : shortcutStep^[j] a = b) : P a ↔ P b := by
  subst b
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem secondReturnAffine (j a u x v stride k : ℕ)
    (hstride : 2 ^ j * u = stride) (hstart : shortcutStep^[j] a = x)
    (hslope : shortcutSlope j a * u = v) :
    shortcutStep^[j] (a + stride * k) = x + v * k := by
  rw [← hstride, mul_assoc, shortcutIterate_add_pow, hstart, ← mul_assoc, hslope]

private theorem secondReturnAvoid {a d m r : ℕ} (hd : d ∣ m)
    (hne : a % d ≠ r % d) : a % m ≠ r := by
  intro h
  apply hne
  rw [← Nat.mod_mod_of_dvd a hd, h]

private theorem secondReturnCompare {P : ℕ → Prop} {W : ℕ → ℕ} {b c : ℕ}
    (hW : TriplingRaisedWeightCompatible W) (hbelow : TriplingAgreementBelowWith W P b)
    (hpos : 0 < c) (hsmall : c < b) (h9 : c % 9 = 1)
    (h8 : c % 8 = 6 ∨ c % 8 = 4) (h1 : c % 81 ≠ 1) (h17 : c % 81 ≠ 64) :
    P c ↔ P (9 * c - 1) := by
  have hd : c % 1099511627776 ≠ 0 ∧ c % 1099511627776 ≠ 1099511627775 ∧
      c % 1099511627776 ≠ 1099511627768 ∧ c % 1099511627776 ≠ 1099511627759 ∧
      c % 16 ≠ 1 ∧ c % 8192 ≠ 2031 ∧ c % 262144 ≠ 194543 := by
    rcases h8 with h | h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      apply secondReturnAvoid (d := 8) (by decide) <;> rw [h] <;> decide
  obtain ⟨hd0, hdn1, hdn8, hdn17, hd16, hd13, hd18⟩ := hd
  have ht1 : c % 4782969 ≠ 1 := secondReturnAvoid (d := 81) (by decide) h1
  have ht17 : c % 4782969 ≠ 4782952 := secondReturnAvoid (d := 81) (by decide) h17
  have h4 : c % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (show 4 ∣ 8 by decide)]
    rcases h8 with h | h <;> rw [h] <;> decide
  have hc : extendedTriplingWeight c = c := by
    rw [extendedTriplingWeight_eq_joint hd16 hd13]
    simp [jointTriplingWeight, hd0, hdn1, hdn8, hdn17, ht1, ht17]
  exact hbelow c hpos h9
    ((hW.2.2 c hc (Or.inl h4) hd18).trans_lt (hsmall.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))))

private theorem secondReturnReplay {P : ℕ → Prop} (f : ℕ → ℕ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hstep : ∀ x, 0 < x → (P (f (p * x)) ↔ P (f (q * x)))) (n x : ℕ) (hx : 0 < x) :
    P (f (p ^ n * x)) ↔ P (f (q ^ n * x)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hr : q ^ (n + 1) * x = q ^ n * (q * x) := by rw [pow_succ]; ring
    have h := hstep (p ^ n * x) (by positivity)
    rw [show p * (p ^ n * x) = p ^ (n + 1) * x by rw [pow_succ]; ring,
      show q * (p ^ n * x) = p ^ n * (q * x) by ring] at h
    rw [hr]
    exact h.trans (ih (q * x) (by positivity))

private theorem secondReturnMinusFive {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (n x : ℕ) (hx : 0 < x) : P (8 ^ n * x - 5) ↔ P (9 ^ n * x - 5) := by
  refine secondReturnReplay (fun z => z - 5) (p := 8) (q := 9) (by decide) (by decide) ?_ n x hx
  intro y hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ y by omega)
  rw [show 8 * (1 + k) - 5 = 3 + 8 * k by omega,
    show 9 * (1 + k) - 5 = 4 + 9 * k by omega]
  exact secondReturnLabel hp (secondReturnAffine 3 3 1 4 9 8 k (by decide) (by decide) (by decide))

private theorem secondReturnPositiveReplay {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (a n x : ℕ) (hx : 0 < x) (ha : shortcutStep^[2] a = a) (hs : shortcutSlope 2 a = 3) :
    P (a + 4 ^ n * x) ↔ P (a + 3 ^ n * x) := by
  refine secondReturnReplay (a + ·) (p := 4) (q := 3) (by decide) (by decide) ?_ n x hx
  intro y _
  exact secondReturnLabel hp (secondReturnAffine 2 a 1 a 3 4 y (by decide) ha (by simpa using hs))

private theorem secondReturnTerminal {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {L : ℕ} (hL : L % 2 = 1) :
    ((P (1 + 4 * L) ↔ P (9 * (1 + 4 * L) - 1)) →
      (P (1 + 6 * L) ↔ P (2 + 6 * L))) ∧
    ((P (1 + 8 * L) ↔ P (9 * (1 + 8 * L) - 1)) →
      (P (1 + 9 * L) ↔ P (2 + 9 * L))) := by
  let t := L / 2
  have ht : L = 1 + 2 * t := by omega
  rw [ht]
  have l1 := secondReturnAffine 2 7 3 17 27 12 t (by decide) (by decide) (by decide)
  have r1 := secondReturnAffine 2 8 3 2 3 12 t (by decide) (by decide) (by decide)
  have c1 := secondReturnAffine 3 5 1 2 3 8 t (by decide) (by decide) (by decide)
  have q1 := secondReturnAffine 3 44 9 17 27 72 t (by decide) (by decide) (by decide)
  have l2 := secondReturnAffine 1 10 9 5 9 18 t (by decide) (by decide) (by decide)
  have r2 := secondReturnAffine 1 11 9 17 27 18 t (by decide) (by decide) (by decide)
  have c2 := secondReturnAffine 4 9 1 17 27 16 t (by decide) (by decide) (by decide)
  have q2 := secondReturnAffine 4 80 9 5 9 144 t (by decide) (by decide) (by decide)
  constructor
  · intro h
    rw [show 1 + 4 * (1 + 2 * t) = 5 + 8 * t by omega,
      show 9 * (5 + 8 * t) - 1 = 44 + 72 * t by omega] at h
    rw [show 1 + 6 * (1 + 2 * t) = 7 + 12 * t by omega,
      show 2 + 6 * (1 + 2 * t) = 8 + 12 * t by omega]
    exact (secondReturnLabel hp l1).trans ((secondReturnLabel hp q1).symm.trans
      (h.symm.trans ((secondReturnLabel hp c1).trans (secondReturnLabel hp r1).symm)))
  · intro h
    rw [show 1 + 8 * (1 + 2 * t) = 9 + 16 * t by omega,
      show 9 * (9 + 16 * t) - 1 = 80 + 144 * t by omega] at h
    rw [show 1 + 9 * (1 + 2 * t) = 10 + 18 * t by omega,
      show 2 + 9 * (1 + 2 * t) = 11 + 18 * t by omega]
    exact (secondReturnLabel hp l2).trans ((secondReturnLabel hp q2).symm.trans
      (h.symm.trans ((secondReturnLabel hp c2).trans (secondReturnLabel hp r2).symm)))

private theorem secondReturnAttach {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (a : ℕ) (ha : P (172 + 4194304 * a) ↔ P (9 * (172 + 4194304 * a) - 1)) :
    P (1 + 19683 * a) ↔ P (9 * (1 + 19683 * a) - 1) := by
  have hl := secondReturnAffine 22 172 1 1 19683 4194304 a (by decide) (by decide) (by decide)
  have hr := secondReturnAffine 22 1547 9 8 177147 37748736 a (by decide) (by decide) (by decide)
  rw [show 9 * (172 + 4194304 * a) - 1 = 1547 + 37748736 * a by omega] at ha
  rw [show 9 * (1 + 19683 * a) - 1 = 8 + 177147 * a by omega]
  exact (secondReturnLabel hp hl).symm.trans (ha.trans (secondReturnLabel hp hr))

private theorem secondReturnCost (n m v R : ℕ)
    (ht : 2147483648 * (4 ^ n * (4 ^ m * R)) ≤ 81 * (9 ^ n * v)) :
    24461180928 * (3 ^ n * (3 ^ m * R)) ≤ 960 * (8 ^ n * v) := by
  have h27 : 27 ^ n ≤ 32 ^ n := Nat.pow_le_pow_left (by decide) n
  have h3 : 3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by decide) m
  have h := calc
    (64 * (4 ^ n * 4 ^ m)) * (24461180928 * (3 ^ n * (3 ^ m * R))) =
        (729 * (3 ^ n * 3 ^ m)) * (2147483648 * (4 ^ n * (4 ^ m * R))) := by ring
    _ ≤ (729 * (3 ^ n * 3 ^ m)) * (81 * (9 ^ n * v)) := Nat.mul_le_mul_left _ ht
    _ = 59049 * (27 ^ n * (3 ^ m * v)) := by rw [show (27 : ℕ) = 3 * 9 by decide, mul_pow]; ring
    _ ≤ 61440 * (32 ^ n * (4 ^ m * v)) :=
      Nat.mul_le_mul (by decide) (Nat.mul_le_mul h27 (Nat.mul_le_mul_right v h3))
    _ = (64 * (4 ^ n * 4 ^ m)) * (960 * (8 ^ n * v)) := by
      rw [show (32 : ℕ) = 4 * 8 by decide, mul_pow]
      ring
  exact Nat.le_of_mul_le_mul_left h (by positivity)

private theorem secondReturnAfterAdjacency {P : ℕ → Prop} {W : ℕ → ℕ} {b : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    (hbelow : TriplingAgreementBelowWith W P b) (n m e v r : ℕ) (he : e ≤ 1)
    (hv : 0 < v) (hr : r % 2 = 1)
    (hlarge : 1152 * (8 ^ n * v) < b)
    (ht : 1 + 2 * (4 ^ (n + 15 + m) * (2 ^ e * r)) = 81 * (9 ^ n * v)) :
    P (1 + 9 * (4 ^ (n + 15 + m) * (2 ^ e * r))) ↔
      P (2 + 9 * (4 ^ (n + 15 + m) * (2 ^ e * r))) := by
  let k := n + 15 + m
  let R := 2 ^ e * r
  let D := if e = 0 then 8 else 4
  let a := D * (3 ^ (n + 6 + m + e) * r)
  let d := 172 + 4194304 * a
  have hcostarg : 2147483648 * (4 ^ n * (4 ^ m * R)) ≤ 81 * (9 ^ n * v) := by
    have heq : 2 * (4 ^ k * R) = 2147483648 * (4 ^ n * (4 ^ m * R)) := by
      dsimp [k]
      rw [pow_add, pow_add]
      ring
    rw [← heq]
    change 1 + 2 * (4 ^ k * R) = 81 * (9 ^ n * v) at ht
    omega
  have hcost : 4194304 * a ≤ 960 * (8 ^ n * v) := by
    have hD : D * (3 ^ e * r) ≤ 8 * R := by
      have he' : e = 0 ∨ e = 1 := by omega
      rcases he' with he' | he' <;> simp [D, R, he'] <;> omega
    have hpow : 4194304 * a = 3057647616 * (3 ^ n * (3 ^ m * (D * (3 ^ e * r)))) := by
      dsimp [a]
      rw [pow_add, pow_add, pow_add]
      ring
    rw [hpow]
    calc
      _ ≤ 3057647616 * (3 ^ n * (3 ^ m * (8 * R))) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hD))
      _ = 24461180928 * (3 ^ n * (3 ^ m * R)) := by ring
      _ ≤ _ := secondReturnCost n m v R hcostarg
  have hdsize : d < b := by
    have hu : 0 < 8 ^ n * v := by positivity
    dsimp [d]
    omega
  have hda : a = 729 * (D * (3 ^ (n + m + e) * r)) := by
    dsimp [a]
    rw [show n + 6 + m + e = 6 + (n + m + e) by omega, pow_add]
    ring
  have hd81 : d % 81 = 10 := by
    change (172 + 4194304 * a) % 81 = 10
    rw [hda]
    omega
  have hd9 : d % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd d (show 9 ∣ 81 by decide), hd81]
  have hd8 : d % 8 = 4 := by dsimp [d]; omega
  have hdc := secondReturnCompare hW hbelow (c := d) (by dsimp [d]; omega) hdsize hd9
    (Or.inr hd8) (by rw [hd81]; decide) (by rw [hd81]; decide)
  have hattach := secondReturnAttach hp a hdc
  have hc : 1 + 19683 * a = 1 + D * (3 ^ (k + e) * r) := by
    dsimp [a, k]
    rw [show n + 15 + m + e = 9 + (n + 6 + m + e) by omega, pow_add]
    ring
  rw [hc] at hattach
  change P (1 + 9 * (4 ^ k * R)) ↔ P (2 + 9 * (4 ^ k * R))
  have hform : 9 * (4 ^ k * R) = 4 ^ k * (9 * R) := by ring
  rw [hform]
  have hrp : 0 < r := by omega
  have hRp : 0 < 9 * R := by dsimp [R]; positivity
  have hl := secondReturnPositiveReplay hp 1 k (9 * R) hRp (by decide) (by decide)
  have hr' := secondReturnPositiveReplay hp 2 k (9 * R) hRp (by decide) (by decide)
  have he' : e = 0 ∨ e = 1 := by omega
  rcases he' with he' | he'
  · have hL : (3 ^ k * r) % 2 = 1 :=
      Nat.odd_iff.mp (((by decide : Odd (3 : ℕ)).pow).mul (Nat.odd_iff.mpr hr))
    have hv' : 3 ^ k * (9 * R) = 9 * (3 ^ k * r) := by simp [R, he']; ring
    rw [hv'] at hl hr'
    simp only [D, he', ite_true, add_zero] at hattach
    exact hl.trans (((secondReturnTerminal hp hL).2 hattach).trans hr'.symm)
  · have hL : (3 ^ (k + 1) * r) % 2 = 1 :=
      Nat.odd_iff.mp (((by decide : Odd (3 : ℕ)).pow).mul (Nat.odd_iff.mpr hr))
    have hv' : 3 ^ k * (9 * R) = 6 * (3 ^ (k + 1) * r) := by
      simp [R, he', pow_succ]
      ring
    rw [hv'] at hl hr'
    simp only [D, he', one_ne_zero, ite_false] at hattach
    exact hl.trans (((secondReturnTerminal hp hL).1 hattach).trans hr'.symm)


private theorem secondReturnAffineLt (a b p q l : ℕ) (h : a < b) (hs : p ≤ q) :
    a + p * l < b + q * l :=
  Nat.add_lt_add_of_lt_of_le h (Nat.mul_le_mul_right l hs)

/-- The low terminal of the first return enters an adjacent pair again through the −5 cycle.
    The initial cofactor is `u = 103 + 128 * l`, and `w + 1 = 142548 + 177147 * l`. -/
def TriplingMinusSeventeenSecondReturn (b : ℕ) : Prop :=
  ∃ l q n v k e r : ℕ,
    b = 1898479 + 2359296 * l ∧
    142548 + 177147 * l = 96 * (1 + 9 * q) ∧ 1 + 9 * q = 8 ^ n * v ∧
    1 + 2 * (4 ^ k * (2 ^ e * r)) = 81 * (9 ^ n * v) ∧
    v % 2 = 1 ∧ r % 2 = 1 ∧ e ≤ 1 ∧ n + 15 ≤ k

private theorem secondReturnInitial {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    (l q : ℕ) (hdispl : 142548 + 177147 * l = 96 * (1 + 9 * q))
    (hbelow : TriplingAgreementBelowWith W P (1898479 + 2359296 * l)) :
    (P (1898479 + 2359296 * l) ↔ P (481 + 4374 * q)) ∧
    (P (9 * (1898479 + 2359296 * l) - 1) ↔ P (643 + 5832 * q)) := by
  have hw : 142547 + 177147 * l = 95 + 864 * q := by
    apply Nat.add_right_cancel (m := 1)
    calc
      _ = 142548 + 177147 * l := by ring
      _ = 96 * (1 + 9 * q) := hdispl
      _ = _ := by ring
  have hca : 190 + 1728 * q = 285094 + 354294 * l := by
    calc
      _ = 2 * (95 + 864 * q) := by ring
      _ = 2 * (142547 + 177147 * l) := congrArg (2 * ·) hw.symm
      _ = _ := by ring
  have hcb : 902 + 8192 * q = 1351558 + 1679616 * l := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (27 : ℕ) by decide)
    apply Nat.add_right_cancel (m := 222)
    calc
      _ = 256 * (96 * (1 + 9 * q)) := by ring
      _ = 256 * (142548 + 177147 * l) := congrArg (256 * ·) hdispl.symm
      _ = _ := by ring
  have ha81 : (190 + 1728 * q) % 81 = 55 := by
    rw [hca, show 354294 * l = 81 * (4374 * l) by ring, Nat.add_mul_mod_self_left]
  have hb81 : (902 + 8192 * q) % 81 = 73 := by
    rw [hcb, show 1679616 * l = 81 * (20736 * l) by ring, Nat.add_mul_mod_self_left]
  have ha9 : (190 + 1728 * q) % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd (190 + 1728 * q) (show 9 ∣ 81 by decide), ha81]
  have hb9 : (902 + 8192 * q) % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd (902 + 8192 * q) (show 9 ∣ 81 by decide), hb81]
  have ha8 : (190 + 1728 * q) % 8 = 6 := by
    rw [show 1728 * q = 8 * (216 * q) by ring, Nat.add_mul_mod_self_left]
  have hb8 : (902 + 8192 * q) % 8 = 6 := by
    rw [show 8192 * q = 8 * (1024 * q) by ring, Nat.add_mul_mod_self_left]
  have hasize : 190 + 1728 * q < 1898479 + 2359296 * l := by
    rw [hca]
    exact secondReturnAffineLt _ _ _ _ _ (by decide) (by decide)
  have hbsize : 902 + 8192 * q < 1898479 + 2359296 * l := by
    rw [hcb]
    exact secondReturnAffineLt _ _ _ _ _ (by decide) (by decide)
  have ha := secondReturnCompare hW hbelow (by positivity) hasize ha9 (Or.inl ha8)
    (by rw [ha81]; decide) (by rw [ha81]; decide)
  have hb := secondReturnCompare hW hbelow (by positivity) hbsize hb9 (Or.inl hb8)
    (by rw [hb81]; decide) (by rw [hb81]; decide)
  have hl := secondReturnAffine 18 1898479 9 142547 177147 2359296 l
    (by decide) (by decide) (by decide)
  have hr := secondReturnAffine 18 17086310 81 427643 531441 21233664 l
    (by decide) (by decide) (by decide)
  have haL := secondReturnAffine 1 190 864 95 864 1728 q
    (by decide) (by decide) (by decide)
  have haR := secondReturnAffine 5 1709 486 481 4374 15552 q
    (by decide) (by decide) (by decide)
  have hbL := secondReturnAffine 8 902 32 287 2592 8192 q
    (by decide) (by decide) (by decide)
  have hbR := secondReturnAffine 10 8117 72 643 5832 73728 q
    (by decide) (by decide) (by decide)
  rw [show 9 * (190 + 1728 * q) - 1 = 1709 + 15552 * q by omega] at ha
  rw [show 9 * (902 + 8192 * q) - 1 = 8117 + 73728 * q by omega] at hb
  rw [hw] at hl
  have hright : 427643 + 531441 * l = 287 + 2592 * q := by
    calc
      _ = 3 * (142547 + 177147 * l) + 2 := by ring
      _ = 3 * (95 + 864 * q) + 2 := by rw [hw]
      _ = _ := by ring
  rw [hright] at hr
  rw [show 9 * (1898479 + 2359296 * l) - 1 = 17086310 + 21233664 * l by omega]
  exact ⟨(secondReturnLabel hp hl).trans ((secondReturnLabel hp haL).symm.trans
      (ha.trans (secondReturnLabel hp haR))),
    (secondReturnLabel hp hr).trans ((secondReturnLabel hp hbL).symm.trans
      (hb.trans (secondReturnLabel hp hbR)))⟩

/-- Three comparisons of lower weight discharge the whole parametric second return. -/
theorem triplingAgreement_of_minusSeventeenSecondReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingMinusSeventeenSecondReturn b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨l, q, n, v, k, e, r, rfl, hdispl, hx, ht, hv, hr, he, hk⟩ := h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hvp : 0 < v := by omega
  have hlarge : 1152 * (8 ^ n * v) < 1898479 + 2359296 * l := by
    rw [← hx, show 1152 * (1 + 9 * q) = 12 * (96 * (1 + 9 * q)) by ring, ← hdispl,
      show 12 * (142548 + 177147 * l) = 1710576 + 2125764 * l by ring]
    exact secondReturnAffineLt _ _ _ _ _ (by decide) (by decide)
  have hstart := secondReturnInitial hp hW l q hdispl hbelow
  let y := 4 ^ (n + 15 + m) * (2 ^ e * r)
  change 1 + 2 * y = 81 * (9 ^ n * v) at ht
  have hleft : P (481 + 4374 * q) ↔ P (1 + 9 * y) := by
    have hf := secondReturnMinusFive hp n (486 * v) (by positivity)
    rw [show 8 ^ n * (486 * v) = 486 * (1 + 9 * q) by rw [hx]; ring,
      show 486 * (1 + 9 * q) - 5 = 481 + 4374 * q by omega,
      show 9 ^ n * (486 * v) = 6 * (1 + 2 * y) by rw [ht]; ring,
      show 6 * (1 + 2 * y) - 5 = 1 + 12 * y by omega] at hf
    exact hf.trans (secondReturnLabel hp (secondReturnAffine 2 1 3 1 9 12 y
      (by decide) (by decide) (by decide)))
  have hright : P (643 + 5832 * q) ↔ P (2 + 9 * y) := by
    have hf := secondReturnMinusFive hp n (648 * v) (by positivity)
    rw [show 8 ^ n * (648 * v) = 648 * (1 + 9 * q) by rw [hx]; ring,
      show 648 * (1 + 9 * q) - 5 = 643 + 5832 * q by omega,
      show 9 ^ n * (648 * v) = 8 * (1 + 2 * y) by rw [ht]; ring,
      show 8 * (1 + 2 * y) - 5 = 3 + 16 * y by omega] at hf
    exact hf.trans (secondReturnLabel hp (secondReturnAffine 4 3 1 2 9 16 y
      (by decide) (by decide) (by decide)))
  have hterminal := secondReturnAfterAdjacency hp hW hbelow n m e v r he hvp hr hlarge ht
  exact hstart.1.trans (hleft.trans (hterminal.trans (hright.symm.trans hstart.2.symm)))

#print axioms triplingAgreement_of_minusSeventeenSecondReturn

end CollatzConjecture
