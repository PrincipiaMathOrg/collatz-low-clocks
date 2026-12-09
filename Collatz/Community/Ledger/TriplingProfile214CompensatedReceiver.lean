import Mathlib
import Collatz.Ledger.BasinDensityBridge
import Collatz.Community.Ledger.TriplingClockTwoNineVerified


namespace CollatzConjecture.TriplingProfile214CompensatedReceiver

/-- Ordinary shortcut invariance only; deliberately contains no target gate. -/
structure OrdinaryLaws (P : Nat → Prop) : Prop where
  even : ∀ k, P (2 * k) ↔ P k
  odd : ∀ k, P (2 * k + 1) ↔ P (3 * k + 2)

variable {P : Nat → Prop}

theorem halving_tower (L : OrdinaryLaws P) (s x : Nat) :
    P (2 ^ s * x) ↔ P x := by
  induction s with
  | zero => simp
  | succ s ih =>
    have he : 2 ^ (s + 1) * x = 2 * (2 ^ s * x) := by ring
    rw [he]
    exact (L.even _).trans ih

theorem odd_tower (L : OrdinaryLaws P) (h a : Nat) (ha : 0 < a) :
    P (2 ^ h * a - 1) ↔ P (3 ^ h * a - 1) := by
  induction h generalizing a with
  | zero => simp
  | succ h ih =>
    have hp : 1 ≤ 2 ^ h * a := Nat.mul_pos (pow_pos (by decide) _) ha
    have hp' : 1 ≤ 2 ^ h * (3 * a) := by nlinarith
    have hs := Nat.sub_add_cancel hp
    have hs' := Nat.sub_add_cancel hp'
    have hleft : 2 ^ (h + 1) * a - 1 = 2 * (2 ^ h * a - 1) + 1 := by
      rw [pow_succ, show 2 ^ h * 2 * a = 2 * (2 ^ h * a) by ring]
      omega
    have hright : 3 * (2 ^ h * a - 1) + 2 = 2 ^ h * (3 * a) - 1 := by
      nlinarith
    have hend : 3 ^ h * (3 * a) - 1 = 3 ^ (h + 1) * a - 1 := by
      congr 1
      ring
    rw [hleft]
    exact (L.odd _).trans (hright ▸ (ih (3 * a) (by omega)).trans (hend ▸ Iff.rfl))

theorem odd_half_pair (L : OrdinaryLaws P) (z : Nat) :
    P (1 + 4 * z) ↔ P (1 + 3 * z) := by
  have hleft : 1 + 4 * z = 2 * (2 * z) + 1 := by omega
  have hright : 3 * (2 * z) + 2 = 2 * (1 + 3 * z) := by omega
  rw [hleft]
  exact (L.odd _).trans (hright ▸ L.even _)

theorem alternating_tower (L : OrdinaryLaws P) (r z : Nat) :
    P (1 + 4 ^ r * z) ↔ P (1 + 3 ^ r * z) := by
  induction r generalizing z with
  | zero => simp
  | succ r ih =>
    have hleft : 1 + 4 ^ (r + 1) * z = 1 + 4 * (4 ^ r * z) := by ring
    have hmid : 1 + 3 * (4 ^ r * z) = 1 + 4 ^ r * (3 * z) := by ring
    have hright : 1 + 3 ^ r * (3 * z) = 1 + 3 ^ (r + 1) * z := by ring
    rw [hleft]
    exact (odd_half_pair L _).trans (hmid ▸ (ih (3 * z)).trans (hright ▸ Iff.rfl))

theorem six_step_lower (L : OrdinaryLaws P) (t : Nat) :
    P (45 + 64 * t) ↔ P (20 + 27 * t) := by
  calc
    P (45 + 64 * t) ↔ P (68 + 96 * t) := by
      convert L.odd (22 + 32 * t) using 2 <;> ring
    _ ↔ P (34 + 48 * t) := by
      convert L.even (34 + 48 * t) using 2 <;> ring
    _ ↔ P (17 + 24 * t) := by
      convert L.even (17 + 24 * t) using 2 <;> ring
    _ ↔ P (26 + 36 * t) := by
      convert L.odd (8 + 12 * t) using 2 <;> ring
    _ ↔ P (13 + 18 * t) := by
      convert L.even (13 + 18 * t) using 2 <;> ring
    _ ↔ P (20 + 27 * t) := by
      convert L.odd (6 + 9 * t) using 2 <;> ring

theorem lower_arm (L : OrdinaryLaws P) (r u t a : Nat)
    (hu : u = 45 + 64 * t) (hz : 19 + 27 * t = 4 ^ r * a) :
    P u ↔ P (1 + 3 ^ r * a) := by
  have he : 20 + 27 * t = 1 + 4 ^ r * a := by omega
  rw [hu]
  exact (six_step_lower L t).trans (he ▸ alternating_tower L r a)

theorem upper_arm (L : OrdinaryLaws P) (h s w v E : Nat)
    (hw : 0 < w) (hv : v + 1 = 3 * 2 ^ h * w)
    (hcrest : 3 ^ (h + 1) * w = 1 + 2 ^ s * E) :
    P v ↔ P E := by
  have hstart : v = 2 ^ h * (3 * w) - 1 := by
    have he : v + 1 = 2 ^ h * (3 * w) := by nlinarith [hv]
    omega
  have hend : 3 ^ h * (3 * w) - 1 = 2 ^ s * E := by
    have he : 3 ^ h * (3 * w) = 1 + 2 ^ s * E := by
      simpa only [pow_succ, Nat.mul_assoc] using hcrest
    omega
  rw [hstart]
  exact (odd_tower L h (3 * w) (by omega)).trans (hend ▸ halving_tower L s E)


end CollatzConjecture.TriplingProfile214CompensatedReceiver

namespace CollatzConjecture.TriplingProfile214CompensatedReceiver

variable {P : Nat → Prop}

theorem crest_companion (L : OrdinaryLaws P) (X : Nat) (hm : X % 4 = 2) :
    P X ↔ P (3 * X + 2) := by
  have he : X = 4 * (X / 4) + 2 := by omega
  rw [he]
  calc
    P (4 * (X / 4) + 2) ↔ P (2 * (X / 4) + 1) := by
      convert L.even (2 * (X / 4) + 1) using 2 <;> ring
    _ ↔ P (3 * (X / 4) + 2) := L.odd _
    _ ↔ P (6 * (X / 4) + 4) := by
      convert (L.even (3 * (X / 4) + 2)).symm using 2 <;> ring
    _ ↔ P (3 * (4 * (X / 4) + 2) + 2) := by
      convert (L.even (6 * (X / 4) + 4)).symm using 2 <;> ring

theorem actual_companion (L : OrdinaryLaws P) (h w v : Nat) (hw : 0 < w)
    (height : v + 1 = 3 * 2 ^ h * w) (mark : (3 ^ h * w) % 4 = 1) :
    P (2 * v + 1) ↔ P v := by
  let a := 3 ^ h * w
  have ha : 0 < a := Nat.mul_pos (pow_pos (by decide) _) hw
  have hv : v = 2 ^ h * (3 * w) - 1 := by
    have he : v + 1 = 2 ^ h * (3 * w) := by nlinarith only [height]
    omega
  have hc : 2 * v + 1 = 2 ^ (h + 1) * (3 * w) - 1 := by
    have he : 2 * v + 2 = 2 ^ (h + 1) * (3 * w) := by
      rw [pow_succ]
      nlinarith only [height]
    omega
  have hout : 3 ^ h * (3 * w) - 1 = 3 * a - 1 := by dsimp [a]; congr 1; ring
  have hout' : 3 ^ (h + 1) * (3 * w) - 1 = 9 * a - 1 := by
    dsimp [a]
    rw [pow_succ]
    congr 1
    ring
  have hm : (3 * a - 1) % 4 = 2 := by change a % 4 = 1 at mark; omega
  have he : 3 * (3 * a - 1) + 2 = 9 * a - 1 := by omega
  have left : P v ↔ P (3 * a - 1) := by
    rw [hv]
    exact (odd_tower L h (3 * w) (by omega)).trans (hout ▸ Iff.rfl)
  have right : P (2 * v + 1) ↔ P (9 * a - 1) := by
    rw [hc]
    exact (odd_tower L (h + 1) (3 * w) (by omega)).trans (hout' ▸ Iff.rfl)
  have middle : P (3 * a - 1) ↔ P (9 * a - 1) := by
    simpa only [he] using crest_companion L (3 * a - 1) hm
  exact right.trans (middle.symm.trans left.symm)

def achain : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => 4 * achain k x + 1

theorem A_label (L : OrdinaryLaws P) (x : Nat) (hx : x % 2 = 1) :
    P (4 * x + 1) ↔ P x := by
  have he : x = 2 * (x / 2) + 1 := by omega
  rw [he]
  calc
    P (4 * (2 * (x / 2) + 1) + 1) ↔ P (12 * (x / 2) + 8) := by
      convert L.odd (4 * (x / 2) + 2) using 2 <;> ring
    _ ↔ P (6 * (x / 2) + 4) := by
      convert L.even (6 * (x / 2) + 4) using 2 <;> ring
    _ ↔ P (3 * (x / 2) + 2) := by
      convert L.even (3 * (x / 2) + 2) using 2 <;> ring
    _ ↔ P (2 * (x / 2) + 1) := (L.odd _).symm

theorem achain_odd (k x : Nat) (hx : x % 2 = 1) : achain k x % 2 = 1 := by
  cases k with
  | zero => exact hx
  | succ k => simp only [achain]; omega

theorem achain_label (L : OrdinaryLaws P) (k x : Nat) (hx : x % 2 = 1) :
    P (achain k x) ↔ P x := by
  induction k with
  | zero => rfl
  | succ k ih => exact (A_label L _ (achain_odd k x hx)).trans ih

theorem achain_bound (k x : Nat) : achain k x + 1 ≤ 4 ^ k * (x + 1) := by
  induction k with
  | zero => simp [achain]
  | succ k ih =>
    have hs := Nat.mul_le_mul_left 4 ih
    simp only [achain, pow_succ]
    nlinarith only [hs]

theorem weighted_achain_bound (D E v : Nat) (hED : D ≤ E) :
    D * achain 6 (2 * v + 1) + E ≤ (2 * 4 ^ 6) * (D * v + E) := by
  have hc := achain_bound 6 (2 * v + 1)
  norm_num only [Nat.reducePow] at hc ⊢
  have hs := Nat.mul_le_mul_left D hc
  nlinarith only [hs, hED]

theorem receiver_ratio (R C D E y z v : Nat) (hD : 0 < D) (hCR : C ≤ R)
    (balance : R * (D * z + E) = C * (D * y + E))
    (price : D * y + E ≤ 8192 * (D * v + E))
    (gap : C * 8192 ≤ R) : R * z ≤ (C * 8192) * v := by
  have hs := Nat.mul_le_mul_left C price
  have he := Nat.mul_le_mul_right E gap
  have hd : D * (R * z) ≤ D * ((C * 8192) * v) := by
    nlinarith only [hs, he, balance]
  exact Nat.le_of_mul_le_mul_left hd hD

theorem ratio_funded (F R C z v B : Nat) (hF : 0 < F) (hC : 0 < C)
    (hB : 0 < B) (ratio : R * z ≤ C * v)
    (physical : 8 * v < 81 * B) (scalar : 81 * F * C < 8 * R) : F * z < B := by
  have h1 := Nat.mul_le_mul_left (8 * F) ratio
  have h2 := Nat.mul_lt_mul_of_pos_left physical (Nat.mul_pos hF hC)
  have h3 := Nat.mul_lt_mul_of_pos_right scalar hB
  have hs : (8 * R) * (F * z) < (8 * R) * B := by nlinarith only [h1, h2, h3]
  exact Nat.lt_of_mul_lt_mul_left hs

theorem lower_funded_generic (F B a U V : Nat) (ha : 0 < a)
    (hB : 27 * B + 2 = 128 * U * a)
    (gap : 27 * F * V + (27 * F + 2) < 128 * U) : F * (1 + V * a) < B := by
  have hg := Nat.mul_lt_mul_of_pos_right gap ha
  have hconst := Nat.mul_le_mul_left (27 * F + 2) ha
  nlinarith only [hg, hconst, hB]

theorem lower_coordinates (r u a : Nat)
    (profile : 27 * u + 1 = 64 * (4 ^ r * a)) :
    ∃ t, u = 45 + 64 * t ∧ 19 + 27 * t = 4 ^ r * a := by
  have hm : u % 64 = 45 := by omega
  refine ⟨u / 64, ?_, ?_⟩ <;> omega

theorem lower_r58 (L : OrdinaryLaws P) (q u B w : Nat) (hw : 0 < w)
    (hB : B = 2 * u) (profile : 27 * u + 1 = 4 * 2 ^ (120 + q) * w) :
    ∃ x, 0 < x ∧ (38 * 1769481) * x < B ∧ (P u ↔ P x) := by
  let a := 2 ^ q * w
  have ha : 0 < a := Nat.mul_pos (pow_pos (by decide) _) hw
  have hconstant : (4 : Nat) * 2 ^ 120 = 64 * 4 ^ 58 := by decide
  have hscaled : 27 * u + 1 = 64 * (4 ^ 58 * a) := by
    calc
      27 * u + 1 = 4 * 2 ^ (120 + q) * w := profile
      _ = (4 * 2 ^ 120) * (2 ^ q * w) := by rw [pow_add]; ring
      _ = 64 * (4 ^ 58 * a) := by rw [hconstant]; dsimp [a]; ring
  obtain ⟨t, hu, hz⟩ := lower_coordinates 58 u a hscaled
  have hfund : 27 * B + 2 = 128 * 4 ^ 58 * a := by
    calc
      27 * B + 2 = 2 * (27 * u + 1) := by rw [hB]; ring
      _ = 2 * (64 * (4 ^ 58 * a)) := by rw [hscaled]
      _ = 128 * 4 ^ 58 * a := by ring
  refine ⟨1 + 3 ^ 58 * a, Nat.lt_add_right _ Nat.zero_lt_one, ?_, lower_arm L 58 u t a hu hz⟩
  exact lower_funded_generic (38 * 1769481) B a (4 ^ 58) (3 ^ 58) ha hfund (by decide)

#print axioms actual_companion
#print axioms weighted_achain_bound
#print axioms receiver_ratio
#print axioms ratio_funded
#print axioms lower_r58

end CollatzConjecture.TriplingProfile214CompensatedReceiver

namespace CollatzConjecture.TriplingProfile214CompensatedReceiver

variable {P : Nat → Prop}

theorem inverse_block (L : OrdinaryLaws P) (p b a y : Nat) (ha : 0 < a)
    (matchEq : 3 ^ p * a = 2 ^ b * y + 1) :
    P (2 ^ p * a - 1) ↔ P y := by
  have hend : 3 ^ p * a - 1 = 2 ^ b * y := by omega
  exact (odd_tower L p a ha).trans (hend ▸ halving_tower L b y)

theorem inverse_balance (r t d a y z D E : Nat)
    (hD : D + t * d = r) (hE : E + t = r)
    (hz : z + 1 = t * a) (ha : r * a = d * y + 1) :
    r * (D * z + E) = t * d * (D * y + E) := by
  have hc : t * D + r * E = t * d * E + r * D := by
    calc
      t * D + r * E = t * D + (D + t * d) * E := by rw [hD]
      _ = t * d * E + (E + t) * D := by ring
      _ = t * d * E + r * D := by rw [hE]
  apply Nat.add_right_cancel (m := r * D)
  calc
    r * (D * z + E) + r * D = r * D * (z + 1) + r * E := by ring
    _ = r * D * (t * a) + r * E := by rw [hz]
    _ = t * D * (r * a) + r * E := by ring
    _ = t * D * (d * y + 1) + r * E := by rw [ha]
    _ = t * d * (D * y + E) + r * D := by nlinarith only [hc]

theorem inverse_divisible (r t d y D E : Nat) (cop : Nat.Coprime r t)
    (hD : D + t * d = r) (hE : E + t = r)
    (hdiv : r ∣ D * y + E) : r ∣ d * y + 1 := by
  have hs : r * (y + 1) = (D * y + E) + t * (d * y + 1) := by
    calc
      r * (y + 1) = r * y + r := by ring
      _ = (D + t * d) * y + r := by rw [hD]
      _ = (D + t * d) * y + (E + t) := by rw [hE]
      _ = (D * y + E) + t * (d * y + 1) := by ring
  have hall : r ∣ (D * y + E) + t * (d * y + 1) := by
    rw [← hs]
    exact dvd_mul_right _ _
  exact cop.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right hdiv).mpr hall)

theorem inverse_next_divisible (r t d y z D E : Nat) (hr : 0 < r)
    (balance : r * (D * z + E) = t * d * (D * y + E))
    (hdiv : r * r ∣ D * y + E) : r ∣ D * z + E := by
  obtain ⟨q, hq⟩ := hdiv
  refine ⟨t * d * q, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hr
  calc
    r * (D * z + E) = t * d * (D * y + E) := balance
    _ = r * (r * (t * d * q)) := by rw [hq]; ring

theorem positive_inverse_start (p a : Nat) (hp : 0 < p) (ha : 0 < a) :
    0 < 2 ^ p * a - 1 := by
  have ht : 2 ≤ 2 ^ p := by
    calc
      2 = (2 : Nat) ^ 1 := by decide
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
  have hprod : 2 ≤ 2 ^ p * a :=
    ht.trans ((Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ ha))
  omega

theorem two_inverse_blocks (L : OrdinaryLaws P) (p b y D E : Nat) (hp : 0 < p)
    (hD : D + 2 ^ p * 2 ^ b = 3 ^ p) (hE : E + 2 ^ p = 3 ^ p)
    (hdiv : 3 ^ p * 3 ^ p ∣ D * y + E) :
    ∃ z₁ z₂, 0 < z₁ ∧ 0 < z₂ ∧ (P z₂ ↔ P y) ∧
      3 ^ p * 3 ^ p * (D * z₂ + E) =
        (2 ^ p * 2 ^ b) * (2 ^ p * 2 ^ b) * (D * y + E) := by
  have hr : 0 < 3 ^ p := pow_pos (by decide) _
  have cop : Nat.Coprime (3 ^ p) (2 ^ p) :=
    Nat.Coprime.pow p p (by decide : Nat.Coprime 3 2)
  have hbase : 3 ^ p ∣ D * y + E := by
    obtain ⟨q, hq⟩ := hdiv
    refine ⟨3 ^ p * q, ?_⟩
    rw [hq]
    ring
  obtain ⟨a₁, ha₁⟩ := inverse_divisible _ _ _ y D E cop hD hE hbase
  have ha₁pos : 0 < a₁ := by
    by_contra! no
    have he : a₁ = 0 := by omega
    simp [he] at ha₁
  let z₁ := 2 ^ p * a₁ - 1
  have hz₁pos : 0 < z₁ := positive_inverse_start p a₁ hp ha₁pos
  have hz₁ : z₁ + 1 = 2 ^ p * a₁ := Nat.sub_add_cancel (by omega)
  have balance₁ := inverse_balance (3 ^ p) (2 ^ p) (2 ^ b) a₁ y z₁ D E hD hE hz₁ ha₁.symm
  have hnext := inverse_next_divisible (3 ^ p) (2 ^ p) (2 ^ b) y z₁ D E hr balance₁ hdiv
  obtain ⟨a₂, ha₂⟩ := inverse_divisible _ _ _ z₁ D E cop hD hE hnext
  have ha₂pos : 0 < a₂ := by
    by_contra! no
    have he : a₂ = 0 := by omega
    simp [he] at ha₂
  let z₂ := 2 ^ p * a₂ - 1
  have hz₂pos : 0 < z₂ := positive_inverse_start p a₂ hp ha₂pos
  have hz₂ : z₂ + 1 = 2 ^ p * a₂ := Nat.sub_add_cancel (by omega)
  have balance₂ := inverse_balance (3 ^ p) (2 ^ p) (2 ^ b) a₂ z₁ z₂ D E hD hE hz₂ ha₂.symm
  refine ⟨z₁, z₂, hz₁pos, hz₂pos, ?_, ?_⟩
  · exact (inverse_block L p b a₂ z₁ ha₂pos ha₂.symm).trans
      (inverse_block L p b a₁ y ha₁pos ha₁.symm)
  · calc
      3 ^ p * 3 ^ p * (D * z₂ + E) = 3 ^ p * (3 ^ p * (D * z₂ + E)) := by ring
      _ = 3 ^ p * ((2 ^ p * 2 ^ b) * (D * z₁ + E)) := by rw [balance₂]
      _ = (2 ^ p * 2 ^ b) * (3 ^ p * (D * z₁ + E)) := by ring
      _ = (2 ^ p * 2 ^ b) * ((2 ^ p * 2 ^ b) * (D * y + E)) := by rw [balance₁]
      _ = _ := by ring


end CollatzConjecture.TriplingProfile214CompensatedReceiver

namespace CollatzConjecture.TriplingProfile214CompensatedReceiver

variable {P : Nat → Prop}

theorem profile_upper (L : OrdinaryLaws P) (k : Nat) :
    P (1296 * k + 89) ↔ P (1458 * k + 101) := by
  calc
    P (1296 * k + 89) ↔ P (1944 * k + 134) := by
      convert L.odd (648 * k + 44) using 2 <;> ring
    _ ↔ P (972 * k + 67) := by
      convert L.even (972 * k + 67) using 2 <;> ring
    _ ↔ P (1458 * k + 101) := by
      convert L.odd (486 * k + 33) using 2 <;> ring

def blockD : Nat := 3 ^ 64 - 2 ^ 78
def blockE : Nat := 3 ^ 64 - 2 ^ 64

theorem b14_upper (L : OrdinaryLaws P) (h w v B : Nat) (hw : 0 < w) (hB : 0 < B)
    (height : v + 1 = 3 * 2 ^ h * w) (mark : (3 ^ h * w) % 4 = 1)
    (physical : 8 * v < 81 * B)
    (divisor : (3 ^ 64 * 3 ^ 64) ∣ blockD * achain 6 (2 * v + 1) + blockE) :
    ∃ z, 0 < z ∧ (38 * 1769481) * z < B ∧ (P v ↔ P z) := by
  let y := achain 6 (2 * v + 1)
  obtain ⟨z₁, z, hz₁, hz, hlabel, hbalance⟩ :=
    two_inverse_blocks L 64 14 y blockD blockE (by decide)
      (by decide) (by decide) divisor
  have hprice : blockD * y + blockE ≤ 8192 * (blockD * v + blockE) :=
    weighted_achain_bound blockD blockE v (by decide)
  have hratio : (3 ^ 64 * 3 ^ 64) * z ≤
      ((2 ^ 64 * 2 ^ 14) * (2 ^ 64 * 2 ^ 14) * 8192) * v :=
    receiver_ratio _ _ _ _ y z v (by decide) (by decide) hbalance hprice (by decide)
  have hpaid : (38 * 1769481) * z < B :=
    ratio_funded (38 * 1769481) (3 ^ 64 * 3 ^ 64)
      ((2 ^ 64 * 2 ^ 14) * (2 ^ 64 * 2 ^ 14) * 8192) z v B
      (by decide) (by decide) hB hratio physical (by decide)
  refine ⟨z, hz, hpaid, ?_⟩
  have hchain : P y ↔ P (2 * v + 1) := achain_label L 6 (2 * v + 1) (by clear * - v; omega)
  exact (hlabel.trans (hchain.trans (actual_companion L h w v hw height mark))).symm

theorem wallet38 {V : Nat → Nat} {B n : Nat}
    (interval : ∀ C x : Nat, 0 < x → 38 * x < C →
      (∀ c : Nat, 0 < c → c % 9 = 1 → c < C → (P c ↔ P (9 * c - 1))) →
      (P x ↔ P 1))
    (dominated : ∀ c, V c ≤ 1769481 * c) (atParent : V B = B)
    (original : ∀ c : Nat, 0 < c → c % 9 = 1 → V c < V B →
      (P c ↔ P (9 * c - 1)))
    (pos : 0 < n) (small : (38 * 1769481) * n < B) : P n ↔ P 1 := by
  apply interval (38 * n + 1) n pos (by omega)
  intro c hc hmod hprice
  apply original c hc hmod
  rw [atParent]
  have hcn : c ≤ 38 * n := by omega
  calc
    V c ≤ 1769481 * c := dominated c
    _ ≤ 1769481 * (38 * n) := Nat.mul_le_mul_left 1769481 hcn
    _ < B := by nlinarith only [small]

/-- The mathematical receiver consumes the accepted M9 interval as a function;
the canonical wrapper supplies that theorem, not an additional hypothesis. -/
theorem b14_receiver_of_interval {V : Nat → Nat} (L : OrdinaryLaws P)
    (interval : ∀ C x : Nat, 0 < x → 38 * x < C →
      (∀ c : Nat, 0 < c → c % 9 = 1 → c < C → (P c ↔ P (9 * c - 1))) →
      (P x ↔ P 1))
    (k q w : Nat) (hw : 0 < w)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (original : ∀ c : Nat, 0 < c → c % 9 = 1 → V c < V (144 * k + 10) →
      (P c ↔ P (9 * c - 1)))
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ (120 + q) * w)
    (mark : (3 ^ (120 + q) * w) % 4 = 1)
    (divisor : (3 ^ 64 * 3 ^ 64) ∣
      blockD * achain 6 (2 * (1458 * k + 101) + 1) + blockE) :
    P (144 * k + 10) ↔ P (1296 * k + 89) := by
  obtain ⟨x, hx, hxpaid, hxpath⟩ := lower_r58 L q (72 * k + 5) (144 * k + 10) w
    hw (by clear * - k; omega) profile
  have height : (1458 * k + 101) + 1 = 3 * 2 ^ (120 + q) * w := by
    nlinarith only [profile]
  have physical : 8 * (1458 * k + 101) < 81 * (144 * k + 10) := by clear * - k; omega
  have hB : 0 < 144 * k + 10 := Nat.lt_add_left _ (by decide : 0 < 10)
  obtain ⟨z, hz, hzpaid, hzpath⟩ := b14_upper L (120 + q) w (1458 * k + 101)
    (144 * k + 10) hw hB height mark physical divisor
  have lower : P (72 * k + 5) ↔ P 1 :=
    hxpath.trans (wallet38 interval dominated atParent original hx hxpaid)
  have upper : P (1458 * k + 101) ↔ P 1 :=
    hzpath.trans (wallet38 interval dominated atParent original hz hzpaid)
  calc
    P (144 * k + 10) ↔ P (72 * k + 5) := by
      convert L.even (72 * k + 5) using 2 <;> ring
    _ ↔ P 1 := lower
    _ ↔ P (1458 * k + 101) := upper.symm
    _ ↔ P (1296 * k + 89) := (profile_upper L k).symm

#print axioms b14_upper
#print axioms wallet38
#print axioms b14_receiver_of_interval


end CollatzConjecture.TriplingProfile214CompensatedReceiver


namespace CollatzConjecture.TriplingProfile214CompensatedReceiver

theorem ordinary_of_shortcut_invariant {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) : OrdinaryLaws P := by
  constructor
  · intro k
    have he : shortcutStep (2 * k) = k := by
      unfold shortcutStep
      rw [ite_eq_left (by rw [Nat.even_iff]; omega)]
      omega
    simpa only [he] using hp (2 * k)
  · intro k
    have ho : shortcutStep (2 * k + 1) = 3 * k + 2 := by
      unfold shortcutStep
      rw [ite_eq_right (by rw [Nat.even_iff]; omega)]
      omega
    simpa only [ho] using hp (2 * k + 1)

/-- No local-convergence premise: the accepted M9 interval buys both arms
from precisely the original parent's ranked comparison hypothesis. -/
theorem invariant_receiver {P : Nat → Prop} {V : Nat → Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k q w : Nat) (hw : 0 < w)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (below : TriplingAgreementBelowWith V P (144 * k + 10))
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ (120 + q) * w)
    (mark : (3 ^ (120 + q) * w) % 4 = 1)
    (divisor : (3 ^ 64 * 3 ^ 64) ∣
      blockD * achain 6 (2 * (1458 * k + 101) + 1) + blockE) :
    P (144 * k + 10) ↔ P (1296 * k + 89) := by
  apply b14_receiver_of_interval (ordinary_of_shortcut_invariant hp)
    (fun C x px fee gates => TriplingClockTwoNineVerified.interval
      (V := fun z => z) hp (fun _ _ _ => le_rfl) gates px fee)
    k q w hw dominated atParent below profile mark divisor

theorem reachesOne_invariant (n : Nat) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
  rw [reachesOne_iff_shortcut n, reachesOne_iff_shortcut (shortcutStep n)]
  constructor
  · rintro ⟨k, h⟩
    cases k with
    | zero =>
      have hn : n = 1 := h
      subst n
      exact ⟨1, by norm_num [shortcutStep]⟩
    | succ k => exact ⟨k, by simpa only [Function.iterate_succ_apply] using h⟩
  · rintro ⟨k, h⟩
    exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using h⟩

theorem canonical_receiver {V : Nat → Nat} (k q w : Nat) (hw : 0 < w)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (below : TriplingAgreementBelowWith V ReachesOne (144 * k + 10))
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ (120 + q) * w)
    (mark : (3 ^ (120 + q) * w) % 4 = 1)
    (divisor : (3 ^ 64 * 3 ^ 64) ∣
      blockD * achain 6 (2 * (1458 * k + 101) + 1) + blockE) :
    ReachesOne (144 * k + 10) ↔ ReachesOne (1296 * k + 89) :=
  invariant_receiver reachesOne_invariant k q w hw dominated atParent below profile mark divisor

#print axioms invariant_receiver
#print axioms canonical_receiver

end CollatzConjecture.TriplingProfile214CompensatedReceiver
