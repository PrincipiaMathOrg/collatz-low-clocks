import Collatz.Community.Ledger.TriplingProfile214CompensatedReceiver



namespace CollatzConjecture.TriplingProfile214CompensatedReceiver

variable {P : Nat → Prop}

theorem one_inverse_block (L : OrdinaryLaws P) (p b y D E : Nat) (hp : 0 < p)
    (hD : D + 2 ^ p * 2 ^ b = 3 ^ p) (hE : E + 2 ^ p = 3 ^ p)
    (hdiv : 3 ^ p ∣ D * y + E) :
    ∃ z, 0 < z ∧ (P z ↔ P y) ∧
      3 ^ p * (D * z + E) = (2 ^ p * 2 ^ b) * (D * y + E) := by
  have cop : Nat.Coprime (3 ^ p) (2 ^ p) :=
    Nat.Coprime.pow p p (by decide : Nat.Coprime 3 2)
  obtain ⟨a, ha⟩ := inverse_divisible (3 ^ p) (2 ^ p) (2 ^ b) y D E cop hD hE hdiv
  have hapos : 0 < a := by
    by_contra! no
    have he : a = 0 := by omega
    simp [he] at ha
  let z := 2 ^ p * a - 1
  have hz : 0 < z := positive_inverse_start p a hp hapos
  have hzplus : z + 1 = 2 ^ p * a :=
    Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by decide) _) hapos)
  exact ⟨z, hz, inverse_block L p b a y hapos ha.symm,
    inverse_balance (3 ^ p) (2 ^ p) (2 ^ b) a y z D E hD hE hzplus ha.symm⟩

theorem inverse_reduced_power (r t d N y z D E : Nat) (hr : 0 < r)
    (balance : r * (D * z + E) = t * d * (D * y + E))
    (hdiv : r ^ (N + 1) ∣ D * y + E) : r ^ N ∣ D * z + E := by
  obtain ⟨a, ha⟩ := hdiv
  refine ⟨t * d * a, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hr
  calc
    r * (D * z + E) = t * d * (D * y + E) := balance
    _ = r * (r ^ N * (t * d * a)) := by rw [ha, pow_succ]; ring

theorem divisor_of_positive_power (r N a : Nat) (hdiv : r ^ (N + 1) ∣ a) : r ∣ a := by
  obtain ⟨q, hq⟩ := hdiv
  refine ⟨r ^ N * q, ?_⟩
  rw [hq, pow_succ]
  ring

/-- Arbitrarily many compensated inverse blocks. The theorem keeps the
entire divisor premise explicit and assumes only ordinary even/odd laws. -/
theorem repeated_inverse_blocks (L : OrdinaryLaws P) (p b N y D E : Nat) (hp : 0 < p)
    (hD : D + 2 ^ p * 2 ^ b = 3 ^ p) (hE : E + 2 ^ p = 3 ^ p)
    (hdiv : (3 ^ p) ^ (N + 1) ∣ D * y + E) :
    ∃ z, 0 < z ∧ (P z ↔ P y) ∧
      (3 ^ p) ^ (N + 1) * (D * z + E) =
        (2 ^ p * 2 ^ b) ^ (N + 1) * (D * y + E) := by
  induction N generalizing y with
  | zero =>
    obtain ⟨z, hz, hlabel, hbalance⟩ := one_inverse_block L p b y D E hp hD hE
      (by simpa only [Nat.zero_add, pow_one] using hdiv)
    exact ⟨z, hz, hlabel, by simpa only [Nat.zero_add, pow_one] using hbalance⟩
  | succ N ih =>
    have hbase := divisor_of_positive_power (3 ^ p) (N + 1) (D * y + E) hdiv
    obtain ⟨z₁, hz₁, hlabel₁, hbalance₁⟩ := one_inverse_block L p b y D E hp hD hE hbase
    have hnext := inverse_reduced_power (3 ^ p) (2 ^ p) (2 ^ b) (N + 1) y z₁ D E
      (pow_pos (by decide) _) hbalance₁ hdiv
    obtain ⟨z, hz, hlabel, hbalance⟩ := ih z₁ hnext
    refine ⟨z, hz, hlabel.trans hlabel₁, ?_⟩
    calc
      (3 ^ p) ^ ((N + 1) + 1) * (D * z + E) =
          (3 ^ p) * ((3 ^ p) ^ (N + 1) * (D * z + E)) := by
        rw [pow_succ (3 ^ p) (N + 1)]
        ring
      _ = (3 ^ p) * ((2 ^ p * 2 ^ b) ^ (N + 1) * (D * z₁ + E)) := by rw [hbalance]
      _ = (2 ^ p * 2 ^ b) ^ (N + 1) * ((3 ^ p) * (D * z₁ + E)) := by ring
      _ = (2 ^ p * 2 ^ b) ^ (N + 1) * ((2 ^ p * 2 ^ b) * (D * y + E)) := by rw [hbalance₁]
      _ = (2 ^ p * 2 ^ b) ^ ((N + 1) + 1) * (D * y + E) := by
        rw [pow_succ (2 ^ p * 2 ^ b) (N + 1)]
        ring

#print axioms one_inverse_block
#print axioms repeated_inverse_blocks

theorem weighted_bound (D E H y v : Nat) (hED : D ≤ E) (hH : 0 < H)
    (hchain : y + 1 ≤ H * (v + 1)) : D * y + E ≤ H * (D * v + E) := by
  have hs := Nat.mul_le_mul_left D hchain
  have hgap : E - D ≤ H * (E - D) := by
    calc
      E - D = 1 * (E - D) := (one_mul _).symm
      _ ≤ H * (E - D) := Nat.mul_le_mul_right (E - D) hH
  have he : D + (E - D) = E := Nat.add_sub_of_le hED
  have hes := congrArg (fun x : Nat => H * x) he
  nlinarith only [hs, hgap, he, hes]

theorem weighted_seed_achain (D E k seed v : Nat) (hED : D ≤ E)
    (seedBound : seed + 1 ≤ 2 * (v + 1)) :
    D * achain k seed + E ≤ (2 * 4 ^ k) * (D * v + E) := by
  have hc := achain_bound k seed
  have hs := Nat.mul_le_mul_left (4 ^ k) seedBound
  have bound : achain k seed + 1 ≤ (2 * 4 ^ k) * (v + 1) := by
    nlinarith only [hc, hs]
  exact weighted_bound D E (2 * 4 ^ k) _ v hED
    (Nat.mul_pos (by decide) (pow_pos (by decide) _)) bound

theorem receiver_ratio_general (R C D E y z v H : Nat) (hD : 0 < D)
    (balance : R * (D * z + E) = C * (D * y + E))
    (price : D * y + E ≤ H * (D * v + E))
    (gap : C * H ≤ R) : R * z ≤ (C * H) * v := by
  have hs := Nat.mul_le_mul_left C price
  have he := Nat.mul_le_mul_right E gap
  have hd : D * (R * z) ≤ D * ((C * H) * v) := by
    nlinarith only [hs, he, balance]
  exact Nat.le_of_mul_le_mul_left hd hD

theorem scalar_gap (F M R : Nat) (hf : M ≤ F * M)
    (scalar : 81 * F * M < 8 * R) : M ≤ R := by
  nlinarith only [scalar, hf]

/-- The general funded-block criterion. It verifies a proposed receiver;
existence of suitable parameters for every target is a separate obligation. -/
theorem funded_inverse_receiver (L : OrdinaryLaws P) (p b N k seed v B F D E : Nat)
    (hp : 0 < p) (hF : 0 < F) (hB : 0 < B) (hDpos : 0 < D)
    (hD : D + 2 ^ p * 2 ^ b = 3 ^ p) (hE : E + 2 ^ p = 3 ^ p)
    (hED : D ≤ E) (oddSeed : seed % 2 = 1)
    (seedBound : seed + 1 ≤ 2 * (v + 1)) (seedLabel : P seed ↔ P v)
    (physical : 8 * v < 81 * B)
    (divisor : (3 ^ p) ^ (N + 1) ∣ D * achain k seed + E)
    (scalar : 81 * F * ((2 ^ p * 2 ^ b) ^ (N + 1) * (2 * 4 ^ k)) <
      8 * (3 ^ p) ^ (N + 1)) :
    ∃ z, 0 < z ∧ F * z < B ∧ (P v ↔ P z) := by
  obtain ⟨z, hz, hlabel, hbalance⟩ :=
    repeated_inverse_blocks L p b N (achain k seed) D E hp hD hE divisor
  have hprice := weighted_seed_achain D E k seed v hED seedBound
  have hf : (2 ^ p * 2 ^ b) ^ (N + 1) * (2 * 4 ^ k) ≤
      F * ((2 ^ p * 2 ^ b) ^ (N + 1) * (2 * 4 ^ k)) := by
    calc
      (2 ^ p * 2 ^ b) ^ (N + 1) * (2 * 4 ^ k) =
          1 * ((2 ^ p * 2 ^ b) ^ (N + 1) * (2 * 4 ^ k)) := (one_mul _).symm
      _ ≤ F * ((2 ^ p * 2 ^ b) ^ (N + 1) * (2 * 4 ^ k)) := Nat.mul_le_mul_right _ hF
  have hgap : (2 ^ p * 2 ^ b) ^ (N + 1) * (2 * 4 ^ k) ≤ (3 ^ p) ^ (N + 1) := by
    exact scalar_gap F _ _ hf scalar
  have hratio := receiver_ratio_general _ _ D E _ z v _ hDpos hbalance hprice hgap
  have hcpos : 0 < (2 ^ p * 2 ^ b) ^ (N + 1) * (2 * 4 ^ k) :=
    Nat.mul_pos (pow_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) _)
      (Nat.mul_pos (by decide) (pow_pos (by decide) _))
  have paid := ratio_funded F ((3 ^ p) ^ (N + 1))
    ((2 ^ p * 2 ^ b) ^ (N + 1) * (2 * 4 ^ k)) z v B hF hcpos hB hratio physical scalar
  exact ⟨z, hz, paid, (hlabel.trans ((achain_label L k seed oddSeed).trans seedLabel)).symm⟩

#print axioms funded_inverse_receiver

end CollatzConjecture.TriplingProfile214CompensatedReceiver


namespace CollatzConjecture.TriplingProfile214CompensatedReceiver

variable {P : Nat → Prop}

theorem complementary_label (L : OrdinaryLaws P) (h w v : Nat) (hw : 0 < w)
    (height : v + 1 = 3 * 2 ^ h * w) (mark : (3 ^ h * w) % 4 = 3) :
    P (2 ^ h * w - 1) ↔ P v := by
  let a := 3 ^ h * w
  have ha : 0 < a := Nat.mul_pos (pow_pos (by decide) _) hw
  have hv : v = 2 ^ h * (3 * w) - 1 := by
    have he : v + 1 = 2 ^ h * (3 * w) := by nlinarith only [height]
    omega
  have hout : 3 ^ h * (3 * w) - 1 = 3 * a - 1 := by
    dsimp [a]
    congr 1
    ring
  have hm : (a - 1) % 4 = 2 := by change a % 4 = 3 at mark; omega
  have he : 3 * (a - 1) + 2 = 3 * a - 1 := by omega
  have right : P v ↔ P (3 * a - 1) := by
    rw [hv]
    exact (odd_tower L h (3 * w) (by omega)).trans (hout ▸ Iff.rfl)
  have middle : P (a - 1) ↔ P (3 * a - 1) := by
    simpa only [he] using crest_companion L (a - 1) hm
  exact (odd_tower L h w hw).trans (middle.trans right.symm)

/-- Every odd cofactor has an explicit same-label ordinary seed. This chooses
the correct crest phase; it does not select inverse-block parameters. -/
theorem companion_seed (L : OrdinaryLaws P) (h w v : Nat) (hh : 0 < h)
    (hw : 0 < w) (oddw : w % 2 = 1) (height : v + 1 = 3 * 2 ^ h * w) :
    ∃ seed, 0 < seed ∧ seed % 2 = 1 ∧ seed + 1 ≤ 2 * (v + 1) ∧
      (P seed ↔ P v) := by
  have crestOdd : (3 ^ h * w) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod 3 h 2, show (3 : Nat) % 2 = 1 by decide,
      one_pow, oddw]
    decide
  have phase : (3 ^ h * w) % 4 = 1 ∨ (3 ^ h * w) % 4 = 3 := by omega
  rcases phase with first | second
  · refine ⟨2 * v + 1, Nat.lt_add_left _ Nat.zero_lt_one, ?_, ?_,
      actual_companion L h w v hw height first⟩ <;> omega
  · have ht : 2 ≤ 2 ^ h := by
      calc
        2 = (2 : Nat) ^ 1 := by decide
        _ ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
    have hq : 2 ≤ 2 ^ h * w :=
      ht.trans ((Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ hw))
    have hd : 2 ∣ 2 ^ h := by simpa using Nat.pow_dvd_pow 2 hh
    have hmod : (2 ^ h * w) % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd w)
    have height' : v + 1 = 3 * (2 ^ h * w) := by nlinarith only [height]
    refine ⟨2 ^ h * w - 1, ?_, ?_, ?_, complementary_label L h w v hw height second⟩ <;>
      omega

#print axioms complementary_label
#print axioms companion_seed

def chosenSeed (h w v : Nat) : Nat :=
  if (3 ^ h * w) % 4 = 1 then 2 * v + 1 else 2 ^ h * w - 1

theorem chosen_seed_properties (L : OrdinaryLaws P) (h w v : Nat) (hh : 0 < h)
    (hw : 0 < w) (oddw : w % 2 = 1) (height : v + 1 = 3 * 2 ^ h * w) :
    0 < chosenSeed h w v ∧ chosenSeed h w v % 2 = 1 ∧
      chosenSeed h w v + 1 ≤ 2 * (v + 1) ∧ (P (chosenSeed h w v) ↔ P v) := by
  unfold chosenSeed
  by_cases first : (3 ^ h * w) % 4 = 1
  · rw [ite_eq_left first]
    exact ⟨Nat.lt_add_left _ Nat.zero_lt_one, by omega, by omega,
      actual_companion L h w v hw height first⟩
  · rw [ite_eq_right first]
    have crestOdd : (3 ^ h * w) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod 3 h 2, show (3 : Nat) % 2 = 1 by decide,
        one_pow, oddw]
      decide
    have second : (3 ^ h * w) % 4 = 3 := by omega
    have ht : 2 ≤ 2 ^ h := by
      calc
        2 = (2 : Nat) ^ 1 := by decide
        _ ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
    have hq : 2 ≤ 2 ^ h * w :=
      ht.trans ((Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ hw))
    have hd : 2 ∣ 2 ^ h := by simpa using Nat.pow_dvd_pow 2 hh
    have hmod : (2 ^ h * w) % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd w)
    have height' : v + 1 = 3 * (2 ^ h * w) := by nlinarith only [height]
    refine ⟨?_, ?_, ?_, complementary_label L h w v hw height second⟩ <;> omega

#print axioms chosen_seed_properties

end CollatzConjecture.TriplingProfile214CompensatedReceiver


namespace CollatzConjecture.TriplingProfile214CompensatedReceiver

variable {P : Nat → Prop}

/-- A complete symbolic application for any funded parameter tuple, in either
crest phase. Parameter existence for all targets is deliberately not assumed. -/
theorem parameter_receiver_of_interval {V : Nat → Nat} (L : OrdinaryLaws P)
    (interval : ∀ C x : Nat, 0 < x → 38 * x < C →
      (∀ c : Nat, 0 < c → c % 9 = 1 → c < C → (P c ↔ P (9 * c - 1))) →
      (P x ↔ P 1))
    (k q w : Nat) (hw : 0 < w) (oddw : w % 2 = 1)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (original : ∀ c : Nat, 0 < c → c % 9 = 1 → V c < V (144 * k + 10) →
      (P c ↔ P (9 * c - 1)))
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ (120 + q) * w)
    (p b N a D E : Nat) (hp : 0 < p) (hDpos : 0 < D)
    (hD : D + 2 ^ p * 2 ^ b = 3 ^ p) (hE : E + 2 ^ p = 3 ^ p)
    (divisor : (3 ^ p) ^ (N + 1) ∣
      D * achain a (chosenSeed (120 + q) w (1458 * k + 101)) + E)
    (scalar : 81 * (38 * 1769481) *
      ((2 ^ p * 2 ^ b) ^ (N + 1) * (2 * 4 ^ a)) < 8 * (3 ^ p) ^ (N + 1)) :
    P (144 * k + 10) ↔ P (1296 * k + 89) := by
  obtain ⟨x, hx, hxpaid, hxpath⟩ := lower_r58 L q (72 * k + 5) (144 * k + 10) w
    hw (by clear * - k; omega) profile
  have height : (1458 * k + 101) + 1 = 3 * 2 ^ (120 + q) * w := by
    nlinarith only [profile]
  have physical : 8 * (1458 * k + 101) < 81 * (144 * k + 10) := by clear * - k; omega
  have hB : 0 < 144 * k + 10 := Nat.lt_add_left _ (by decide : 0 < 10)
  obtain ⟨hseedpos, hseedodd, hseedbound, hseedlabel⟩ := chosen_seed_properties L
    (120 + q) w (1458 * k + 101) (Nat.lt_add_right _ (by decide : 0 < 120)) hw oddw height
  have htwo : 2 ^ p ≤ 2 ^ p * 2 ^ b := by
    calc
      2 ^ p = 2 ^ p * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ p * 2 ^ b := Nat.mul_le_mul_left _ (pow_pos (by decide : 0 < (2 : Nat)) b)
  have hED : D ≤ E := by nlinarith only [hD, hE, htwo]
  obtain ⟨z, hz, hzpaid, hzpath⟩ := funded_inverse_receiver L p b N a
    (chosenSeed (120 + q) w (1458 * k + 101)) (1458 * k + 101) (144 * k + 10)
    (38 * 1769481) D E hp (by decide) hB hDpos hD hE hED hseedodd hseedbound
    hseedlabel physical divisor scalar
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

#print axioms parameter_receiver_of_interval

end CollatzConjecture.TriplingProfile214CompensatedReceiver


namespace CollatzConjecture.TriplingProfile214CompensatedReceiver

/-- Any funded tuple closes the original-parent callback, for the ordinary
seed selected by the actual crest phase. There is no Low or extra-gate input. -/
theorem parameter_receiver {P : Nat → Prop} {V : Nat → Nat}
    (hpInvariant : ∀ n, P n ↔ P (shortcutStep n))
    (k q w : Nat) (hw : 0 < w) (oddw : w % 2 = 1)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (below : TriplingAgreementBelowWith V P (144 * k + 10))
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ (120 + q) * w)
    (p b N a D E : Nat) (hp : 0 < p) (hDpos : 0 < D)
    (hD : D + 2 ^ p * 2 ^ b = 3 ^ p) (hE : E + 2 ^ p = 3 ^ p)
    (divisor : (3 ^ p) ^ (N + 1) ∣
      D * achain a (chosenSeed (120 + q) w (1458 * k + 101)) + E)
    (scalar : 81 * (38 * 1769481) *
      ((2 ^ p * 2 ^ b) ^ (N + 1) * (2 * 4 ^ a)) < 8 * (3 ^ p) ^ (N + 1)) :
    P (144 * k + 10) ↔ P (1296 * k + 89) := by
  exact parameter_receiver_of_interval (ordinary_of_shortcut_invariant hpInvariant)
    (fun C x px fee gates => TriplingClockTwoNineVerified.interval
      (V := fun z => z) hpInvariant (fun _ _ _ => le_rfl) gates px fee)
    k q w hw oddw dominated atParent below profile p b N a D E hp hDpos hD hE divisor scalar

#print axioms parameter_receiver

end CollatzConjecture.TriplingProfile214CompensatedReceiver
