import Collatz.Ledger.TriplingRevisedRank

namespace CollatzConjecture

open Function

private theorem upperReturnLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {j a b : ℕ} (h : shortcutStep^[j] a = b) : P a ↔ P b := by
  subst b
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem upperReturnAffine (j a u x v stride k : ℕ)
    (hstride : 2 ^ j * u = stride) (hstart : shortcutStep^[j] a = x)
    (hslope : shortcutSlope j a * u = v) :
    shortcutStep^[j] (a + stride * k) = x + v * k := by
  rw [← hstride, mul_assoc, shortcutIterate_add_pow, hstart, ← mul_assoc, hslope]

private theorem upperReturnOddParent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a : ℕ} (ha : Odd a) : P a ↔ P (3 * a + 1) := by
  have he : Even (3 * a + 1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp ha; omega)
  have h : shortcutStep a = shortcutStep (3 * a + 1) := by
    simp [shortcutStep, Nat.not_even_iff_odd.mpr ha, he]
  have h' := hp a
  rw [h] at h'
  exact h'.trans (hp (3 * a + 1)).symm

private theorem upperReturnPositiveComparisons {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {q : ℕ} (hq : Odd q)
    (h12 : P (1 + 12 * q) ↔ P (9 * (1 + 12 * q) - 1))
    (h24 : P (1 + 24 * q) ↔ P (9 * (1 + 24 * q) - 1)) :
    (P (3 * q) ↔ P (27 * q + 2)) ∧ (P (27 * q + 2) ↔ P (9 * q)) := by
  have hl := upperReturnAffine 2 1 3 1 9 12 q (by decide) (by decide) (by decide)
  have hr := shortcutFork_halvings 2 (27 * q + 2)
  have hl' := upperReturnAffine 3 1 3 2 27 24 q (by decide) (by decide) (by decide)
  have hr' := shortcutFork_halvings 3 (1 + 27 * q)
  rw [show 9 * (1 + 12 * q) - 1 = 2 ^ 2 * (27 * q + 2) by omega] at h12
  rw [show 9 * (1 + 24 * q) - 1 = 2 ^ 3 * (1 + 27 * q) by omega] at h24
  have h3 := upperReturnOddParent hp ((by decide : Odd 3).mul hq)
  have h9 := upperReturnOddParent hp ((by decide : Odd 9).mul hq)
  rw [show 3 * (3 * q) + 1 = 1 + 9 * q by ring] at h3
  rw [show 3 * (9 * q) + 1 = 1 + 27 * q by ring] at h9
  rw [show 2 + 27 * q = 27 * q + 2 by omega] at hl'
  exact ⟨h3.trans ((upperReturnLabel hp hl).symm.trans
      (h12.trans (upperReturnLabel hp hr))),
    (upperReturnLabel hp hl').symm.trans (h24.trans ((upperReturnLabel hp hr').trans h9.symm))⟩

private theorem upperReturnPositiveReplay {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j x : ℕ) : P (1 + 4 ^ j * x) ↔ P (1 + 3 ^ j * x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have h := upperReturnAffine 2 1 1 1 3 4 (4 ^ j * x) (by decide) (by decide) (by decide)
    rw [show 4 ^ (j + 1) * x = 4 * (4 ^ j * x) by rw [pow_succ]; ring,
      show 3 ^ (j + 1) * x = 3 ^ j * (3 * x) by rw [pow_succ]; ring]
    rw [show 3 * (4 ^ j * x) = 4 ^ j * (3 * x) by ring] at h
    exact (upperReturnLabel hp h).trans (ih (3 * x))

private theorem upperReturnPositiveEnd {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j e X : ℕ) (he : e ≤ 1) (hX : Odd X)
    (hlink : P (3 * (3 ^ j * X)) ↔ P (27 * (3 ^ j * X) + 2)) :
    P (1 + 4 ^ (j + 2) * (2 ^ e * X)) ↔ P (3 * (3 ^ j * X)) := by
  have h := upperReturnPositiveReplay hp (j + 2) (2 ^ e * X)
  have hq : Odd (3 ^ j * X) := ((by decide : Odd 3).pow).mul hX
  have he' : e = 0 ∨ e = 1 := by omega
  rcases he' with rfl | rfl
  · have hparent := upperReturnOddParent hp ((by decide : Odd 3).mul hq)
    rw [show 3 ^ (j + 2) * (2 ^ 0 * X) = 3 * (3 * (3 ^ j * X)) by rw [pow_add]; ring] at h
    rw [show 1 + 3 * (3 * (3 ^ j * X)) = 3 * (3 * (3 ^ j * X)) + 1 by ring] at h
    exact h.trans hparent.symm
  · have hnext := upperReturnAffine 1 1 1 2 3 2 (3 ^ (j + 2) * X)
      (by decide) (by decide) (by decide)
    rw [show 3 ^ (j + 2) * (2 ^ 1 * X) = 2 * (3 ^ (j + 2) * X) by ring] at h
    rw [show 2 + 3 * (3 ^ (j + 2) * X) = 27 * (3 ^ j * X) + 2 by rw [pow_add]; ring] at hnext
    exact h.trans ((upperReturnLabel hp hnext).trans hlink.symm)

/-- The positive-cycle endpoints need only comparisons within the largest phase budget. -/
theorem triplingAgreement_of_shortenedUpperHalvingEndpoints {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b c j k e X : ℕ} (hj : 0 < j) (hjk : j ≤ k) (he : e ≤ 1) (hX : Odd X)
    (hcpos : 0 < c) (hc9 : c % 9 = 1) (hcsmall : W c < W b)
    (hlarge : 1048576 * (1 + 24 * (3 ^ k * X)) < W b)
    (hbelow : TriplingAgreementBelowWith W P b)
    (hlb : P b ↔ P (1 + 4 ^ (k + 2) * (2 ^ e * X)))
    (hlc : P c ↔ P (1 + 4 ^ (j + 2) * (2 ^ e * X)))
    (hupper : P (9 * c - 1) ↔ P (9 * b - 1)) : P b ↔ P (9 * b - 1) := by
  have hlink (i : ℕ) (hi : j ≤ i) (hik : i ≤ k) :
      (P (3 * (3 ^ i * X)) ↔ P (27 * (3 ^ i * X) + 2)) ∧
        (P (27 * (3 ^ i * X) + 2) ↔ P (9 * (3 ^ i * X))) := by
    let q := 3 ^ i * X
    have hqo : Odd q := ((by decide : Odd 3).pow).mul hX
    have hq3 : 3 ∣ q := by
      have hdiv := pow_dvd_pow (3 : ℕ) (show 1 ≤ i by omega)
      exact dvd_mul_of_dvd_left (by simpa using hdiv) X
    have hqm : q % 3 = 0 := Nat.mod_eq_zero_of_dvd hq3
    have hqs : q ≤ 3 ^ k * X := Nat.mul_le_mul_right X (Nat.pow_le_pow_right (by decide) hik)
    have hx24 : 1 + 24 * q ≤ 1 + 24 * (3 ^ k * X) := Nat.add_le_add_left (Nat.mul_le_mul_left 24 hqs) 1
    have hx12 : 1 + 12 * q ≤ 1 + 24 * q := by omega
    have hs24 := ((hW.2.1 (1 + 24 * q)).trans (Nat.mul_le_mul_left 1048576 hx24)).trans_lt hlarge
    have hs12 := ((hW.2.1 (1 + 12 * q)).trans (Nat.mul_le_mul_left 1048576 (hx12.trans hx24))).trans_lt hlarge
    have ha := hbelow (1 + 12 * q) (by omega) (by omega) hs12
    have hb' := hbelow (1 + 24 * q) (by omega) (by omega) hs24
    exact upperReturnPositiveComparisons hp hqo ha hb'
  have hchain (s : ℕ) (hs : j + s ≤ k) : P (3 * (3 ^ j * X)) ↔ P (3 * (3 ^ (j + s) * X)) := by
    induction s with
    | zero => simp
    | succ s ih =>
      have hf := hlink (j + s) (by omega) (by omega)
      rw [show 3 * (3 ^ (j + (s + 1)) * X) = 9 * (3 ^ (j + s) * X) by
        rw [show j + (s + 1) = (j + s) + 1 by omega, pow_succ]; ring]
      exact (ih (by omega)).trans (hf.1.trans hf.2)
  have hs : P (3 * (3 ^ j * X)) ↔ P (3 * (3 ^ k * X)) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hjk
    exact hchain s le_rfl
  have hl := upperReturnPositiveEnd hp k e X he hX (hlink k hjk le_rfl).1
  have hr := upperReturnPositiveEnd hp j e X he hX (hlink j le_rfl hjk).1
  exact hlb.trans (hl.trans (hs.symm.trans (hr.symm.trans (hlc.symm.trans
    ((hbelow c hcpos hc9 hcsmall).trans hupper)))))

private theorem upperReturnBlockedBreak {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {A z : ℕ} (hshape : 27 * A = 1 + 4 * z) : P (9 * A - 1) ↔ P z := by
  have h4 : A % 4 = 3 := by omega
  let q := A / 4
  have ha : A = 3 + 4 * q := by simpa [q, h4] using (Nat.mod_add_div A 4).symm
  have hz : z = 20 + 27 * q := by omega
  rw [ha, hz, show 9 * (3 + 4 * q) - 1 = 26 + 36 * q by omega]
  exact upperReturnLabel hp (upperReturnAffine 2 26 9 20 27 36 q (by decide) (by decide) (by decide))

/-- Both actual upper phases reach the odd cofactor of the specified halving run. -/
theorem triplingUpperHalving_upperLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {h d g u v : ℕ} (hu : 0 < u) (hg : 2 ≤ g)
    (hd : d = h + 2 ∨ d = h + 3) (hshape : 3 ^ d * u = 1 + 2 ^ g * v) :
    P (9 * (2 ^ h * u) - 1) ↔ P v := by
  have hr := adaptive_odd_shift h (9 * u) (by positivity)
  rw [show 2 ^ h * (9 * u) = 9 * (2 ^ h * u) by ring,
    show 3 ^ h * (9 * u) = 9 * (3 ^ h * u) by ring] at hr
  refine (upperReturnLabel hp hr).trans ?_
  rcases hd with rfl | rfl
  · have heq : 9 * (3 ^ h * u) - 1 = 2 ^ g * v := by
      rw [pow_add, show (3 : ℕ) ^ 2 = 9 by decide,
        show 3 ^ h * 9 * u = 9 * (3 ^ h * u) by ring] at hshape
      omega
    rw [heq]
    exact upperReturnLabel hp (shortcutFork_halvings g v)
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hg
    have heq : 27 * (3 ^ h * u) = 1 + 4 * (2 ^ r * v) := by
      rw [pow_add, show (3 : ℕ) ^ 3 = 27 by decide,
        show 3 ^ h * 27 * u = 27 * (3 ^ h * u) by ring,
        pow_add, show (2 : ℕ) ^ 2 = 4 by decide, mul_assoc] at hshape
      exact hshape
    exact (upperReturnBlockedBreak hp heq).trans (upperReturnLabel hp (shortcutFork_halvings r v))

/-- A positive seed encodes the finite rational reference profile in integer arithmetic. -/
structure TriplingUpperHalvingLanding (D t E : ℕ) where
  seed : ℕ
  offset : ℕ
  seed_lt : seed < 2 ^ t
  residue : 3 ^ D * seed = 1 + 2 ^ t * offset
  destination : shortcutStep^[t] seed = 1 + 3 ^ E * offset
  slope : shortcutSlope t seed = 3 ^ (D + E)

/-- Every positive lift of a certified rational reference has the shifted landing. -/
theorem triplingUpperHalving_lift {D t E u H v : ℕ}
    (profile : TriplingUpperHalvingLanding D t E)
    (hu : 3 ^ D * u = 1 + 2 ^ (t + H) * v) :
    shortcutStep^[t] u = 1 + 2 ^ H * (3 ^ E * v) := by
  have hp : Nat.Coprime (2 ^ t) (3 ^ D) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hu' : 3 ^ D * u = 1 + 2 ^ t * (2 ^ H * v) := by rw [hu, pow_add, mul_assoc]
  have hmod : Nat.ModEq (2 ^ t) (3 ^ D * u) (3 ^ D * profile.seed) := by
    change (3 ^ D * u) % 2 ^ t = (3 ^ D * profile.seed) % 2 ^ t
    rw [hu', profile.residue, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
  have hres := hmod.cancel_left_of_coprime hp
  change u % 2 ^ t = profile.seed % 2 ^ t at hres
  rw [Nat.mod_eq_of_lt profile.seed_lt] at hres
  let m := u / 2 ^ t
  have hrep : u = profile.seed + 2 ^ t * m := by simpa [m, hres] using (Nat.mod_add_div u (2 ^ t)).symm
  have hmul : 2 ^ t * (profile.offset + 3 ^ D * m) = 2 ^ t * (2 ^ H * v) := by
    apply Nat.add_left_cancel (n := 1)
    calc
      _ = 3 ^ D * (profile.seed + 2 ^ t * m) := by
        rw [show 3 ^ D * (profile.seed + 2 ^ t * m) =
          3 ^ D * profile.seed + 3 ^ D * (2 ^ t * m) by ring, profile.residue]
        ring
      _ = 3 ^ D * u := congrArg (3 ^ D * ·) hrep.symm
      _ = _ := hu'
  have hm := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ t) hmul
  rw [hrep, shortcutIterate_add_pow, profile.destination, profile.slope, pow_add]
  calc
    _ = 1 + 3 ^ E * (profile.offset + 3 ^ D * m) := by ring
    _ = _ := by rw [hm]; ring

/-- The helper cost can be paid using only the global cap, including for a charged helper. -/
theorem triplingUpperHalving_shortenedWeight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b c D S B r : ℕ} (hS : 0 < S) (hr : 0 < r)
    (hB : 2097152 ≤ B) (hb : D * b = S * (1 + B * r)) (hc : D * c = S * (1 + r)) :
    W c < W b := by
  have ht : 1048576 * (1 + r) < 1 + B * r := by
    have hh : 1048576 * (1 + r) ≤ 2097152 * r := by omega
    exact hh.trans_lt (lt_of_le_of_lt (Nat.mul_le_mul_right r hB) (by omega))
  have hbc : D * (1048576 * c) < D * b := by
    rw [show D * (1048576 * c) = 1048576 * (D * c) by ring, hb, hc,
      show 1048576 * (S * (1 + r)) = S * (1048576 * (1 + r)) by ring]
    exact Nat.mul_lt_mul_of_pos_left ht hS
  have hbc' : 1048576 * c < b := Nat.lt_of_mul_lt_mul_left hbc
  exact (hW.2.1 c).trans_lt (hbc'.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))

/-- An exact sufficient budget bound for both positive phases at all depths in the shallow rank. -/
theorem triplingUpperHalving_positiveBudget {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {D E k g h v b : ℕ} (hD : D ≤ 42) (hE : E ≤ 5) (hk : 348 ≤ k + 2)
    (hg : 2 * (k + 2) ≤ g) (hv : 0 < v) (hb : 3 ^ D * b = 2 ^ h * (1 + 2 ^ g * v)) :
    1048576 * (1 + 24 * (3 ^ k * (3 ^ E * v))) < W b := by
  have hpow : 2 ^ 116 * 3 ^ (k + 2) ≤ 4 ^ (k + 2) := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
    have hab : 2 ^ 116 * 3 ^ 348 ≤ (4 : ℕ) ^ 348 := by
      rw [show 348 = 3 * 116 by decide]
      simp only [pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by decide) _
    rw [hr, pow_add, pow_add]
    calc
      _ = (2 ^ 116 * 3 ^ 348) * 3 ^ r := by ring
      _ ≤ 4 ^ 348 * 4 ^ r := Nat.mul_le_mul hab (Nat.pow_le_pow_left (by decide) r)
  have hq : 0 < 3 ^ k * (3 ^ E * v) := by positivity
  have h25 : 1 + 24 * (3 ^ k * (3 ^ E * v)) ≤ 25 * (3 ^ k * (3 ^ E * v)) := by omega
  have h3 : 3 ^ (D + k + E) ≤ 3 ^ ((k + 2) + 45) := Nat.pow_le_pow_right (by decide) (by omega)
  have h4 : 4 ^ (k + 2) ≤ 2 ^ g := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hg
  have hl : 3 ^ D * (1048576 * (1 + 24 * (3 ^ k * (3 ^ E * v)))) < 3 ^ D * b := by
    calc
      _ ≤ 3 ^ D * (1048576 * (25 * (3 ^ k * (3 ^ E * v)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h25)
      _ = (1048576 * 25) * (3 ^ (D + k + E) * v) := by rw [pow_add, pow_add]; ring
      _ ≤ (1048576 * 25) * (3 ^ ((k + 2) + 45) * v) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
      _ = (1048576 * 25 * 3 ^ 45) * (3 ^ (k + 2) * v) := by rw [pow_add]; ring
      _ ≤ (2 ^ 116 * 3 ^ (k + 2)) * v := by
        have hc : 1048576 * 25 * 3 ^ 45 ≤ (2 : ℕ) ^ 116 := by decide
        simpa only [mul_assoc] using Nat.mul_le_mul_right (3 ^ (k + 2) * v) hc
      _ ≤ 2 ^ g * v := Nat.mul_le_mul_right _ (hpow.trans h4)
      _ < 1 + 2 ^ g * v := by omega
      _ ≤ 3 ^ D * b := by
        rw [hb]
        have hp : 1 ≤ (2 : ℕ) ^ h := Nat.succ_le_of_lt (by positivity)
        simpa using Nat.mul_le_mul_right (1 + 2 ^ g * v) hp
  exact (Nat.lt_of_mul_lt_mul_left hl).trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))

private theorem upperReturnPowerMod (n : ℕ) : ∃ a : ℕ, 2 ^ (2 * 3 ^ n) = 1 + 3 ^ (n + 1) * a := by
  induction n with
  | zero => exact ⟨1, by decide⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a + 3 ^ (n + 1) * a ^ 2 + (3 ^ n * 3 ^ (n + 1)) * a ^ 3, ?_⟩
    have h : 2 * 3 ^ (n + 1) = (2 * 3 ^ n) * 3 := by rw [pow_succ]; ring
    rw [h, pow_mul, ha, show (3 : ℕ) ^ (n + 1 + 1) = 3 ^ n * 9 by
      rw [show n + 1 + 1 = n + 2 by omega, pow_add]; norm_num,
      show (3 : ℕ) ^ (n + 1) = 3 ^ n * 3 by rw [pow_succ]]
    ring

/-- A sufficiently long actual upper halving run permits a dyadically shortened lift. -/
theorem triplingAgreement_of_upperHalvingReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h D u v g t E : ℕ} (profile : TriplingUpperHalvingLanding D t E)
    (hD : D ≤ 42) (hE : E ≤ 5) (hphase : D = h + 2 ∨ D = h + 3)
    (hb : b = 2 ^ h * u) (hb9 : b % 9 = 1) (hv : Odd v)
    (hu : 3 ^ D * u = 1 + 2 ^ g * v)
    (hg : t + (2 * 3 ^ (D + 1) + 6) ≤ g) (hg' : t + 696 ≤ g)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  let s := 3 ^ (D + 1)
  let L := 2 * s
  let G := g - L
  let j := (G - t) / 2 - 2
  let e := (G - t) % 2
  let k := j + s
  let R := 2 ^ G * v
  have hvp := hv.pos
  have hRp : 0 < R := by dsimp [R]; positivity
  have hGL : g = L + G := by dsimp [G, L, s]; omega
  have hG6 : t + 6 ≤ G := by dsimp [G, L, s]; omega
  have hG : G = t + (2 * (j + 2) + e) := by dsimp [j, e]; omega
  have hkg : g = t + (2 * (k + 2) + e) := by dsimp [L, k] at hGL ⊢; omega
  have heg : e ≤ 1 := by dsimp [e]; omega
  have hj : 0 < j := by dsimp [j]; omega
  have hjk : j ≤ k := by dsimp [k]; omega
  have h348 : 348 ≤ k + 2 := by omega
  have hgK : 2 * (k + 2) ≤ g := by omega
  have hB : 2097152 ≤ (2 : ℕ) ^ L := by
    have hs' : 3 ^ 3 ≤ s := by
      dsimp [s]
      have hd : 2 ≤ D := by omega
      exact Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show 3 ≤ D + 1 by omega)
    have hL : 21 ≤ L := by dsimp [L]; omega
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hL
  obtain ⟨a, ha⟩ := upperReturnPowerMod (D + 1)
  have hL : 2 ^ L = 1 + 3 ^ D * (9 * a) := by
    change 2 ^ L = _ at ha
    rw [ha, show D + 1 + 1 = D + 2 by omega, pow_add]
    ring
  let q := 9 * a * R
  let w := u - q
  let c := 2 ^ h * w
  have hur : 3 ^ D * u = 1 + 2 ^ L * R := by rw [hu, hGL, pow_add]; dsimp [R]; ring
  have hdecomp : 3 ^ D * u = 3 ^ D * q + (1 + R) := by rw [hur, hL]; dsimp [q]; ring
  have hq : q ≤ u := Nat.le_of_mul_le_mul_left (by rw [hdecomp]; omega) (by positivity)
  have hw : 3 ^ D * w = 1 + 2 ^ G * v := by
    dsimp [w]
    rw [Nat.mul_sub, hdecomp]
    dsimp [R]
    omega
  have hup : 0 < u := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hu
    omega
  have hwp : 0 < w := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hw
    omega
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hb' : b = c + 9 * (2 ^ h * (a * R)) := by
    have heq : u = w + q := (Nat.sub_add_cancel hq).symm
    calc
      b = 2 ^ h * u := hb
      _ = 2 ^ h * (w + q) := congrArg (2 ^ h * ·) heq
      _ = _ := by dsimp [c, q]; ring
  have hc9 : c % 9 = 1 := by rwa [hb', Nat.add_mul_mod_self_left] at hb9
  have hbf : 3 ^ D * b = 2 ^ h * (3 ^ D * u) := by rw [hb]; ring
  have hcf : 3 ^ D * c = 2 ^ h * (3 ^ D * w) := by dsimp [c]; ring
  have hcsmall : W c < W b :=
    triplingUpperHalving_shortenedWeight hW (S := 2 ^ h) (by positivity) hRp hB
      (by rw [hbf, hur]) (by rw [hcf, hw])
  have hUb := triplingUpperHalving_upperLabel hp hup (show 2 ≤ g by omega) hphase hu
  have hUc := triplingUpperHalving_upperLabel hp hwp (show 2 ≤ G by omega) hphase hw
  have hBlift := triplingUpperHalving_lift profile (show 3 ^ D * u =
    1 + 2 ^ (t + (2 * (k + 2) + e)) * v by rwa [← hkg])
  have hClift := triplingUpperHalving_lift profile (show 3 ^ D * w =
    1 + 2 ^ (t + (2 * (j + 2) + e)) * v by rwa [← hG])
  rw [show 2 ^ (2 * (k + 2) + e) * (3 ^ E * v) =
    4 ^ (k + 2) * (2 ^ e * (3 ^ E * v)) by rw [pow_add, pow_mul]; ring] at hBlift
  rw [show 2 ^ (2 * (j + 2) + e) * (3 ^ E * v) =
    4 ^ (j + 2) * (2 ^ e * (3 ^ E * v)) by rw [pow_add, pow_mul]; ring] at hClift
  have hBl := (upperReturnLabel hp (shortcutFork_halvings h u)).trans (upperReturnLabel hp hBlift)
  rw [← hb] at hBl hUb
  exact triplingAgreement_of_shortenedUpperHalvingEndpoints hp hW hj hjk heg
    (((by decide : Odd 3).pow).mul hv) hcpos hc9 hcsmall
    (triplingUpperHalving_positiveBudget hW hD hE h348 hgK hvp
      (by rw [hbf, hu])) hbelow hBl
    ((upperReturnLabel hp (shortcutFork_halvings h w)).trans (upperReturnLabel hp hClift))
    (hUc.trans hUb.symm)

#print axioms triplingAgreement_of_shortenedUpperHalvingEndpoints
#print axioms triplingUpperHalving_upperLabel
#print axioms triplingUpperHalving_lift
#print axioms triplingUpperHalving_shortenedWeight
#print axioms triplingUpperHalving_positiveBudget
#print axioms triplingAgreement_of_upperHalvingReturn

end CollatzConjecture
