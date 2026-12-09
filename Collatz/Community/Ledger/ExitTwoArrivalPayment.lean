import Collatz.Ledger.ShortcutIncomingPayment
import Collatz.Ledger.ShortcutPositiveArrivals

/-! A residue-five root can pay for its first two positive arrivals when both
odd returns are short. The affine factors are bounded on the actual labels. -/

namespace CollatzConjecture

open Erdos1135.Tao

private noncomputable abbrev q : ℝ := (2 : ℝ)^(-(3/2 : ℝ))

private theorem q_pos : 0 < q := by
  unfold q
  positivity

private theorem q_sq : q^2 = 1/8 := by
  unfold q
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    show -(3/2 : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  norm_num

private theorem q_bounds : (353/1000 : ℝ) ≤ q ∧ q ≤ 354/1000 := by
  constructor
  · apply (sq_le_sq₀ (by norm_num) q_pos.le).mp
    rw [q_sq]
    norm_num
  · apply (sq_le_sq₀ q_pos.le (by norm_num)).mp
    rw [q_sq]
    norm_num

private theorem q_four : q^4 = 1/64 := by
  rw [show (4 : ℕ) = 2*2 by decide, pow_mul, q_sq]
  norm_num

private theorem q_six : q^6 = 1/512 := by
  rw [show (6 : ℕ) = 2*3 by decide, pow_mul, q_sq]
  norm_num

private theorem weight_bounds {y e : ℕ} (hy : 23 ≤ y) (he : 0 < e) :
    q^e ≤ shortcutIncomingWeight (3/2) q y e ∧
      shortcutIncomingWeight (3/2) q y e ≤ (65/64 : ℝ)*q^e := by
  let a := 1 - 1 / ((2 : ℝ)^e * (y : ℝ))
  have hyR : (23 : ℝ) ≤ y := by exact_mod_cast hy
  have heR : (2 : ℝ) ≤ (2 : ℝ)^e := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ e from he))
  have hD : (46 : ℝ) ≤ (2 : ℝ)^e * y := by
    calc
      (46 : ℝ) = 2 * 23 := by norm_num
      _ ≤ _ := mul_le_mul heR hyR (by norm_num) (by positivity)
  have hfrac := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 46) hD
  have hl : (45/46 : ℝ) ≤ a := by dsimp [a]; linarith only [hfrac]
  have ha : 0 < a := by linarith only [hl]
  have hu : a ≤ 1 := sub_le_self _ (by positivity)
  have hlo : 1 ≤ a^((1 : ℝ)-3/2) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos ha hu (by norm_num)
  have hh : a^((1 : ℝ)-3/2) ≤ (45/46 : ℝ)^((1 : ℝ)-3/2) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hl (by norm_num)
  have hs : ((45/46 : ℝ)^((1 : ℝ)-3/2))^2 = 46/45 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 45/46),
      show ((1 : ℝ)-3/2)*((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have hhi : (45/46 : ℝ)^((1 : ℝ)-3/2) ≤ 65/64 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [hs]
    norm_num
  change q^e ≤ q^e * a^((1 : ℝ)-3/2) ∧
    q^e * a^((1 : ℝ)-3/2) ≤ (65/64 : ℝ)*q^e
  constructor
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hlo (pow_nonneg q_pos.le e)
  · simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (hh.trans hhi) (pow_nonneg q_pos.le e)

private theorem block_eq_seed {y : ℕ} (hu : y % 3 ≠ 0) (k : ℕ) :
    let e := shortcutIncomingBaseExponent y + 6*k
    shortcutIncomingActualBlock (3/2) y k =
      shortcutIncomingBlock q (shortcutIncomingResidueSeed (y % 9))
        (shortcutIncomingWeight (3/2) q y e)
        (shortcutIncomingWeight (3/2) q y (e+2))
        (shortcutIncomingWeight (3/2) q y (e+4)) := by
  let e := shortcutIncomingBaseExponent y + 6*k
  have hm (j : ℕ) : shortcutIncomingPredecessor y (e + 2*j) % 3 =
      (shortcutIncomingResidueSeed (y % 9) + j) % 3 := by
    have h := shortcutIncomingPredecessor_residue_cycle hu (3*k+j)
    rw [show shortcutIncomingBaseExponent y + 2*(3*k+j) = e + 2*j by dsimp [e]; omega] at h
    omega
  have h0 : shortcutIncomingPredecessor y e % 3 =
      shortcutIncomingResidueSeed (y % 9) % 3 := by simpa using hm 0
  have h1 := hm 1
  have h2 := hm 2
  norm_num only at h1 h2
  unfold shortcutIncomingActualBlock shortcutIncomingBlock
  change shortcutIncomingCoefficient q (shortcutIncomingPredecessor y e % 3) * _ +
    shortcutIncomingCoefficient q (shortcutIncomingPredecessor y (e+2) % 3) * _ +
    shortcutIncomingCoefficient q (shortcutIncomingPredecessor y (e+4) % 3) * _ = _
  rw [h0, h1, h2]

private theorem total_le_scaled {y : ℕ} (hy : 23 ≤ y) (C : ℝ)
    (h : ∀ k : ℕ, shortcutIncomingActualBlock (3/2) y k ≤
      C*q^(shortcutIncomingBaseExponent y + 6*k)) :
    shortcutIncomingTotal (3/2) y ≤ C*q^(shortcutIncomingBaseExponent y)*(512/511) := by
  have hypos : 0 < y := by omega
  have hgeo := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/512)
    (by norm_num : (1/512 : ℝ) < 1)
  simp only [pow_add q, pow_mul q, q_six, ← mul_assoc] at h
  rw [shortcutIncomingTotal_eq_tsum_blocks le_rfl hypos]
  calc
    _ ≤ ∑' k : ℕ, (C*q^(shortcutIncomingBaseExponent y))*((1/512 : ℝ)^k) :=
      (shortcutIncomingActualBlock_summable le_rfl hypos).tsum_le_tsum h (hgeo.mul_left _)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
                norm_num

private theorem block_bound {y : ℕ} (hy : 23 ≤ y) (hu : y % 3 ≠ 0) (k : ℕ) :
    let e := shortcutIncomingBaseExponent y + 6*k
    (shortcutIncomingResidueSeed (y % 9) = 0 →
      shortcutIncomingActualBlock (3/2) y k ≤ (-136/100 : ℝ)*q^e) ∧
    (shortcutIncomingResidueSeed (y % 9) = 2 →
      shortcutIncomingActualBlock (3/2) y k ≤ (151/100 : ℝ)*q^e) := by
  let e := shortcutIncomingBaseExponent y + 6*k
  have he : 0 < e := by dsimp [e, shortcutIncomingBaseExponent]; split_ifs <;> omega
  let w := shortcutIncomingWeight (3/2) q y
  have h0 := weight_bounds hy he
  have h1 := weight_bounds hy (show 0 < e+2 by omega)
  have h2 := weight_bounds hy (show 0 < e+4 by omega)
  have heq1 : q^(e+2) = q^e/8 := by rw [pow_add, q_sq]; ring
  have heq2 : q^(e+4) = q^e/64 := by rw [pow_add, q_four]; ring
  rw [heq1] at h1
  rw [heq2] at h2
  have hp : 0 ≤ q^e := pow_nonneg q_pos.le e
  have h0' : 0 ≤ w e := hp.trans h0.1
  have h1' : 0 ≤ w (e+2) := (by positivity : 0 ≤ q^e/8).trans h1.1
  have h2' : 0 ≤ w (e+4) := (by positivity : 0 ≤ q^e/64).trans h2.1
  rw [block_eq_seed hu k]
  obtain ⟨hl, hh⟩ := q_bounds
  constructor
  · intro hseed
    rw [hseed]
    norm_num only [shortcutIncomingBlock, shortcutIncomingCoefficient, Nat.reduceMod,
      Nat.reduceAdd, ite_true, ite_false, Nat.reduceEqDiff]
    have ha := mul_le_mul_of_nonneg_right
      (show -(1+q) ≤ (-1353/1000 : ℝ) by linarith only [hl]) h0'
    have hb := mul_le_mul_of_nonneg_right
      (show 2*q-1 ≤ (-292/1000 : ℝ) by linarith only [hh]) h1'
    have hc := mul_le_mul_of_nonneg_right
      (show 2-q ≤ (1647/1000 : ℝ) by linarith only [hl]) h2'
    change -(1+q)*w e + (2*q-1)*w (e+2) + (2-q)*w (e+4) ≤ _
    linarith only [ha, hb, hc, h0.1, h1.1, h2.2, hp]
  · intro hseed
    rw [hseed]
    norm_num only [shortcutIncomingBlock, shortcutIncomingCoefficient, Nat.reduceMod,
      Nat.reduceAdd, ite_true, ite_false, Nat.reduceEqDiff]
    have ha := mul_le_mul_of_nonneg_right
      (show 2-q ≤ (1647/1000 : ℝ) by linarith only [hl]) h0'
    have hb := mul_le_mul_of_nonneg_right
      (show -(1+q) ≤ (-1353/1000 : ℝ) by linarith only [hl]) h1'
    have hc := mul_le_mul_of_nonneg_right
      (show 2*q-1 ≤ (-292/1000 : ℝ) by linarith only [hh]) h2'
    change (2-q)*w e + -(1+q)*w (e+2) + (2*q-1)*w (e+4) ≤ _
    linarith only [ha, hb, hc, h0.2, h1.1, h2.1, hp]

private theorem kernel_five {y : ℕ} (hy : 23 ≤ y) (hr : y % 9 = 5) :
    shortcutIncomingTotal (3/2) y ≤ -48/100 := by
  have h3 : y % 3 = 2 := by omega
  have h := total_le_scaled hy (-136/100) (fun k =>
    (block_bound hy (by omega) k).1 (by simp [shortcutIncomingResidueSeed, hr]))
  simp only [shortcutIncomingBaseExponent, h3, ite_false, pow_one, Nat.reduceEqDiff] at h
  linarith only [h, q_bounds.1]

private theorem kernel_eight {y : ℕ} (hy : 23 ≤ y) (hr : y % 9 = 8) :
    shortcutIncomingTotal (3/2) y ≤ 54/100 := by
  have h3 : y % 3 = 2 := by omega
  have h := total_le_scaled hy (151/100) (fun k =>
    (block_bound hy (by omega) k).2 (by simp [shortcutIncomingResidueSeed, hr]))
  simp only [shortcutIncomingBaseExponent, h3, ite_false, pow_one, Nat.reduceEqDiff] at h
  linarith only [h, q_bounds.2]

private theorem kernel_four {y : ℕ} (hy : 23 ≤ y) (hr : y % 9 = 4) :
    shortcutIncomingTotal (3/2) y ≤ 19/100 := by
  have h3 : y % 3 = 1 := by omega
  have h := total_le_scaled hy (151/100) (fun k =>
    (block_bound hy (by omega) k).2 (by simp [shortcutIncomingResidueSeed, hr]))
  simp only [shortcutIncomingBaseExponent, h3, ite_true, q_sq] at h
  linarith only [h]

private theorem three_halves_gain (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^3 ≤ b^2) : a^(3/2 : ℝ) ≤ b := by
  apply (sq_le_sq₀ (by positivity) hb).mp
  rw [← Real.rpow_mul_natCast ha,
    show (3/2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact h

private theorem weight_return_le {p : ℕ → ℝ} {x : ℕ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hnonneg : ∀ n, 0 ≤ p n) (hx : Odd x) :
    stationaryDirichletTerm p (3/2) (syracuse x) ≤
      ((2 : ℝ)^syracuseExponent x/3)^(3/2 : ℝ) * stationaryDirichletTerm p (3/2) x := by
  have ha : 0 < (3 : ℝ)/(2 : ℝ)^syracuseExponent x := by positivity
  have h := stationaryDirichletTerm_syracuse_lower_of_one_le hp hnonneg hx
    (show (1 : ℝ) ≤ 3/2 by norm_num)
  calc
    _ ≤ stationaryDirichletTerm p (3/2) x / (3 / (2 : ℝ)^syracuseExponent x)^(3/2 : ℝ) :=
      (le_div_iff₀ (Real.rpow_pos_of_pos ha _)).mpr (by simpa only [mul_comm] using h)
    _ = _ := by
      rw [← inv_div (3 : ℝ) ((2 : ℝ)^syracuseExponent x), Real.inv_rpow ha.le]
      exact div_eq_inv_mul _ _

/-- A residue-five parent pays for both subsequent incoming terms if the first
odd return divides by two and the second divides by two or four. -/
theorem shortcutIncomingPayment_two_arrivals_of_residue_five {p : ℕ → ℝ} {x : ℕ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hnonneg : ∀ n, 0 ≤ p n) (hx : Odd x) (hr : x % 9 = 5)
    (h₁ : syracuseExponent x = 1)
    (h₂ : syracuseExponent (syracuse x) = 1 ∨ syracuseExponent (syracuse x) = 2) :
    let V := stationaryDirichletTerm p (3/2)
    let K := shortcutIncomingTotal (3/2)
    let y := syracuse x
    let z := syracuse y
    K x * V x + K y * V y + K z * V z ≤ -(1/50 : ℝ) * V x := by
  let V := stationaryDirichletTerm p (3/2)
  let K := shortcutIncomingTotal (3/2)
  let y := syracuse x
  let z := syracuse y
  change K x * V x + K y * V y + K z * V z ≤ _
  have hy := syracuse_odd x
  have hxo := Nat.odd_iff.mp hx
  have hyo := Nat.odd_iff.mp hy
  have hxaff := two_pow_syracuseExponent_mul_syracuse x
  rw [h₁, pow_one] at hxaff
  change 2*y = 3*x+1 at hxaff
  have hxmin : 23 ≤ x := by omega
  have hymin : 23 ≤ y := by omega
  have hyr : y % 9 = 8 := by omega
  have hv (n : ℕ) : 0 ≤ V n := div_nonneg (hnonneg n) (by positivity)
  have hb := weight_return_le hp hnonneg hx
  rw [h₁, pow_one] at hb
  have hvy : V y ≤ (109/200 : ℝ)*V x := hb.trans
    (mul_le_mul_of_nonneg_right (three_halves_gain _ _ (by norm_num)
      (by norm_num) (by norm_num)) (hv x))
  have hCx := mul_le_mul_of_nonneg_right (kernel_five hxmin hr) (hv x)
  have hCy := mul_le_mul_of_nonneg_right (kernel_eight hymin hyr) (hv y)
  have ha := two_pow_syracuseExponent_mul_syracuse y
  have hc : V z ≤ ((2 : ℝ)^syracuseExponent y/3)^(3/2 : ℝ)*V y :=
    weight_return_le hp hnonneg hy
  change syracuseExponent y = 1 ∨ syracuseExponent y = 2 at h₂
  rcases h₂ with h | h
  · rw [h, pow_one] at ha hc
    change 2*z = 3*y+1 at ha
    have hKz : K z ≤ 54/100 := kernel_eight (by omega) (by omega)
    have hCz := mul_le_mul_of_nonneg_right hKz (hv z)
    have hvz : V z ≤ (109/200 : ℝ)*V y := hc.trans
      (mul_le_mul_of_nonneg_right (three_halves_gain _ _ (by norm_num)
        (by norm_num) (by norm_num)) (hv y))
    change K x * V x ≤ _ at hCx
    change K y * V y ≤ _ at hCy
    linarith only [hCx, hCy, hCz, hvy, hvz, hv x]
  · rw [h, show (2 : ℕ)^2 = 4 by decide] at ha
    norm_num only [h, show (2 : ℝ)^2 = 4 by norm_num] at hc
    change 4*z = 3*y+1 at ha
    have hKz : K z ≤ 19/100 := kernel_four (by omega) (by omega)
    have hCz := mul_le_mul_of_nonneg_right hKz (hv z)
    have hvz : V z ≤ (77/50 : ℝ)*V y := hc.trans
      (mul_le_mul_of_nonneg_right (three_halves_gain _ _ (by norm_num)
        (by norm_num) (by norm_num)) (hv y))
    change K x * V x ≤ _ at hCx
    change K y * V y ≤ _ at hCy
    linarith only [hCx, hCy, hCz, hvy, hvz, hv x]

#print axioms shortcutIncomingPayment_two_arrivals_of_residue_five

private def canonicalParent (y : ℕ) : ℕ :=
  shortcutIncomingPredecessor y (shortcutIncomingBaseExponent y)

private theorem canonicalParent_syracuse {x : ℕ}
    (h : syracuseExponent x = 1 ∨ syracuseExponent x = 2) :
    canonicalParent (syracuse x) = x := by
  have ha := two_pow_syracuseExponent_mul_syracuse x
  rcases h with h | h
  · rw [h, pow_one] at ha
    have h₃ : syracuse x % 3 ≠ 1 := by omega
    simp only [canonicalParent, shortcutIncomingBaseExponent, h₃, ite_false,
      shortcutIncomingPredecessor, pow_one]
    omega
  · rw [h, show (2 : ℕ)^2 = 4 by decide] at ha
    have h₃ : syracuse x % 3 = 1 := by omega
    simp only [canonicalParent, shortcutIncomingBaseExponent, h₃, ite_true,
      shortcutIncomingPredecessor, show (2 : ℕ)^2 = 4 by decide]
    omega

private theorem twoArrival_residue_eight {x : ℕ} (h₉ : x % 9 = 5)
    (h₁ : syracuseExponent x = 1) : syracuse x % 9 = 8 := by
  have ha := two_pow_syracuseExponent_mul_syracuse x
  rw [h₁, pow_one] at ha
  omega

open scoped BigOperators in
/-- A finite family of short residue-five paths has nonpositive total charge.
The two short incoming edges recover their unique canonical parents, so
different paths in the family have disjoint sets of labels. -/
theorem shortcutIncomingPayment_two_arrival_union {p : ℕ → ℝ} (S : Finset ℕ)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hnonneg : ∀ n, 0 ≤ p n)
    (hS : ∀ x ∈ S, Odd x ∧ x % 9 = 5 ∧ syracuseExponent x = 1 ∧
      (syracuseExponent (syracuse x) = 1 ∨ syracuseExponent (syracuse x) = 2)) :
    let V := stationaryDirichletTerm p (3/2)
    let K := shortcutIncomingTotal (3/2)
    let A (x : ℕ) : Finset ℕ := {x, syracuse x, syracuse (syracuse x)}
    (∑ z ∈ S.biUnion A, K z * V z) ≤ -(1/50 : ℝ) * ∑ x ∈ S, V x := by
  classical
  let U := syracuse
  let A (x : ℕ) : Finset ℕ := {x, U x, U (U x)}
  let V := stationaryDirichletTerm p (3/2)
  let K := shortcutIncomingTotal (3/2)
  change (∑ z ∈ S.biUnion A, K z * V z) ≤ _
  have hdata {x : ℕ} (hx : x ∈ S) :
      U x % 9 = 8 ∧ (U (U x) % 9 = 4 ∨ U (U x) % 9 = 8) ∧
        canonicalParent (U x) = x ∧ canonicalParent (U (U x)) = U x := by
    obtain ⟨_, h₉, h₁, h₂⟩ := hS x hx
    exact ⟨twoArrival_residue_eight h₉ h₁,
      syracuse_two_exponents_one_then_small_mod_nine h₁ h₂,
      canonicalParent_syracuse (Or.inl h₁), canonicalParent_syracuse h₂⟩
  have hdis : (S : Set ℕ).PairwiseDisjoint A := by
    intro a ha b hb hab
    obtain ⟨ha₁, ha₂, hpa, hpa'⟩ := hdata ha
    obtain ⟨hb₁, hb₂, hpb, hpb'⟩ := hdata hb
    have ha₀ := (hS a ha).2.1
    have hb₀ := (hS b hb).2.1
    apply Finset.disjoint_left.mpr
    intro z hza hzb
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hza hzb
    rcases hza with rfl | rfl | rfl <;> rcases hzb with h | h | h
    all_goals first
      | exact hab h
      | exact hab (hpa.symm.trans ((congrArg canonicalParent h).trans hpb))
      | exact hab (hpa.symm.trans ((congrArg canonicalParent
          (hpa'.symm.trans ((congrArg canonicalParent h).trans hpb'))).trans hpb))
      | have hh := congrArg canonicalParent h
        rw [hpa, hpb'] at hh
        omega
      | have hh := congrArg canonicalParent h
        rw [hpa', hpb] at hh
        omega
      | omega
  rw [Finset.sum_biUnion hdis, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨ho, h₉, h₁, h₂⟩ := hS x hx
  obtain ⟨hr, hr', hpa, hpa'⟩ := hdata hx
  have hxy : x ≠ U x := by omega
  have hxz : x ≠ U (U x) := by omega
  have hyz : U x ≠ U (U x) := by
    intro h
    exact hxy (hpa.symm.trans ((congrArg canonicalParent h).trans hpa'))
  simpa [A, Finset.sum_insert, hxy, hxz, hyz, add_assoc] using
    shortcutIncomingPayment_two_arrivals_of_residue_five hp hnonneg ho h₉ h₁ h₂

#print axioms shortcutIncomingPayment_two_arrival_union

end CollatzConjecture
