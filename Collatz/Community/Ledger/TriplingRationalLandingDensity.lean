import Collatz.Community.Ledger.TriplingRationalLandingFinite

open scoped BigOperators

namespace G4Entropy

/-- Binary entropy in bits. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  (-p * Real.log p - (1-p) * Real.log (1-p)) / Real.log 2

noncomputable def theta : ℝ := Real.log 2 / Real.log 3
noncomputable def tilt : ℝ := theta/(1-theta)
noncomputable def cutoff (B : ℕ) : ℝ := Real.log (3*(B:ℝ)) / Real.log 3

/-- Exponential weighting of a binomial upper tail. -/
theorem weighted_choose_tail (N : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range (N+1)) {t r : ℝ} (ht : 1 ≤ t)
    (hweight : ∀ o ∈ s, r ≤ (o:ℝ)) :
    (∑ o ∈ s, (N.choose o : ℝ)) ≤ (1+t)^N / t^r := by
  have htpos : 0 < t := zero_lt_one.trans_le ht
  apply (le_div_iff₀ (Real.rpow_pos_of_pos htpos r)).2
  rw [Finset.sum_mul]
  calc
    (∑ o ∈ s, (N.choose o : ℝ) * t^r) ≤ ∑ o ∈ s, (N.choose o : ℝ) * t^o := by
      apply Finset.sum_le_sum
      intro o ho
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.rpow_natCast t o]
      exact Real.rpow_le_rpow_of_exponent_le ht (hweight o ho)
    _ ≤ ∑ o ∈ Finset.range (N+1), (N.choose o : ℝ) * t^o := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hs
      intro o _ _
      positivity
    _ = (1+t)^N := by
      rw [add_comm 1 t, add_pow]
      simp [mul_comm]

private theorem theta_range : 1/2 < theta ∧ theta < 1 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  unfold theta
  constructor
  · apply (lt_div_iff₀ hlog3).2
    have h : Real.log 3 < Real.log ((2:ℝ)^2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  · apply (div_lt_iff₀ hlog3).2
    simpa only [one_mul] using Real.log_lt_log (by norm_num : (0:ℝ)<2)
      (by norm_num : (2:ℝ)<3)

theorem binaryEntropy_lt_one {p : ℝ} (hp₀ : 0<p) (hp₁ : p<1)
    (hhalf : p ≠ 1/2) : binaryEntropy p < 1 := by
  have hq : 0 < 1-p := sub_pos.mpr hp₁
  have hp2 : 0 < 2*p := by positivity
  have hq2 : 0 < 2*(1-p) := by positivity
  have hp_inv_ne : (2*p)⁻¹ ≠ 1 := by
    intro hinv
    have hm := inv_mul_cancel₀ hp2.ne'
    rw [hinv, one_mul] at hm
    apply hhalf
    linarith
  have hplog : -Real.log (2*p) < (2*p)⁻¹-1 := by
    rw [← Real.log_inv]
    exact Real.log_lt_sub_one_of_pos (inv_pos.mpr hp2) hp_inv_ne
  have hqlog : -Real.log (2*(1-p)) ≤ (2*(1-p))⁻¹-1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.mpr hq2)
  have hsum := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hplog hp₀)
    (mul_le_mul_of_nonneg_left hqlog hq.le)
  have hright : p*((2*p)⁻¹-1)+(1-p)*((2*(1-p))⁻¹-1) = 0 := by
    field_simp
    ring
  have hleft : p*(-Real.log (2*p))+(1-p)*(-Real.log (2*(1-p))) =
      -p*Real.log p-(1-p)*Real.log (1-p)-Real.log 2 := by
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp₀.ne',
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hq.ne']
    ring
  rw [hleft, hright] at hsum
  unfold binaryEntropy
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).2
  linarith

theorem theta_entropy_lt_one : binaryEntropy theta < 1 :=
  binaryEntropy_lt_one (lt_trans (by norm_num) theta_range.1) theta_range.2
    theta_range.1.ne'

theorem binaryEntropy_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    0 < binaryEntropy p := by
  have hq : 0 < 1-p := sub_pos.mpr hp₁
  have hplog := mul_neg_of_pos_of_neg hp₀ (Real.log_neg hp₀ hp₁)
  have hqlog := mul_neg_of_pos_of_neg hq (Real.log_neg hq (sub_lt_self 1 hp₀))
  unfold binaryEntropy
  exact div_pos (by linarith) (Real.log_pos (by norm_num))

theorem theta_entropy_pos : 0 < binaryEntropy theta :=
  binaryEntropy_pos (lt_trans (by norm_num) theta_range.1) theta_range.2

/-- With a three-bit allowance, the power of two at the logarithmic horizon
is bounded by the same entropy power of `8L`. -/
theorem log2_entropy_growth (L : ℕ) (hL : 2 ≤ L) :
    (2:ℝ)^(((L.log2+3 : ℕ):ℝ)*binaryEntropy theta) ≤
      (8:ℝ)^(binaryEntropy theta) * (L:ℝ)^(binaryEntropy theta) := by
  have hpNat : 2^L.log2 ≤ L := (Nat.le_log2 (by omega : L ≠ 0)).mp le_rfl
  have hp : (2:ℝ)^L.log2 ≤ (L:ℝ) := by exact_mod_cast hpNat
  have hpow : (2:ℝ)^(L.log2+3) ≤ 8*(L:ℝ) := by
    rw [pow_add, show (2:ℝ)^3 = 8 by norm_num, mul_comm]
    exact mul_le_mul_of_nonneg_left hp (by norm_num)
  rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast,
    ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) (by positivity : 0 ≤ (L:ℝ))]
  exact Real.rpow_le_rpow (by positivity) hpow theta_entropy_pos.le

/-- The factor from `N+1` at `N = log2 L + 3` can be absorbed into the same
positive entropy power, with a fixed explicit constant. -/
theorem log2_add_four_le_entropy_power (L : ℕ) (hL : 2 ≤ L) :
    ((L.log2+3+1 : ℕ):ℝ) ≤
      (4 + 1/(binaryEntropy theta * Real.log 2)) * (L:ℝ)^(binaryEntropy theta) := by
  let γ := binaryEntropy theta
  have hγ : 0 < γ := theta_entropy_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < γ*Real.log 2 := mul_pos hγ hlog2
  have hL₁ : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hL₀ : 0 < (L:ℝ) := zero_lt_one.trans_le hL₁
  have hpNat : 2^L.log2 ≤ L := (Nat.le_log2 (by omega : L ≠ 0)).mp le_rfl
  have hp : (2:ℝ)^L.log2 ≤ (L:ℝ) := by exact_mod_cast hpNat
  have hlogs := Real.log_le_log (by positivity : 0 < (2:ℝ)^L.log2) hp
  rw [Real.log_pow] at hlogs
  have hLγ : 0 < (L:ℝ)^γ := Real.rpow_pos_of_pos hL₀ _
  have hLγ₁ : 1 ≤ (L:ℝ)^γ := Real.one_le_rpow hL₁ hγ.le
  have hlogbound := Real.log_le_sub_one_of_pos hLγ
  rw [Real.log_rpow hL₀] at hlogbound
  have hprod : (L.log2:ℝ)*(γ*Real.log 2) ≤ (L:ℝ)^γ := calc
    (L.log2:ℝ)*(γ*Real.log 2) = γ*((L.log2:ℝ)*Real.log 2) := by ring
    _ ≤ γ*Real.log L := mul_le_mul_of_nonneg_left hlogs hγ.le
    _ ≤ (L:ℝ)^γ := by linarith
  calc
    ((L.log2+3+1 : ℕ):ℝ) = (L.log2:ℝ)+4 := by push_cast; ring
    _ ≤ (L:ℝ)^γ/(γ*Real.log 2) + 4*(L:ℝ)^γ := by
      apply add_le_add ((le_div_iff₀ hden).2 hprod)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hLγ₁ (by norm_num : (0:ℝ)≤4)
    _ = (4+1/(γ*Real.log 2))*(L:ℝ)^γ := by ring

private theorem log_growth {p : ℝ} (hp₀ : 0<p) (hp₁ : p<1) :
    Real.log ((1+p/(1-p)) / (p/(1-p))^p) =
      -p * Real.log p - (1-p) * Real.log (1-p) := by
  have hden : 0 < 1-p := sub_pos.mpr hp₁
  have hpos : 0 < p/(1-p) := div_pos hp₀ hden
  have hsum : 1+p/(1-p) = 1/(1-p) := by
    field_simp
    ring
  rw [Real.log_div (by positivity) (Real.rpow_pos_of_pos hpos p).ne',
    Real.log_rpow hpos, hsum,
    Real.log_div (by norm_num : (1:ℝ) ≠ 0) hden.ne', Real.log_one,
    Real.log_div hp₀.ne' hden.ne']
  ring

private theorem growth_eq_entropy (N : ℕ) {p : ℝ} (hp₀ : 0<p) (hp₁ : p<1) :
    ((1+p/(1-p)) / (p/(1-p))^p)^N = (2:ℝ)^((N:ℝ)*binaryEntropy p) := by
  have hden : 0 < 1-p := sub_pos.mpr hp₁
  have hpos : 0 < p/(1-p) := div_pos hp₀ hden
  have hgrowth : 0 < (1+p/(1-p)) / (p/(1-p))^p :=
    div_pos (by positivity) (Real.rpow_pos_of_pos hpos p)
  apply Real.log_injOn_pos (pow_pos hgrowth N)
    (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _)
  change Real.log (((1+p/(1-p)) / (p/(1-p))^p)^N) =
    Real.log ((2:ℝ)^((N:ℝ)*binaryEntropy p))
  rw [Real.log_pow, Real.log_rpow (by norm_num : (0:ℝ)<2), log_growth hp₀ hp₁]
  unfold binaryEntropy
  field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))]

private theorem threshold_le {N B o : ℕ} (hB : 0<B) (h : 2^N < 3*B*3^o) :
    (N:ℝ)*theta-cutoff B ≤ (o:ℝ) := by
  have hBpos : (0:ℝ)<B := by exact_mod_cast hB
  have h_real : (2:ℝ)^N < 3*(B:ℝ)*3^o := by exact_mod_cast h
  have h_log := Real.log_lt_log (by positivity : 0 < (2:ℝ)^N) h_real
  rw [Real.log_mul (by positivity : 3*(B:ℝ) ≠ 0) (by positivity : (3:ℝ)^o ≠ 0),
    Real.log_pow, Real.log_pow] at h_log
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  unfold theta cutoff
  rw [← mul_div_assoc, ← sub_div]
  apply (div_le_iff₀ hlog3).2
  linarith

/-- A weighted binomial estimate for the exact natural-number test. -/
theorem badSlope_choose_entropy (N B : ℕ) (hB : 0<B) :
    ((∑ o ∈ (Finset.range (N+1)).filter (fun o => 2^N < 3*B*3^o), N.choose o : ℕ) : ℝ) ≤
      tilt^(cutoff B) * (2:ℝ)^((N:ℝ)*binaryEntropy theta) := by
  let bad := (Finset.range (N+1)).filter (fun o => 2^N < 3*B*3^o)
  have htheta₀ : 0 < theta := lt_trans (by norm_num) theta_range.1
  have htheta₁ : theta < 1 := theta_range.2
  have hden : 0 < 1-theta := sub_pos.mpr htheta₁
  have ht : 1 ≤ tilt := by
    unfold tilt
    apply (le_div_iff₀ hden).2
    linarith [theta_range.1]
  have htpos : 0 < tilt := zero_lt_one.trans_le ht
  change ((∑ o ∈ bad, N.choose o : ℕ) : ℝ) ≤ _
  rw [Nat.cast_sum]
  calc
    (∑ o ∈ bad, (N.choose o : ℝ)) ≤ (1+tilt)^N / tilt^((N:ℝ)*theta-cutoff B) :=
      weighted_choose_tail N bad (Finset.filter_subset _ _) ht
        (fun o ho => threshold_le hB (Finset.mem_filter.mp ho).2)
    _ = tilt^(cutoff B) * ((1+tilt)/tilt^theta)^N := by
      rw [Real.rpow_sub htpos, mul_comm (N:ℝ), Real.rpow_mul htpos.le,
        Real.rpow_natCast, div_pow]
      field_simp
    _ = _ := by rw [show tilt = theta/(1-theta) by rfl, growth_eq_entropy N htheta₀ htheta₁]

end G4Entropy

open scoped BigOperators

namespace CollatzConjecture.TriplingRationalLandingSign

/-- A nonpositive integral landing of the rational `(2/3)^a - 7`. -/
def NonpositiveHeight (a : ℕ) : Prop :=
  ∃ n : ℕ, ∃ M : ℤ, M ≤ 0 ∧
    (trace ((3 : ℤ)^a) (2^a-7*3^a) n).numerator = 3^a*M

noncomputable def nonpositiveHeights (A L : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico A (A+L)).filter NonpositiveHeight

private theorem in_heights {A L a : ℕ} (h : a ∈ nonpositiveHeights A L) :
    A ≤ a ∧ a < A+L ∧ NonpositiveHeight a := by
  classical
  obtain ⟨in_interval, negative⟩ := Finset.mem_filter.mp h
  obtain ⟨above, below⟩ := Finset.mem_Ico.mp in_interval
  exact ⟨above, below, negative⟩

theorem card_nonpositive_residue (A L N r : ℕ) (hr : r<3) (hN : 2≤N)
    (hL : L ≤ 2^(N-2)) :
    let B : ℕ := if r=0 then 7 else if r=1 then 10 else 5
    ((nonpositiveHeights A L).filter (fun a => a%3=r)).card ≤
      N+1 + ∑ o ∈ (Finset.range (N+1)).filter (fun o => 2^N < 3*B*3^o), N.choose o := by
  classical
  let heights := (nonpositiveHeights A L).filter (fun a => a%3=r)
  let shift : ℕ := if r=2 then 1 else 0
  let exponent (a : ℕ) := a/3+shift
  let start := A/3+shift
  let small := heights.filter (fun a => exponent a≤N)
  let large := heights.filter (fun a => ¬ exponent a≤N)
  let B : ℕ := if r=0 then 7 else if r=1 then 10 else 5
  have within {a : ℕ} (ha : a∈heights) : A≤a ∧ a<A+L ∧ NonpositiveHeight a ∧ a%3=r := by
    have original := in_heights (Finset.mem_filter.mp ha).1
    exact ⟨original.1, original.2.1, original.2.2, (Finset.mem_filter.mp ha).2⟩
  have inj : Set.InjOn exponent heights := by
    intro a ha b hb eq
    have ra := (within ha).2.2.2
    have rb := (within hb).2.2.2
    dsimp [exponent] at eq
    omega
  have smallEq : (small.image exponent).card=small.card := Finset.card_image_iff.mpr
    (inj.mono (Finset.filter_subset _ _))
  have largeEq : (large.image exponent).card=large.card := Finset.card_image_iff.mpr
    (inj.mono (Finset.filter_subset _ _))
  have smallBound : small.card≤N+1 := by
    rw [←smallEq, ←Finset.card_range (N+1)]
    apply Finset.card_le_card
    intro ell hell
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hell
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2)
  have largeBound : (large.image exponent).card ≤
      ∑ o ∈ (Finset.range (N+1)).filter (fun o => 2^N < 3*B*3^o), N.choose o := by
    apply card_nonpositive_native_exponents r N start L hr hN hL
    · intro ell hell
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hell
      obtain ⟨left, right, _, _⟩ := within (Finset.mem_filter.mp ha).1
      dsimp [exponent, start]
      omega
    · intro ell hell
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hell
      exact Nat.lt_of_not_ge (Finset.mem_filter.mp ha).2
    · intro ell hell
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hell
      obtain ⟨_, _, ⟨n, M, nonpos, land⟩, mod⟩ := within (Finset.mem_filter.mp ha).1
      refine ⟨a/3, n, M, rfl, nonpos, ?_⟩
      have height : 3*(a/3)+r=a := by omega
      simpa only [height] using land
  change heights.card≤_
  have split : small.card+large.card=heights.card :=
    Finset.card_filter_add_card_filter_not (fun a => exponent a≤N)
  rw [←split]
  exact Nat.add_le_add smallBound (largeEq ▸ largeBound)


end CollatzConjecture.TriplingRationalLandingSign

open scoped BigOperators

namespace CollatzConjecture.TriplingRationalLandingSign

private theorem tilt_positive : 0 < G4Entropy.tilt := by
  have log3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have thetaPositive : 0 < G4Entropy.theta :=
    div_pos (Real.log_pos (by norm_num)) log3
  have thetaSmall : G4Entropy.theta < 1 := by
    unfold G4Entropy.theta
    exact (div_lt_one log3).2 (Real.log_lt_log (by norm_num) (by norm_num))
  exact div_pos thetaPositive (sub_pos.mpr thetaSmall)

private theorem residue_real (A L N r : ℕ) (hr : r<3) (hN : 2≤N)
    (width : L≤2^(N-2)) :
    let B : ℕ := if r=0 then 7 else if r=1 then 10 else 5
    (((nonpositiveHeights A L).filter (fun a => a%3=r)).card : ℝ) ≤
      ((N+1 : ℕ):ℝ) + G4Entropy.tilt^(G4Entropy.cutoff B) *
        (2:ℝ)^((N:ℝ)*G4Entropy.binaryEntropy G4Entropy.theta) := by
  let B : ℕ := if r=0 then 7 else if r=1 then 10 else 5
  have hB : 0<B := by dsimp [B]; split <;> (try split) <;> decide
  change (((nonpositiveHeights A L).filter (fun a => a%3=r)).card : ℝ) ≤ _
  have count : ((nonpositiveHeights A L).filter (fun a => a%3=r)).card ≤
      N+1 + ∑ o ∈ (Finset.range (N+1)).filter (fun o => 2^N < 3*B*3^o), N.choose o :=
    card_nonpositive_residue A L N r hr hN width
  have count_real : (((nonpositiveHeights A L).filter (fun a => a%3=r)).card : ℝ) ≤
      ((N+1 : ℕ):ℝ) + ((∑ o ∈ (Finset.range (N+1)).filter
        (fun o => 2^N < 3*B*3^o), N.choose o : ℕ):ℝ) := by exact_mod_cast count
  exact count_real.trans (add_le_add (le_refl _) (G4Entropy.badSlope_choose_entropy N B hB))

/-- The nonpositive rational landings have a uniform sublinear bound over
all shifted intervals. Every nonpositive first integral landing is counted. -/
theorem nonpositive_height_uniform_bound :
    ∃ C : ℝ, 0<C ∧ ∀ A L : ℕ, 2≤L →
      ((nonpositiveHeights A L).card : ℝ) ≤ C*(L:ℝ)^(G4Entropy.binaryEntropy G4Entropy.theta) := by
  let gamma := G4Entropy.binaryEntropy G4Entropy.theta
  let K : ℝ := 4 + 1/(gamma*Real.log 2)
  let C7 := G4Entropy.tilt^(G4Entropy.cutoff 7)
  let C10 := G4Entropy.tilt^(G4Entropy.cutoff 10)
  let C5 := G4Entropy.tilt^(G4Entropy.cutoff 5)
  let C := 3*K + (C7+C10+C5)*(8:ℝ)^gamma
  have hK : 0<K := by
    have hg : 0<gamma := G4Entropy.theta_entropy_pos
    have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
    dsimp [K]
    positivity
  have h7 : 0<C7 := Real.rpow_pos_of_pos tilt_positive _
  have h10 : 0<C10 := Real.rpow_pos_of_pos tilt_positive _
  have h5 : 0<C5 := Real.rpow_pos_of_pos tilt_positive _
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro A L hL
  let N := L.log2+3
  let s0 := (nonpositiveHeights A L).filter (fun a => a%3=0)
  let s1 := (nonpositiveHeights A L).filter (fun a => a%3=1)
  let s2 := (nonpositiveHeights A L).filter (fun a => a%3=2)
  let X := (2:ℝ)^((N:ℝ)*gamma)
  let Y := (L:ℝ)^gamma
  have hN : 2≤N := by dsimp [N]; omega
  have logBound : L < 2^(L.log2+1) := ((Nat.log2_eq_iff (by omega : L≠0)).mp rfl).2
  have width : L≤2^(N-2) := by
    have exp : N-2=L.log2+1 := by dsimp [N]; omega
    rw [exp]
    exact logBound.le
  have all : nonpositiveHeights A L ⊆ (s0 ∪ s1) ∪ s2 := by
    intro a ha
    have r : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
    rcases r with r|r|r <;> simp [s0, s1, s2, ha, r]
  have card : (nonpositiveHeights A L).card ≤ s0.card+s1.card+s2.card :=
    (Finset.card_le_card all).trans ((Finset.card_union_le (s0 ∪ s1) s2).trans
      (Nat.add_le_add_right (Finset.card_union_le s0 s1) s2.card))
  have cb : ((nonpositiveHeights A L).card : ℝ) ≤ (s0.card:ℝ)+(s1.card:ℝ)+(s2.card:ℝ) := by
    exact_mod_cast card
  have r0 : (s0.card:ℝ) ≤ ((N+1 : ℕ):ℝ) + C7*X :=
    residue_real A L N 0 (by decide) hN width
  have r1 : (s1.card:ℝ) ≤ ((N+1 : ℕ):ℝ) + C10*X :=
    residue_real A L N 1 (by decide) hN width
  have r2 : (s2.card:ℝ) ≤ ((N+1 : ℕ):ℝ) + C5*X :=
    residue_real A L N 2 (by decide) hN width
  have logEstimate : ((N+1 : ℕ):ℝ) ≤ K*Y := G4Entropy.log2_add_four_le_entropy_power L hL
  have expEstimate : X≤(8:ℝ)^gamma*Y := G4Entropy.log2_entropy_growth L hL
  calc
    _ ≤ (s0.card:ℝ)+(s1.card:ℝ)+(s2.card:ℝ) := cb
    _ ≤ (((N+1 : ℕ):ℝ)+C7*X) + (((N+1 : ℕ):ℝ)+C10*X) + (((N+1 : ℕ):ℝ)+C5*X) :=
      add_le_add (add_le_add r0 r1) r2
    _ = 3*((N+1 : ℕ):ℝ) + (C7+C10+C5)*X := by ring
    _ ≤ 3*(K*Y) + (C7+C10+C5)*((8:ℝ)^gamma*Y) :=
      add_le_add (mul_le_mul_of_nonneg_left logEstimate (by norm_num))
        (mul_le_mul_of_nonneg_left expEstimate (by positivity))
    _ = C*Y := by dsimp only [C]; ring

theorem nonpositive_entropy_exponent_lt_one : G4Entropy.binaryEntropy G4Entropy.theta < 1 :=
  G4Entropy.theta_entropy_lt_one

private theorem reaches_odd_or_zero_for_first_landing (q x : ℤ) :
    ∃ n, (trace q x n).numerator = 0 ∨ (trace q x n).numerator%2=1 := by
  have bounded (d : ℕ) : ∀ x : ℤ, x.natAbs = d →
      ∃ n, (trace q x n).numerator = 0 ∨ (trace q x n).numerator%2=1 := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
        intro x size
        by_cases zero : x=0
        · exact ⟨0, Or.inl zero⟩
        by_cases even : x%2=0
        · let y := x/2
          have twice : x = 2*y := by dsimp [y]; omega
          have nonzero : y≠0 := by intro hz; rw [hz, mul_zero] at twice; exact zero twice
          have abs_twice : x.natAbs = 2*y.natAbs := by rw [twice, Int.natAbs_mul]; rfl
          have positive : 0 < y.natAbs := Int.natAbs_pos.mpr nonzero
          have smaller : y.natAbs<d := by omega
          obtain ⟨n, hn⟩ := ih y.natAbs smaller y rfl
          have first : (trace q x 1).numerator=y := by simp [trace, next, even, y]
          refine ⟨1+n, ?_⟩
          rw [numerator_append, first]
          exact hn
        · exact ⟨0, Or.inr (by change x%2=1; omega)⟩
  exact bounded x.natAbs x rfl

/-- Repeated halving reaches an odd numerator or zero. At an odd step a
factor of three can be cancelled from a positive denominator exponent. -/
theorem integral_landing_exists (ell : ℕ) (x : ℤ) :
    ∃ n : ℕ, ∃ M : ℤ, (trace ((3 : ℤ)^ell) x n).numerator = 3^ell*M := by
  induction ell generalizing x with
  | zero => exact ⟨0, x, by simp [trace]⟩
  | succ ell ih =>
      let q : ℤ := 3^ell
      have qodd : q%2=1 := power_three_odd ell
      have hq : (3 : ℤ)^(ell+1)=3*q := by rw [pow_succ, mul_comm]
      rcases reaches_odd_or_zero_for_first_landing (3*q) x with ⟨first, phase⟩
      rcases phase with phase | phase
      · exact ⟨first, 0, by rw [hq, phase, mul_zero]⟩
      · let p := trace (3*q) x first
        let y := (p.numerator+q)/2
        have step : (trace (3*q) x (first+1)).numerator = 3*y := by
          change (next (3*q) first p).numerator = 3*y
          have odd : p.numerator%2≠0 := by change p.numerator%2=1 at phase; omega
          simp only [next, odd, ite_false]
          change p.numerator%2=1 at phase
          dsimp [y]
          omega
        obtain ⟨later, M, land⟩ := ih y
        refine ⟨first+1+later, M, ?_⟩
        rw [hq, numerator_append, step, numerator_scale _ _ _ (by decide) qodd]
        change (trace q y later).numerator = q*M at land
        rw [land, mul_assoc]

noncomputable def firstIntegralClock (a : ℕ) : ℕ := by
  classical
  exact Nat.find (integral_landing_exists a (2^a-7*3^a))

noncomputable def firstIntegralValue (a : ℕ) : ℤ := by
  classical
  exact Classical.choose (Nat.find_spec (integral_landing_exists a (2^a-7*3^a)))

theorem firstIntegralValue_spec (a : ℕ) :
    (trace ((3 : ℤ)^a) (2^a-7*3^a) (firstIntegralClock a)).numerator = 3^a*firstIntegralValue a := by
  classical
  exact Classical.choose_spec (Nat.find_spec (integral_landing_exists a (2^a-7*3^a)))

noncomputable def firstNonpositiveHeights (A L : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico A (A+L)).filter (fun a => firstIntegralValue a≤0)

theorem first_nonpositive_height_uniform_bound :
    ∃ C : ℝ, 0<C ∧ ∀ A L : ℕ, 2≤L →
      ((firstNonpositiveHeights A L).card : ℝ) ≤ C*(L:ℝ)^(G4Entropy.binaryEntropy G4Entropy.theta) := by
  obtain ⟨C, hC, bound⟩ := nonpositive_height_uniform_bound
  refine ⟨C, hC, ?_⟩
  intro A L hL
  have containment : firstNonpositiveHeights A L ⊆ nonpositiveHeights A L := by
    classical
    intro a ha
    obtain ⟨in_range, negative⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨in_range, firstIntegralClock a, firstIntegralValue a,
      negative, firstIntegralValue_spec a⟩
  have card : ((firstNonpositiveHeights A L).card : ℝ) ≤ ((nonpositiveHeights A L).card : ℝ) := by
    exact_mod_cast Finset.card_le_card containment
  exact card.trans (bound A L hL)

#print axioms nonpositive_height_uniform_bound
#print axioms first_nonpositive_height_uniform_bound
#print axioms nonpositive_entropy_exponent_lt_one

end CollatzConjecture.TriplingRationalLandingSign
