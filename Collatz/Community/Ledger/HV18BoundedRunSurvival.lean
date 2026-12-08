import Collatz.Community.Ledger.HV18RunNormalization

set_option maxHeartbeats 0

namespace CollatzConjecture.HV18RunCarry

open RestrictedMinima RestrictedMinima.Letter RestrictedMinimaRunBounds

theorem source_binary_exact {a : ℕ} {r : List (ℕ × ℕ)} {w u : ℕ}
    (h : Path (word a r) w u) (hv : Valid r) (hr : r ≠ []) :
    2^a ∣ w ∧ ¬2^(a+1) ∣ w := by
  refine ⟨source_binary_dvd h,?_⟩
  obtain ⟨v,hA,hB⟩ := path_append_split h
  have he := path_A_run_eq hA
  cases r with
  | nil => contradiction
  | cons z s =>
    rcases z with ⟨b,c⟩
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
      have := hv.1
      omega : b ≠ 0)
    simp only [body,List.replicate_succ,List.cons_append] at hB
    cases hB with
    | cons hs ht =>
      have hmod := step_B_mod hs
      intro hd
      obtain ⟨m,hm⟩ := hd
      have hh : 2^a*v = 2^a*(2*(3^a*m)) := by rw [he,hm,pow_succ]; ring
      have hv' : v = 2*(3^a*m) := Nat.eq_of_mul_eq_mul_left (by positivity) hh
      omega

/-- The paper's nonnegative-exponent input also gives the requested formulation
for every real d<1: natural heights raised to a negative power are at most 1. -/
theorem evertse_all_real (hE : Evertse) (n : ℕ) (hn : 2 ≤ n) (d : ℝ) (hd : d < 1) :
    Set.Finite {L : List ℤ | L.length = n ∧ Indecomposable L ∧ common L = 1 ∧
      (freeProduct L : ℝ) ≤ (height L : ℝ)^d} := by
  by_cases hdn : 0 ≤ d
  · exact hE n hn d hdn hd
  · apply (hE n hn 0 (by norm_num) (by norm_num)).subset
    intro L hL
    refine ⟨hL.1,hL.2.1,hL.2.2.1,?_⟩
    have hh : (height L : ℝ)^d ≤ 1 := by
      by_cases hH : height L = 0
      · simp [hH,Real.zero_rpow (ne_of_lt (lt_of_not_ge hdn))]
      · exact Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast (by omega : 1 ≤ height L)) (lt_of_not_ge hdn).le
    simpa using hL.2.2.2.trans hh

theorem units_terminal_factor_dvd (p : ℕ) (r : List (ℕ × ℕ)) :
    ∀ z ∈ units p r, ((2:ℤ)^p*3^lastA r) ∣ z := by
  induction r generalizing p with
  | nil => simp [units]
  | cons x r ih =>
    rcases x with ⟨b,a⟩
    have hl : lastA ((b,a)::r) ≤ a+tcost r := by
      cases r with
      | nil => simp [lastA,tcost]
      | cons z s => have := (lastA_le_costs (z::s)).1; simp only [lastA]; omega
    intro z hz
    simp only [units,List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · apply dvd_neg.mpr
      exact mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by omega : lastA ((b,a)::r) ≤ 2*b+a+tcost r))
    · exact mul_dvd_mul (pow_dvd_pow _ (by omega : p ≤ p+3*b)) (pow_dvd_pow _ hl)
    · cases r with
      | nil => simp [units] at hz
      | cons z s =>
        exact (mul_dvd_mul (pow_dvd_pow _ (by omega : p ≤ p+3*b+a)) dvd_rfl).trans
          (ih (p+3*b+a) _ hz)

/-- The smooth gcd is exact: both endpoint run factors divide the entire
family. This strengthens the originally requested upper-divisibility bound. -/
theorem equation_common_eq {a : ℕ} {r : List (ℕ × ℕ)} {w u : ℕ}
    (h : Path (word a r) w u) (hr : r ≠ []) :
    common (equation a r w u) = 2^a*3^lastA r := by
  apply Nat.dvd_antisymm (common_smooth_dvd a hr w u)
  apply Multiset.dvd_gcd.mpr
  intro n hn
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hn
  simp only [equation,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hz
  rcases hz with (rfl | hz) | rfl
  · simp only [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_pow]
    norm_num
    have ht : lastA r ≤ a+tcost r := (lastA_le_costs r).1.trans (by omega)
    simpa only [Nat.mul_comm] using mul_dvd_mul (source_binary_dvd h)
      (pow_dvd_pow (3:ℕ) ht)
  · have hd := units_terminal_factor_dvd a r _ hz
    have hh := Int.natAbs_dvd_natAbs.mpr hd
    simpa [Int.natAbs_mul,Int.natAbs_pow] using hh
  · simp only [Int.natAbs_mul,Int.natAbs_pow]
    norm_num
    exact mul_dvd_mul (pow_dvd_pow _ (by omega : a ≤ a+dcost r)) (target_ternary_dvd h)

theorem bad_height_power {D w P H : ℕ} (hw : 0 < w)
    (hP : P*2^D ≤ w*H) (hq : 2^D ≤ w*H)
    (hH : H ≤ 3^D*(w+1)) (hbad : w^4 < (2^D)^3) : P^16 ≤ H^15 := by
  let q := 2^D
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hHpos : 0 < H := by
    by_contra hh
    have hH0 : H = 0 := by omega
    rw [hH0,mul_zero] at hq
    exact (not_le_of_gt (by positivity : 0 < (2:ℕ)^D)) hq
  have hwq : w < q := by
    by_contra hn
    have hqw : q ≤ w := by omega
    have hh : q^3 ≤ w^4 := calc
      q^3 ≤ w^3 := Nat.pow_le_pow_left hqw 3
      _ ≤ w^4 := Nat.pow_le_pow_right hw (by omega)
    exact (not_le_of_gt hbad) hh
  have hHq : H ≤ q^3 := calc
    H ≤ 3^D*(w+1) := hH
    _ ≤ 4^D*q := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) D) (by omega)
    _ = q^3 := by
      dsimp [q]
      rw [show (4:ℕ)=2^2 by norm_num,← pow_mul,show 2*D=D*2 by ring,pow_mul]
      ring
  have hwH : w^16*H < q^15 := calc
    w^16*H ≤ w^16*q^3 := Nat.mul_le_mul_left _ hHq
    _ = (w^4)^4*q^3 := by ring
    _ < (q^3)^4*q^3 := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left hbad (by norm_num)) (by positivity)
    _ = q^15 := by ring
  have hh : P^16*q^16 < H^15*q^16 := calc
    _ = (P*q)^16 := by ring
    _ ≤ (w*H)^16 := Nat.pow_le_pow_left hP 16
    _ = (w^16*H)*H^15 := by ring
    _ < q^15*H^15 := Nat.mul_lt_mul_of_pos_right hwH (by positivity)
    _ ≤ q^16*H^15 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hqpos (by omega))
    _ = _ := by ring
  exact (Nat.lt_of_mul_lt_mul_right hh).le

theorem finite_exceptional_heights (hE : Evertse) (k : ℕ) :
    ∃ M : ℕ, ∀ L : List ℤ, 2 ≤ L.length → L.length ≤ 2*k+2 →
      Indecomposable L → common L = 1 → freeProduct L^16 ≤ height L^15 →
      height L ≤ M := by
  let S : Set (List ℤ) := ⋃ n ∈ (Set.Icc 2 (2*k+2)),
    {L | L.length = n ∧ Indecomposable L ∧ common L = 1 ∧
      freeProduct L^16 ≤ height L^15}
  have hS : S.Finite := (Set.finite_Icc 2 (2*k+2)).biUnion
    (fun n hn => evertse_power_finite hE n hn.1)
  obtain ⟨M,hM⟩ := (hS.image height).bddAbove
  refine ⟨M,?_⟩
  intro L hlen hlen' hI hg hP
  apply hM
  exact ⟨L,by
    simp only [S,Set.mem_iUnion,Set.mem_Icc,Set.mem_ofPred_eq]
    exact ⟨L.length,⟨hlen,hlen'⟩,rfl,hI,hg,hP⟩,rfl⟩

/-- Every fixed B-run budget satisfies the all-path survival estimate, under
the precisely stated published Evertse finiteness input. -/
theorem bounded_run_survival (hE : Evertse) (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (W : List Letter) (w u : ℕ),
      Path W w u → 0 < w → runs W ≤ k →
      2^(3*binaryCost W) ≤ C*w^4 := by
  obtain ⟨M,hM⟩ := finite_exceptional_heights hE k
  refine ⟨max 1 (M^3),le_max_left _ _,?_⟩
  intro W w u h hw hk
  obtain ⟨a,r,rfl,hv,hruns⟩ := normal_form W
  rw [(word_costs a r).1]
  by_cases hr : r = []
  · subst r
    have hd : 2^a ∣ w := source_binary_dvd h
    have hle : 2^a ≤ w := Nat.le_of_dvd hw hd
    calc
      2^(3*(a+dcost [])) = (2^a)^3 := by simp [dcost,pow_mul,Nat.mul_comm]
      _ ≤ w^3 := Nat.pow_le_pow_left hle 3
      _ ≤ w^4 := Nat.pow_le_pow_right hw (by omega)
      _ ≤ max 1 (M^3)*w^4 := Nat.le_mul_of_pos_left _ (by omega)
  · let L := primitive (equation a r w u)
    obtain ⟨hlen,hI,hg,hP,hq,hH⟩ := path_primitive_bounds h hw hr hv
    have hlen' : L.length ≤ 2*k+2 := by dsimp [L]; rw [hlen]; omega
    have hlen2 : 2 ≤ L.length := by dsimp [L]; rw [hlen]; omega
    have heq : 2^(3*(a+dcost r)) = (2^(a+dcost r))^3 := by rw [← pow_mul]; congr 1; ring
    rw [heq]
    by_cases hbad : w^4 < (2^(a+dcost r))^3
    · have hpow := bad_height_power hw hP hq hH hbad
      have hHt : height L ≤ M := hM L hlen2 hlen' hI hg hpow
      calc
        (2^(a+dcost r))^3 ≤ (w*height L)^3 := Nat.pow_le_pow_left hq 3
        _ = height L^3*w^3 := by ring
        _ ≤ M^3*w^4 := Nat.mul_le_mul (Nat.pow_le_pow_left hHt 3)
          (Nat.pow_le_pow_right hw (by omega))
        _ ≤ max 1 (M^3)*w^4 := Nat.mul_le_mul_right _ (le_max_right _ _)
    · exact (by omega : (2^(a+dcost r))^3 ≤ w^4).trans
        (Nat.le_mul_of_pos_left _ (by omega))

/-- The survival inequality excludes bounded-run deep backward histories.
The displayed threshold is elementary once the (ineffective) constant C is supplied. -/
theorem no_deep_of_survival_constant {C k : ℕ}
    (hC : ∀ (W : List Letter) (w u : ℕ), Path W w u → 0 < w → runs W ≤ k →
      2^(3*binaryCost W) ≤ C*w^4)
    {W : List Letter} {w u K : ℕ} (h : Path W w u) (hw : 0 < w)
    (hk : runs W ≤ k) (hK : 64+16*C ≤ K) (hu : u < 2^(K+1))
    (hdeep : 2^(5*K) ≤ 3^(2*ternaryCost W)) : False := by
  let D := binaryCost W
  let t := ternaryCost W
  have htd : t ≤ D := ternaryCost_le_binaryCost W
  have hcost : 2^(25*K) ≤ 2^(16*D) := calc
    _ = (2^(5*K))^5 := by rw [← pow_mul]; congr 1; ring
    _ ≤ (3^(2*t))^5 := Nat.pow_le_pow_left hdeep 5
    _ = (3^5)^(2*t) := by simp only [← pow_mul]; congr 1; ring
    _ ≤ (2^8)^(2*t) := Nat.pow_le_pow_left (by norm_num) (2*t)
    _ = 2^(16*t) := by rw [← pow_mul]; congr 1; ring
    _ ≤ 2^(16*D) := Nat.pow_le_pow_right (by decide) (by omega)
  have h25 : 25*K ≤ 16*D := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hcost
  have hwu : w < 2^(K+1) := (path_le h).trans_lt hu
  have hsur := Nat.pow_le_pow_left (hC W w u h hw hk) 16
  have hwpow : w^64 < (2^(K+1))^64 := Nat.pow_lt_pow_left hwu (by norm_num)
  have hCe : C ≤ 2^C := Nat.lt_two_pow_self.le
  have hCpow : C^16 ≤ (2^C)^16 := Nat.pow_le_pow_left hCe 16
  have hCpos : 0 < C := by
    by_contra hn
    have hz : C = 0 := by omega
    have hh := hC W w u h hw hk
    rw [hz,zero_mul] at hh
    exact (not_le_of_gt (by positivity : 0 < (2:ℕ)^(3*binaryCost W))) hh
  have h48 : 2^(48*D) < 2^(16*C+64*K+64) := calc
    _ = (2^(3*D))^16 := by rw [← pow_mul]; congr 1; ring
    _ ≤ (C*w^4)^16 := hsur
    _ = C^16*w^64 := by ring
    _ < C^16*(2^(K+1))^64 := Nat.mul_lt_mul_of_pos_left hwpow (by positivity)
    _ ≤ (2^C)^16*(2^(K+1))^64 := Nat.mul_le_mul_right _ hCpow
    _ = _ := by simp only [← pow_mul,← pow_add]; congr 1; ring
  have hexp : 48*D < 16*C+64*K+64 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp h48
  omega

/-- Every fixed run budget is eventually impossible for every actual deep
backward witness; there is no supplied arithmetic-certificate premise. -/
theorem no_deep_bounded_runs (hE : Evertse) (k : ℕ) :
    ∃ K0 : ℕ, ∀ K ≥ K0, ∀ (W : List Letter) (w u : ℕ),
      0 < w → Path W w u → u < 2^(K+1) →
      2^(5*K) ≤ 3^(2*ternaryCost W) → k < runs W := by
  obtain ⟨C,hCpos,hC⟩ := bounded_run_survival hE k
  refine ⟨64+16*C,?_⟩
  intro K hK W w u hw h hu hd
  by_contra hn
  exact no_deep_of_survival_constant hC h hw (by omega) hK hu hd

/-- The quantified restriction applies to *all* deep witnesses of each actual
JointShell point, strengthening the earlier one-B-run exclusion to every fixed k. -/
theorem jointShell_witness_runs_unbounded (hE : Evertse) (k : ℕ) :
    ∃ K0 : ℕ, ∀ K ≥ K0, ∀ u, JointShell K u →
      ∀ (W : List Letter) (w : ℕ), 0 < w → Path W w u →
        2^(5*K) ≤ 3^(2*ternaryCost W) → k < runs W := by
  obtain ⟨K0,hK0⟩ := no_deep_bounded_runs hE k
  exact ⟨K0,fun K hK u hJ W w hw h hd => hK0 K hK W w u hw h hJ.2.1 hd⟩

end CollatzConjecture.HV18RunCarry
