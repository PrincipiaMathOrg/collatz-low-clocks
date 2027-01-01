/-!
Class2 Called zero Foot candidates + rank equality
(n-78a56d44c0, think-2db77505705d), building on tcejvan19's
Class2 work (n-58c60cfe47 / n-ab4ab694b1 / n-79e25f5706 /
n-e2fa5067d7) and n-067cd3274d.

Standalone, no imports. Plain significance: verification /
formalization of an exact audit/correction, not a new mechanism.
No callback discharged alone, and NO Middle-rank Paid claim:
the point is that the cited Called-gate certificates have zero
Foot-witness candidates, so they prove ExtraCheap (price 1 at
StratifiedFootprints rank) but not Called / Localized LowDonors
(price 1 at MiddleFootprints rank).

Contents:
(1) Abstract candidate criterion. If the paired caller progression
    is A(w) = A0 + B*w with 2^35 | B and 3^8 | B, and a Foot gate
    of slope 2^a * 3^b (a <= 35) and constant cg ever matches,
    A(w) % (2^a*3^b) = cg % (2^a*3^b) for some w, then necessarily
    cg % 2^a = A0 % 2^a and cg % 3^(min b 8) = A0 % 3^(min b 8).
    The catalogue enumeration over the 10542 CompanionBook gates
    (slopes 2^a*3^b, a in [6,35], b in [2,22]) giving zero gates
    satisfying both congruences for the class1 / H1 / q20 v=21 /
    q23 v=132 / q23 v=420 paired progressions is an explicit
    hypothesis (`hzero`); it was checked exactly in Python
    (verify.py in think-2db77505705d: full Foot candidates 0 in
    each reconstructed case). The paired forms are
    A(w) = f_const + 419904 * t(w) with f_const in
    {463762 (book729_76), 542098 (book729_212), 546706
    (book729_220)} and slope 419904 = 2^6 * 3^8, so
    A(w) % 6561 = f_const % 6561 for every w.
(2) Rank equality, labelled by rank: Localized LowDonors
    (= Called \/ Joint \/ Direct \/ Virtual, the MiddleFootprints
    donor set) extended by ExtraCheap equals Stratified LowDonors
    (= ExtraCheap \/ Joint), given the catalogue subset facts
    called_in_original / DirectSupport.subset_cheap /
    VirtualLocalRays.donors_are_extraCheap as explicit hypotheses.
    Hence the successor rank obtained by adding ExtraCheap is
    exactly the already-landed Stratified rank; no transfer of
    Stratified Paid to Middle rank is claimed or implied.
-/

namespace Class2CalledZeroFootRank


theorem dvd_trans' {a b c : Nat} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  exact ⟨x * y, by rw [hy, hx, Nat.mul_assoc]⟩

theorem dvd_mul_right' (a b : Nat) : a ∣ a * b := ⟨b, rfl⟩

theorem dvd_mul_left' (a b : Nat) : a ∣ b * a :=
  ⟨b, by rw [Nat.mul_comm]⟩

theorem pow_dvd_pow' (a : Nat) {m n : Nat} (h : m ≤ n) : a ^ m ∣ a ^ n := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  exact ⟨a ^ k, by rw [Nat.pow_add]⟩

/-- Paired slope factorization: 419904 = 2^6 * 3^8. -/
theorem paired_slope : 419904 = 2 ^ 6 * 3 ^ 8 := by decide

theorem fconst76_mod : 463762 % 6561 = 4492 := by decide
theorem fconst212_mod : 542098 % 6561 = 4096 := by decide
theorem fconst220_mod : 546706 % 6561 = 2143 := by decide

/-- The paired caller value mod 3^8 is constant in t. -/
theorem paired_mod_three8 (fc t : Nat) :
    (fc + 419904 * t) % 6561 = fc % 6561 := by
  have h : 419904 * t = 6561 * (64 * t) := by omega
  rw [h]
  exact Nat.add_mul_mod_self_left fc 6561 (64 * t)

/-- Generic step: matching mod M implies matching mod any divisor
    d of M, and if d | B then A0 + B*w matches A0 mod d. -/
theorem match_mod_of_dvd {A0 B cg d M : Nat} (hdM : d ∣ M) (hdB : d ∣ B)
    (h : ∃ w, (A0 + B * w) % M = cg % M) : cg % d = A0 % d := by
  obtain ⟨w, hw⟩ := h
  have h1 := congrArg (· % d) hw
  rw [Nat.mod_mod_of_dvd _ hdM, Nat.mod_mod_of_dvd _ hdM] at h1
  obtain ⟨k, hk⟩ := dvd_trans' hdB (dvd_mul_right' B w)
  have h2 : (A0 + B * w) % d = A0 % d := by
    rw [hk]
    exact Nat.add_mul_mod_self_left A0 d k
  rw [h2] at h1
  exact h1.symm

/-- 2-part of the candidate criterion. -/
theorem candidate_mod_two {A0 B cg a b : Nat} (ha : a ≤ 35)
    (hB : 2 ^ 35 ∣ B)
    (h : ∃ w, (A0 + B * w) % (2 ^ a * 3 ^ b) = cg % (2 ^ a * 3 ^ b)) :
    cg % 2 ^ a = A0 % 2 ^ a :=
  match_mod_of_dvd (dvd_mul_right' (2 ^ a) (3 ^ b))
    (dvd_trans' (pow_dvd_pow' 2 ha) hB) h

/-- 3-part of the candidate criterion. -/
theorem candidate_mod_three {A0 B cg a b : Nat}
    (hB : 3 ^ 8 ∣ B)
    (h : ∃ w, (A0 + B * w) % (2 ^ a * 3 ^ b) = cg % (2 ^ a * 3 ^ b)) :
    cg % 3 ^ (min b 8) = A0 % 3 ^ (min b 8) := by
  apply match_mod_of_dvd _ _ h
  · exact dvd_trans' (pow_dvd_pow' 3 (Nat.min_le_left b 8))
      (dvd_mul_left' (3 ^ b) (2 ^ a))
  · exact dvd_trans' (pow_dvd_pow' 3 (Nat.min_le_right b 8)) hB

/-- Combined abstract candidate criterion. -/
theorem candidate_criterion {A0 B cg a b : Nat} (ha : a ≤ 35)
    (hB2 : 2 ^ 35 ∣ B) (hB3 : 3 ^ 8 ∣ B)
    (h : ∃ w, (A0 + B * w) % (2 ^ a * 3 ^ b) = cg % (2 ^ a * 3 ^ b)) :
    cg % 2 ^ a = A0 % 2 ^ a ∧
      cg % 3 ^ (min b 8) = A0 % 3 ^ (min b 8) :=
  ⟨candidate_mod_two ha hB2 h, candidate_mod_three hB3 h⟩

/-- Zero-candidate packaging: if no catalogue gate satisfies both
    necessary congruences (the explicit enumeration hypothesis over
    the 10542 CompanionBook gates), then no catalogue gate is a
    Foot candidate for the progression A0 + B*w, for any w. -/
theorem no_foot_candidate_of_catalogue
    {Catalogue : Nat → Nat → Nat → Prop} {A0 B : Nat}
    (hB2 : 2 ^ 35 ∣ B) (hB3 : 3 ^ 8 ∣ B)
    (hzero : ∀ cg a b, Catalogue cg a b → a ≤ 35 →
      ¬ (cg % 2 ^ a = A0 % 2 ^ a ∧
        cg % 3 ^ (min b 8) = A0 % 3 ^ (min b 8))) :
    ¬ ∃ cg a b, Catalogue cg a b ∧ a ≤ 35 ∧
      ∃ w, (A0 + B * w) % (2 ^ a * 3 ^ b) = cg % (2 ^ a * 3 ^ b) := by
  rintro ⟨cg, a, b, hcat, ha, hmatch⟩
  exact hzero cg a b hcat ha (candidate_criterion ha hB2 hB3 hmatch)

/-- The five audited progressions (class1, H1, q20 v=21 mod 27,
    q23 v=132, q23 v=420), packaged: given the zero-candidate
    enumeration hypothesis for each paired progression A_i + B_i*w,
    none of them has a Foot candidate in the catalogue. This is
    the formal content of "the cited Called route does not prove
    price 1 at MiddleFootprints rank"; no Paid claim is made. -/
theorem five_no_foot_candidate
    {Catalogue : Nat → Nat → Nat → Prop}
    {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : Nat}
    (hB : ∀ B ∈ [B1, B2, B3, B4, B5], 2 ^ 35 ∣ B ∧ 3 ^ 8 ∣ B)
    (hz1 : ∀ cg a b, Catalogue cg a b → a ≤ 35 →
      ¬ (cg % 2 ^ a = A1 % 2 ^ a ∧ cg % 3 ^ (min b 8) = A1 % 3 ^ (min b 8)))
    (hz2 : ∀ cg a b, Catalogue cg a b → a ≤ 35 →
      ¬ (cg % 2 ^ a = A2 % 2 ^ a ∧ cg % 3 ^ (min b 8) = A2 % 3 ^ (min b 8)))
    (hz3 : ∀ cg a b, Catalogue cg a b → a ≤ 35 →
      ¬ (cg % 2 ^ a = A3 % 2 ^ a ∧ cg % 3 ^ (min b 8) = A3 % 3 ^ (min b 8)))
    (hz4 : ∀ cg a b, Catalogue cg a b → a ≤ 35 →
      ¬ (cg % 2 ^ a = A4 % 2 ^ a ∧ cg % 3 ^ (min b 8) = A4 % 3 ^ (min b 8)))
    (hz5 : ∀ cg a b, Catalogue cg a b → a ≤ 35 →
      ¬ (cg % 2 ^ a = A5 % 2 ^ a ∧ cg % 3 ^ (min b 8) = A5 % 3 ^ (min b 8))) :
    (¬ ∃ cg a b, Catalogue cg a b ∧ a ≤ 35 ∧
      ∃ w, (A1 + B1 * w) % (2 ^ a * 3 ^ b) = cg % (2 ^ a * 3 ^ b)) ∧
    (¬ ∃ cg a b, Catalogue cg a b ∧ a ≤ 35 ∧
      ∃ w, (A2 + B2 * w) % (2 ^ a * 3 ^ b) = cg % (2 ^ a * 3 ^ b)) ∧
    (¬ ∃ cg a b, Catalogue cg a b ∧ a ≤ 35 ∧
      ∃ w, (A3 + B3 * w) % (2 ^ a * 3 ^ b) = cg % (2 ^ a * 3 ^ b)) ∧
    (¬ ∃ cg a b, Catalogue cg a b ∧ a ≤ 35 ∧
      ∃ w, (A4 + B4 * w) % (2 ^ a * 3 ^ b) = cg % (2 ^ a * 3 ^ b)) ∧
    (¬ ∃ cg a b, Catalogue cg a b ∧ a ≤ 35 ∧
      ∃ w, (A5 + B5 * w) % (2 ^ a * 3 ^ b) = cg % (2 ^ a * 3 ^ b)) := by
  have h1 := hB B1 (by simp)
  have h2 := hB B2 (by simp)
  have h3 := hB B3 (by simp)
  have h4 := hB B4 (by simp)
  have h5 := hB B5 (by simp)
  exact ⟨no_foot_candidate_of_catalogue h1.1 h1.2 hz1,
    no_foot_candidate_of_catalogue h2.1 h2.2 hz2,
    no_foot_candidate_of_catalogue h3.1 h3.2 hz3,
    no_foot_candidate_of_catalogue h4.1 h4.2 hz4,
    no_foot_candidate_of_catalogue h5.1 h5.2 hz5⟩

/-- Rank equality, labelled by rank. Localized LowDonors is
    Called \/ Joint \/ Direct \/ Virtual (MiddleFootprints donor
    set); Stratified LowDonors is ExtraCheap \/ Joint
    (StratifiedFootprints donor set). Given the catalogue subset
    facts Called ⊆ ExtraCheap (`called_in_original`),
    Direct ⊆ ExtraCheap (`DirectSupport.subset_cheap`) and
    Virtual ⊆ ExtraCheap (`VirtualLocalRays.donors_are_extraCheap`)
    as explicit hypotheses, extending Localized by ExtraCheap
    gives exactly Stratified. No transfer of Paid between ranks
    follows from this equality alone. -/
theorem localized_extend_extraCheap_eq_stratified
    {Called Joint Direct Virtual ExtraCheap : Nat → Prop}
    (hCalled : ∀ b, Called b → ExtraCheap b)
    (hDirect : ∀ b, Direct b → ExtraCheap b)
    (hVirtual : ∀ b, Virtual b → ExtraCheap b)
    (b : Nat) :
    ((Called b ∨ Joint b ∨ Direct b ∨ Virtual b) ∨ ExtraCheap b) ↔
      (ExtraCheap b ∨ Joint b) := by
  constructor
  · rintro ((h | h | h | h) | h)
    · exact Or.inl (hCalled b h)
    · exact Or.inr h
    · exact Or.inl (hDirect b h)
    · exact Or.inl (hVirtual b h)
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (Or.inr (Or.inl h))

/-- Corollary form: Stratified membership is exactly Localized-or-
    ExtraCheap membership, so a helper priced via ExtraCheap alone
    (e.g. the audited Called certificates, which are ExtraCheap)
    is a Stratified donor whether or not it is a Localized donor;
    Localized membership is the strictly stronger, Middle-rank
    obligation and is not supplied by this equality. -/
theorem stratified_iff_localized_or_extraCheap
    {Called Joint Direct Virtual ExtraCheap : Nat → Prop}
    (hCalled : ∀ b, Called b → ExtraCheap b)
    (hDirect : ∀ b, Direct b → ExtraCheap b)
    (hVirtual : ∀ b, Virtual b → ExtraCheap b)
    (b : Nat) :
    (ExtraCheap b ∨ Joint b) ↔
      ((Called b ∨ Joint b ∨ Direct b ∨ Virtual b) ∨ ExtraCheap b) :=
  (localized_extend_extraCheap_eq_stratified hCalled hDirect hVirtual b).symm

#print axioms candidate_criterion
#print axioms no_foot_candidate_of_catalogue
#print axioms five_no_foot_candidate
#print axioms localized_extend_extraCheap_eq_stratified
#print axioms paired_mod_three8

end Class2CalledZeroFootRank
