import Collatz.Community.Ledger.SparseSharePositive
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The share of `S` outside `Residual4`: the class of least modulus, and unions of classes

Hold-free follow-up to `SparseSharePositive` (findings n-b84188e398, n-302059d94e). That file
proves a positive share of the sparse set `S` outside `Residual4` with the constant
`18822 * 2^2019`, from one class `k = r (mod 3^332)`. Here:

* `fullPair_min`: `fullPair k = true` on the explicit class `512 k + 35 = 0 (mod 3^37)`, that is
  `B = 10 + 144 k = 5/32 (mod 3^39)`, for `B` of at least 44 binary digits. The two fixed words
  have 36 odd steps of 39 and 41 odd steps of 44. No class of smaller modulus can carry two fixed
  words: an affordable word into `9 B - 1` needs 41 odd steps, hence `k` modulo `3^37`
  (hand argument and exact search in the findings note of worker wshr; not proved in Lean).
* `share_min_class`: for every `X ≥ 2^200`,
  `#{c ≤ X : S c} ≤ 18822 * 2^201 * #{c ≤ X : S c, test4 (c / 144) = true}`.
* `share_of_classes`: the lower bounds of disjoint classes of one modulus add. With `n` certified
  residues the constant becomes `18822 * 2^(3b+15) / n`.
* `min_class_step`: `OneFamilyResidual.StepOn` on the class.

This is a bounded-clock certificate on a congruence class. It gives a lower bound only: no upper
bound for any share is proved, and Step on `Residual4` stays open. Summing
`SparseShareOdd.sparse_share_odd_explicit` over classes cannot give a large share: a class
`k (mod 3^e)` gets `1 / (18822 * 2^(3b+15))` with `3^(e+2) ≤ 2^b`, and there are at most `3^e`
classes, so the total is below `2^-156` for every family of such classes with `e ≥ 37`. -/

namespace CollatzConjecture.SparseShareUnion

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport

/-- Forward word of the lower arm: 34 odd steps, then even, odd, even, odd, even. Length 39,
36 odd steps. -/
def lowWord : List Bool :=
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, false, true, false, true, false]

/-- Forward word of the upper arm: 39 odd steps, then even, odd, even, even, odd. Length 44,
41 odd steps. -/
def upWord : List Bool :=
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, false, true, false, false, true]

/-- The class of `k`: `512 r0 + 35 = 0 (mod 3^37)`, that is `B = 10 + 144 k = 5/32 (mod 3^39)`. -/
def r0 : ℕ := 352663762231035044

theorem r0_class : 3 ^ 37 ∣ 512 * r0 + 35 := by decide

theorem r0_lt : r0 < 3 ^ 37 := by decide

theorem low_len : lowWord.length = 39 := by decide

theorem low_odds : TriplingPhysicalBitHorizonWords.odds lowWord = 36 := by decide

theorem low_offset : TriplingPhysicalBitHorizonWords.offset lowWord = 150094721196345041 := by decide

theorem up_len : upWord.length = 44 := by decide

theorem up_odds : TriplingPhysicalBitHorizonWords.odds upWord = 41 := by decide

theorem up_offset : TriplingPhysicalBitHorizonWords.offset upWord = 36473003523996366947 := by decide

theorem low_good : TriplingInverseWordFirstAddress.Good (1 * 196609) lowWord := by
  unfold TriplingInverseWordFirstAddress.Good
  rw [low_len, low_odds]
  decide

theorem up_good : TriplingInverseWordFirstAddress.Good (9 * 196609) upWord := by
  unfold TriplingInverseWordFirstAddress.Good
  rw [up_len, up_odds]
  decide

theorem low_numeric : 2 ^ 39 * (10 + 16 * (9 * r0)) ≡ 150094721196345041 [MOD 3 ^ 36] := by
  decide

theorem up_numeric : 2 ^ 44 * (89 + 16 * (81 * r0)) ≡ 36473003523996366947 [MOD 3 ^ 41] := by
  decide

theorem low_address (k : ℕ) (hk : k ≡ r0 [MOD 3 ^ 37]) : TriplingInverseWordFirstAddress.Address lowWord (10 + 144 * k) := by
  unfold TriplingInverseWordFirstAddress.Address
  rw [low_len, low_odds, low_offset]
  have h1 : k ≡ r0 [MOD 3 ^ 34] := hk.of_dvd (pow_dvd_pow 3 (by norm_num))
  have h2 : 9 * k ≡ 9 * r0 [MOD 9 * 3 ^ 34] := h1.mul_left' 9
  have e : (9 : ℕ) * 3 ^ 34 = 3 ^ 36 := by norm_num
  rw [e] at h2
  have h3 : 2 ^ 39 * (10 + 16 * (9 * k)) ≡ 2 ^ 39 * (10 + 16 * (9 * r0)) [MOD 3 ^ 36] :=
    ((h2.mul_left 16).add_left 10).mul_left _
  have e2 : 10 + 144 * k = 10 + 16 * (9 * k) := by ring
  rw [e2]
  exact h3.trans low_numeric

theorem up_address (k : ℕ) (hk : k ≡ r0 [MOD 3 ^ 37]) :
    TriplingInverseWordFirstAddress.Address upWord (9 * (10 + 144 * k) - 1) := by
  unfold TriplingInverseWordFirstAddress.Address
  rw [up_len, up_odds, up_offset]
  have h2 : 81 * k ≡ 81 * r0 [MOD 81 * 3 ^ 37] := hk.mul_left' 81
  have e : (81 : ℕ) * 3 ^ 37 = 3 ^ 41 := by norm_num
  rw [e] at h2
  have h3 : 2 ^ 44 * (89 + 16 * (81 * k)) ≡ 2 ^ 44 * (89 + 16 * (81 * r0)) [MOD 3 ^ 41] :=
    ((h2.mul_left 16).add_left 89).mul_left _
  have e2 : 9 * (10 + 144 * k) - 1 = 89 + 16 * (81 * k) := by
    clear h2 h3 hk e
    omega
  rw [e2]
  exact h3.trans up_numeric

/-- **The class of least modulus.** For `k = r0 (mod 3^37)` and `B = 10 + 144 k` of at least 44
binary digits, both `B` and `9 B - 1` have an affordable ancestor within the full binary horizon,
by the fixed words `lowWord` and `upWord`. -/
theorem fullPair_min (k : ℕ) (hk : k ≡ r0 [MOD 3 ^ 37]) (big : 43 ≤ (10 + 144 * k).log2) :
    TriplingFullHorizonResidual.fullPair k = true := by
  have bp : 0 < 10 + 144 * k := by omega
  have up : 0 < 9 * (10 + 144 * k) - 1 := by omega
  obtain ⟨y, yp, py, lo⟩ := TriplingInverseWordFirstAddress.strict_payment_at_most (a := 1) (K := 196609) (B := 10 + 144 * k)
    (by decide) bp (by omega) low_good (low_address k hk)
  obtain ⟨z, zp, pz, hi⟩ := TriplingInverseWordFirstAddress.strict_payment_at_most (a := 9) (K := 196609) (B := 10 + 144 * k)
    (by decide) up (by omega) up_good (up_address k hk)
  have lenL : lowWord.length ≤ (10 + 144 * k).log2 + 1 := by
    rw [low_len]
    omega
  have lenU : upWord.length ≤ (10 + 144 * k).log2 + 1 := by
    rw [up_len]
    omega
  show (TriplingShortAncestorResidual.search (10 + 144 * k) ((10 + 144 * k).log2 + 1)
      (10 + 144 * k) &&
    TriplingShortAncestorResidual.search (10 + 144 * k) ((10 + 144 * k).log2 + 1)
      (9 * (10 + 144 * k) - 1)) = true
  apply Bool.and_eq_true_iff.mpr
  exact ⟨(TriplingShortAncestorResidual.search_iff ..).mpr
      ⟨y, lowWord.length, yp, py.le, lenL, (TriplingPhysicalBitHorizonWords.itinerary lo).1⟩,
    (TriplingShortAncestorResidual.search_iff ..).mpr
      ⟨z, upWord.length, zp, pz.le, lenU, (TriplingPhysicalBitHorizonWords.itinerary hi).1⟩⟩

/-- The share of one class `k = r (mod N)` on which `fullPair` holds from a size threshold `T`,
with the explicit constant of `SparseShareOdd.sparse_share_odd_explicit` and the residue of
`c / 144` kept in the counted set, so that classes can be added. `M = 9 N` is odd, `M ≤ 2^b`. -/
theorem class_share (M b N r T : ℕ) (hM : Odd M) (hb : M ≤ 2 ^ b) (hMN : M = 9 * N)
    (hco : Nat.Coprime N 64) (hr : r < N) (hNbig : ∀ c, M ≤ c → T ≤ c.log2)
    (hfull : ∀ k, k ≡ r [MOD N] → T ≤ (10 + 144 * k).log2 →
      TriplingFullHorizonResidual.fullPair k = true)
    (X : ℕ) (hX : 51208120046 ≤ X) (hXD : 2 ^ (3 * b + 14) ≤ X) :
    ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true)).card ≤
      18822 * (2 * 2 ^ (3 * b + 14)) * ((Finset.Icc 1 X).filter
        (fun c => (sparse Nat.size paperRequests c = true ∧
          TriplingFullHorizonResidual.test4 (c / 144) = true) ∧ (c / 144) % N = r)).card := by
  have hMpos : 0 < M := hM.pos
  have h9 : 9 ∣ M := Dvd.intro N hMN.symm
  have co : Nat.Coprime (2 ^ 8) M := Nat.Coprime.pow_left 8 (Nat.coprime_two_left.mpr hM)
  have e8 : (2 : ℕ) ^ 8 = 256 := by norm_num
  rw [e8] at co
  obtain ⟨c0, hc256, hcM⟩ : ∃ c0, c0 ≡ 103 [MOD 256] ∧ c0 ≡ 39 + 576 * r [MOD M] :=
    ⟨_, (Nat.chineseRemainder co 103 (39 + 576 * r)).2⟩
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 = c0 % (256 * M) := ⟨_, rfl⟩
  have hlt : a0 < 256 * M := by
    rw [ha0]
    exact Nat.mod_lt _ (by positivity)
  have hmm : a0 ≡ c0 [MOD 256 * M] := by
    rw [ha0]
    exact Nat.mod_modEq _ _
  have h256 : a0 ≡ 103 [MOD 256] := (hmm.of_dvd (dvd_mul_right 256 M)).trans hc256
  have hM3 : a0 ≡ 39 + 576 * r [MOD M] := (hmm.of_dvd (dvd_mul_left M 256)).trans hcM
  have ha : a0 % 256 = 103 := by
    have := h256
    unfold Nat.ModEq at this
    omega
  have ha9 : a0 % 9 = 3 := by
    have := hM3.of_dvd h9
    unfold Nat.ModEq at this
    omega
  have key : ∀ c, sparse Nat.size paperRequests c = true → (4 * c - 1) % (256 * M) = a0 →
      256 * M ≤ 4 * c - 1 →
      TriplingFullHorizonResidual.test4 (c / 144) = true ∧ (c / 144) % N = r := by
    intro c hS hcls hbigc
    have prof : c % 144 = 10 := sparse_profile hS
    obtain ⟨k, hk⟩ : ∃ k, c = 10 + 144 * k := ⟨c / 144, by omega⟩
    subst hk
    have hdiv : (10 + 144 * k) / 144 = k := by omega
    have e4 : 4 * (10 + 144 * k) - 1 = 39 + 576 * k := by omega
    rw [e4] at hcls hbigc
    have h1 : 39 + 576 * k ≡ a0 [MOD 256 * M] := by
      unfold Nat.ModEq
      rw [hcls]
      exact (Nat.mod_eq_of_lt hlt).symm
    have h2 : 39 + 576 * k ≡ 39 + 576 * r [MOD M] :=
      (h1.of_dvd (dvd_mul_left M 256)).trans hM3
    have h3 : 576 * k ≡ 576 * r [MOD M] := Nat.ModEq.add_left_cancel' 39 h2
    have e : ∀ z : ℕ, 576 * z = 9 * (64 * z) := fun z => by ring
    rw [e k, e r, hMN] at h3
    have h5 : 64 * k ≡ 64 * r [MOD N] := Nat.ModEq.mul_left_cancel' (by norm_num) h3
    have h6 : k ≡ r [MOD N] := Nat.ModEq.cancel_left_of_coprime hco h5
    have hlog : T ≤ (10 + 144 * k).log2 := hNbig _ (by omega)
    have full := hfull k h6 hlog
    rw [hdiv]
    refine ⟨?_, ?_⟩
    · unfold TriplingFullHorizonResidual.test4
      rw [full, Bool.or_true]
    · have h7 : k % N = r % N := h6
      rw [h7]
      exact Nat.mod_eq_of_lt hr
  have h := SparseShareOdd.sparse_share_odd_explicit M b a0 hM h9 hb ha ha9 hlt X hX hXD
  have hsub : (Finset.Icc 1 X).filter
      (fun c => sparse Nat.size paperRequests c = true ∧
        (4 * c - 1) % (256 * M) = a0 ∧ 256 * M ≤ 4 * c - 1) ⊆
      (Finset.Icc 1 X).filter
        (fun c => (sparse Nat.size paperRequests c = true ∧
          TriplingFullHorizonResidual.test4 (c / 144) = true) ∧ (c / 144) % N = r) := by
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    obtain ⟨hI, hS, hcls, hbigc⟩ := hc
    exact ⟨hI, ⟨hS, (key c hS hcls hbigc).1⟩, (key c hS hcls hbigc).2⟩
  exact h.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

/-- **Lower bounds of disjoint classes add.** For a finite set `rs` of residues modulo `N`, each
carrying `fullPair` from the size threshold `T`, the accepted parents number at least
`rs.card / (18822 * 2^(3b+15))` of the sparse parents up to `X`. -/
theorem share_of_classes (M b N T : ℕ) (rs : Finset ℕ) (hM : Odd M) (hb : M ≤ 2 ^ b)
    (hMN : M = 9 * N) (hco : Nat.Coprime N 64) (hrs : ∀ r ∈ rs, r < N)
    (hNbig : ∀ c, M ≤ c → T ≤ c.log2)
    (hfull : ∀ r ∈ rs, ∀ k, k ≡ r [MOD N] → T ≤ (10 + 144 * k).log2 →
      TriplingFullHorizonResidual.fullPair k = true)
    (X : ℕ) (hX : 51208120046 ≤ X) (hXD : 2 ^ (3 * b + 14) ≤ X) :
    rs.card * ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true)).card ≤
      18822 * (2 * 2 ^ (3 * b + 14)) * ((Finset.Icc 1 X).filter
        (fun c => sparse Nat.size paperRequests c = true ∧
          TriplingFullHorizonResidual.test4 (c / 144) = true)).card := by
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ, A = (Finset.Icc 1 X).filter
      (fun c => sparse Nat.size paperRequests c = true ∧
        TriplingFullHorizonResidual.test4 (c / 144) = true) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n =
      ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true)).card := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 18822 * (2 * 2 ^ (3 * b + 14)) := ⟨_, rfl⟩
  rw [← hA, ← hn, ← hC]
  have hfib : ∀ r ∈ rs, n ≤ C * ((A.filter (fun c => (c / 144) % N ∈ rs)).filter
      (fun c => (c / 144) % N = r)).card := by
    intro r hr
    have h := class_share M b N r T hM hb hMN hco (hrs r hr) hNbig (hfull r hr) X hX hXD
    rw [← hn, ← hC] at h
    refine h.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨hI, hacc, hres⟩ := hc
    rw [Finset.mem_filter, Finset.mem_filter, hA, Finset.mem_filter]
    exact ⟨⟨⟨hI, hacc⟩, by rw [hres]; exact hr⟩, hres⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun c : ℕ => (c / 144) % N)
    (s := A.filter (fun c => (c / 144) % N ∈ rs)) (t := rs)
    (fun c hc => (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2)
  calc rs.card * n = ∑ _r ∈ rs, n := (Finset.sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ r ∈ rs, C * ((A.filter (fun c => (c / 144) % N ∈ rs)).filter
          (fun c => (c / 144) % N = r)).card := Finset.sum_le_sum hfib
    _ = C * (A.filter (fun c => (c / 144) % N ∈ rs)).card := by rw [← Finset.mul_sum, ← hsum]
    _ ≤ C * A.card := Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _))

theorem three_pow_le : (3 : ℕ) ^ 39 ≤ 2 ^ 62 := by norm_num

theorem two_pow_le : (2 : ℕ) ^ 43 ≤ 3 ^ 39 := by norm_num

/-- **Share of `S` outside `Residual4` with the explicit constant `18822 * 2^201`.** For every
`X ≥ 2^200`, the sparse parents `c ≤ X` number at most `18822 * 2^201` times the sparse parents
`c ≤ X` accepted by `test4`. The accepted parents counted are those of the class
`c / 144 = r0 (mod 3^37)`. -/
theorem share_min_class (X : ℕ) (hX : 2 ^ 200 ≤ X) :
    ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true)).card ≤
      18822 * 2 ^ 201 * ((Finset.Icc 1 X).filter
        (fun c => sparse Nat.size paperRequests c = true ∧
          TriplingFullHorizonResidual.test4 (c / 144) = true)).card := by
  have hNbig : ∀ c, 3 ^ 39 ≤ c → 43 ≤ c.log2 := by
    intro c hc
    have hpos : 0 < c := lt_of_lt_of_le (by positivity) hc
    exact (Nat.le_log2 hpos.ne').2 (two_pow_le.trans hc)
  have h := share_of_classes (3 ^ 39) 62 (3 ^ 37) 43 {r0}
    ((show Odd (3 : ℕ) by decide).pow) three_pow_le (by norm_num)
    (Nat.Coprime.pow_left 37 (by decide))
    (fun r hr => by rw [Finset.mem_singleton.1 hr]; exact r0_lt) hNbig
    (fun r hr k hk big => by
      rw [Finset.mem_singleton.1 hr] at hk
      exact fullPair_min k hk big)
    X (le_trans (by norm_num) hX) hX
  rw [Finset.card_singleton, Nat.one_mul] at h
  have e : (18822 : ℕ) * (2 * 2 ^ (3 * 62 + 14)) = 18822 * 2 ^ 201 := by norm_num
  rw [e] at h
  exact h

/-- Step at the `StepOn` level of `OneFamilyResidual` on the class of least modulus. -/
theorem min_class_step : OneFamilyResidual.StepOn
    (fun B => B / 144 ≡ r0 [MOD 3 ^ 37] ∧ 43 ≤ B.log2) := by
  intro P hp B pB hS hR below
  obtain ⟨cls, big⟩ := hR
  have prof : B % 144 = 10 := sparse_profile (fuel := Nat.size) (rays := paperRequests) hS
  have eq : 10 + 144 * (B / 144) = B := by omega
  have full := fullPair_min (B / 144) cls (by rw [eq]; exact big)
  refine SparseSharePositive.accepted_step P hp B pB hS ?_ below
  show TriplingFullHorizonResidual.test4 (B / 144) = true
  unfold TriplingFullHorizonResidual.test4
  rw [full, Bool.or_true]

#print axioms fullPair_min
#print axioms class_share
#print axioms share_of_classes
#print axioms share_min_class
#print axioms min_class_step

end CollatzConjecture.SparseShareUnion
