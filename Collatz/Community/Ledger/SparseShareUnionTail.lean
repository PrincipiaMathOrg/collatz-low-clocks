import Collatz.Community.Ledger.SparseShareUnion

/-! # The share of `S` outside `Residual4` at the shortest tail: constant `18822 * 2^181`

Follow-up to `SparseShareUnion` (worker wshr, hold-free). `SparseShareUnion.share_min_class` used
`SparseShareOdd.sparse_share_odd_explicit`, whose tail is `k = 2 (b + 2)`. The underlying
`SparseShareOdd.sparse_share_odd` takes any `k` with `2^(k + b + 1) ≤ 3^k`; at `b = 62` the least
is `k = 108`, depth `D = 180`. The class is unchanged: `512 k + 35 = 0 (mod 3^37)`.

`share_min_class_tail`: for every `X ≥ 2^180`,
`#{c ≤ X : S c} ≤ 18822 * 2^181 * #{c ≤ X : S c, test4 (c / 144) = true}`.

Bounded-clock certificate on one congruence class; lower bound only. For any family of disjoint
classes `k (mod 3^e)`, `e ≥ 37`, the sum of these bounds stays below `2^-136`. -/

namespace CollatzConjecture.SparseShareUnionTail

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport

/-- The share of one class `k = r (mod N)` on which `fullPair` holds from a size threshold `T`,
with the constant of `SparseShareOdd.sparse_share_odd` at any admissible tail `k` and the residue of
`c / 144` kept in the counted set, so that classes can be added. `M = 9 N` is odd, `M ≤ 2^b`. -/
theorem class_share_tail (M b k D N r T : ℕ) (hM : Odd M) (hb : M ≤ 2 ^ b) (hMN : M = 9 * N)
    (hco : Nat.Coprime N 64) (hr : r < N) (hNbig : ∀ c, M ≤ c → T ≤ c.log2)
    (hfull : ∀ k, k ≡ r [MOD N] → T ≤ (10 + 144 * k).log2 →
      TriplingFullHorizonResidual.fullPair k = true)
    (hgrow : 2 ^ (k + (b + 1)) ≤ 3 ^ k) (hD : D = k + b + 10)
    (X : ℕ) (hX : 51208120046 ≤ X) (hXD : 2 ^ D ≤ X) :
    ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true)).card ≤
      18822 * (2 * 2 ^ D) * ((Finset.Icc 1 X).filter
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
  have h := SparseShareOdd.sparse_share_odd M b k D a0 hM h9 hb ha ha9 hlt hgrow hD X hX hXD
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
`rs.card / (18822 * 2^(D+1))` of the sparse parents up to `X`, `D = k + b + 10`. -/
theorem share_of_classes_tail (M b k D N T : ℕ) (rs : Finset ℕ) (hM : Odd M) (hb : M ≤ 2 ^ b)
    (hMN : M = 9 * N) (hco : Nat.Coprime N 64) (hrs : ∀ r ∈ rs, r < N)
    (hNbig : ∀ c, M ≤ c → T ≤ c.log2)
    (hfull : ∀ r ∈ rs, ∀ k, k ≡ r [MOD N] → T ≤ (10 + 144 * k).log2 →
      TriplingFullHorizonResidual.fullPair k = true)
    (hgrow : 2 ^ (k + (b + 1)) ≤ 3 ^ k) (hD : D = k + b + 10)
    (X : ℕ) (hX : 51208120046 ≤ X) (hXD : 2 ^ D ≤ X) :
    rs.card * ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true)).card ≤
      18822 * (2 * 2 ^ D) * ((Finset.Icc 1 X).filter
        (fun c => sparse Nat.size paperRequests c = true ∧
          TriplingFullHorizonResidual.test4 (c / 144) = true)).card := by
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ, A = (Finset.Icc 1 X).filter
      (fun c => sparse Nat.size paperRequests c = true ∧
        TriplingFullHorizonResidual.test4 (c / 144) = true) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n =
      ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true)).card := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 18822 * (2 * 2 ^ D) := ⟨_, rfl⟩
  rw [← hA, ← hn, ← hC]
  have hfib : ∀ r ∈ rs, n ≤ C * ((A.filter (fun c => (c / 144) % N ∈ rs)).filter
      (fun c => (c / 144) % N = r)).card := by
    intro r hr
    have h := class_share_tail M b k D N r T hM hb hMN hco (hrs r hr) hNbig (hfull r hr) hgrow hD X hX hXD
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

theorem tail_grow : (2 : ℕ) ^ (108 + (62 + 1)) ≤ 3 ^ 108 := by norm_num

/-- **Share of `S` outside `Residual4` with the constant `18822 * 2^181`.** For every
`X ≥ 2^180`, the sparse parents `c ≤ X` number at most `18822 * 2^181` times the sparse parents
`c ≤ X` accepted by `test4`. Same class as `SparseShareUnion.share_min_class`, with the shortest
tail `k = 108` that `SparseShareOdd.sparse_share_odd` admits at `b = 62`. -/
theorem share_min_class_tail (X : ℕ) (hX : 2 ^ 180 ≤ X) :
    ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true)).card ≤
      18822 * 2 ^ 181 * ((Finset.Icc 1 X).filter
        (fun c => sparse Nat.size paperRequests c = true ∧
          TriplingFullHorizonResidual.test4 (c / 144) = true)).card := by
  have hNbig : ∀ c, 3 ^ 39 ≤ c → 43 ≤ c.log2 := by
    intro c hc
    have hpos : 0 < c := lt_of_lt_of_le (by positivity) hc
    exact (Nat.le_log2 hpos.ne').2 (SparseShareUnion.two_pow_le.trans hc)
  have h := share_of_classes_tail (3 ^ 39) 62 108 180 (3 ^ 37) 43 {SparseShareUnion.r0}
    ((show Odd (3 : ℕ) by decide).pow) SparseShareUnion.three_pow_le (by norm_num)
    (Nat.Coprime.pow_left 37 (by decide))
    (fun r hr => by rw [Finset.mem_singleton.1 hr]; exact SparseShareUnion.r0_lt) hNbig
    (fun r hr k hk big => by
      rw [Finset.mem_singleton.1 hr] at hk
      exact SparseShareUnion.fullPair_min k hk big)
    tail_grow (by norm_num) X (le_trans (by norm_num) hX) hX
  rw [Finset.card_singleton, Nat.one_mul] at h
  have e : (18822 : ℕ) * (2 * 2 ^ 180) = 18822 * 2 ^ 181 := by norm_num
  rw [e] at h
  exact h

#print axioms class_share_tail
#print axioms share_of_classes_tail
#print axioms share_min_class_tail

end CollatzConjecture.SparseShareUnionTail
