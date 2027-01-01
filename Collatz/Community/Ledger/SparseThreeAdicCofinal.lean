import Collatz.Community.Ledger.TriplingMersenneSupport
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

/-! # Every 3-adic class of `k` meets `S` cofinally

Part lean-5f6d5bfcabc3 (n-94853f104d). For every `j`, `a` and `N` there is `k ≥ N` with
`k ≡ a (mod 3^j)` and `S (10 + 144 k)`, where `S = TriplingMersenneSupport.S`, the paper sparse set.

Proof. Use ray 0 `⟨615, 576, 154, 144⟩` of `paperRequests` (source `615 + 576 t`, parent
`154 + 144 t`, so `k = t + 1`). Take `t₀ = (a % 3^j + 3^j - 1) % 3^j` and the source progression
`615 + 576 t₀ (mod 576 * 3^j)`. Its 2-adic valuation is at most 6. The source is `≡ 615 ≡ 39
(mod 64)`, whose forced slopes `1, 3, 9, 27, 27, 81, 243` dominate `2^i` for `i ≤ 6`. So the
landed `FullHorizonOccupancy.progression_iff` gives arbitrarily large live sources in the
progression. A live source survives its binary horizon, so its parent is in `S`.

So `S` cannot be thinned by any 3-adic condition on `k`. Restricting to `S` gains nothing
3-adically; only 2-adic (forced-prefix) information distinguishes `S`.
-/

namespace CollatzConjecture.SparseThreeAdicCofinal
open TriplingOneFamilySparseRequests (RequestRay drops sparse sparse_iff source parent)
open FullHorizonOccupancy (Live)

def ray0 : RequestRay := ⟨615, 576, 154, 144⟩

theorem ray0_mem : ray0 ∈ TriplingMersenneSupport.paperRequests :=
  List.mem_of_getElem? (show TriplingMersenneSupport.paperRequests[0]? = some ray0 from rfl)

theorem prefix_615 : ∀ i ≤ 6, 2^i ≤ shortcutSlope i 615 := by decide

/-- The 2-adic valuation of `576 * 3^j` is at most 6. -/
theorem val_le (j : ℕ) : (576 * 3^j).factorization 2 ≤ 6 := by
  have dvd : 2 ^ (576 * 3^j).factorization 2 ∣ 576 * 3^j := Nat.ordProj_dvd _ _
  by_contra big
  have h7 : 2^7 ∣ 576 * 3^j := (Nat.pow_dvd_pow 2 (by omega)).trans dvd
  have odd : Odd (3^j) := Odd.pow (by decide)
  obtain ⟨y, hy⟩ := odd
  obtain ⟨q, hq⟩ := h7
  rw [hy] at hq
  omega

theorem slopes (j t₀ : ℕ) :
    ∀ i ≤ (576 * 3^j).factorization 2, 2^i ≤ shortcutSlope i (615 + 576 * t₀) := by
  intro i hi
  have i6 : i ≤ 6 := hi.trans (val_le j)
  have e : 615 + 576 * t₀ ≡ 615 [MOD 2^i] := by
    have d : 2^i ∣ 576 := (Nat.pow_dvd_pow 2 i6).trans (by norm_num)
    obtain ⟨u, hu⟩ := d
    show (615 + 576 * t₀) % 2^i = 615 % 2^i
    rw [hu, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  rw [FullHorizonOccupancy.slope_eq_of_modEq e]
  exact prefix_615 i i6

/-- `drops` with zero target never fires. -/
theorem drops_zero : ∀ f x, drops 0 f x = false
  | 0, x => by simp [drops]
  | f+1, x => by simp [drops, drops_zero f]

theorem survive_size {n : ℕ} (h : drops n (n.log2+1) n = false) : drops n n.size n = false := by
  rcases Nat.eq_zero_or_pos n with z | pos
  · subst z; exact drops_zero _ _
  · have e : n.size = n.log2+1 :=
      Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le pos.ne'))
    rw [e]; exact h

theorem every_threeAdicClass_S_cofinal (j a N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ k % 3^j = a % 3^j ∧ TriplingMersenneSupport.S (10 + 144*k) := by
  obtain ⟨P, hP⟩ : ∃ P, P = 3^j := ⟨_, rfl⟩
  have Ppos : 0 < P := by rw [hP]; exact Nat.pow_pos (by decide)
  let a' := a % P
  let t₀ := (a' + P - 1) % P
  let M := 615 + 576 * t₀
  have qpos : 0 < 576 * P := by omega
  have cof := (FullHorizonOccupancy.progression_iff M (576 * P) qpos).mpr (hP ▸ slopes j t₀)
  obtain ⟨n, big, cong, live⟩ := cof (M + 576 * N)
  have le : M ≤ n := by omega
  obtain ⟨e, he⟩ := (Nat.modEq_iff_dvd' le).mp cong.symm
  -- n = 615 + 576 * (t₀ + P * e)
  let t := t₀ + P * e
  have hn : n = 615 + 576 * t := by
    show n = 615 + 576 * (t₀ + P * e)
    have : n - M = 576 * P * e := he
    rw [Nat.mul_add, ← Nat.mul_assoc]
    omega
  refine ⟨t + 1, ?_, ?_, ?_⟩
  · have : n ≤ 615 + 576 * t := hn.le
    nlinarith
  · have h1 : (t + 1) % P = (t₀ + 1) % P := by
      show (t₀ + P * e + 1) % P = (t₀ + 1) % P
      rw [show t₀ + P * e + 1 = t₀ + 1 + P * e by ring, Nat.add_mul_mod_self_left]
    have h2 : (t₀ + 1) % P = a % P := by
      show ((a % P + P - 1) % P + 1) % P = a % P
      rw [Nat.mod_add_mod, show a % P + P - 1 + 1 = a % P + P by omega, Nat.add_mod_right,
        Nat.mod_mod]
    rw [← hP]
    exact h1.trans h2
  · have npos : 0 < n := by omega
    have alive := (FullHorizonOccupancy.live_iff_drops npos).mp live
    have src : source ray0 t = n := by rw [hn]; rfl
    have par : parent ray0 t = 10 + 144 * (t + 1) := by
      show 154 + 144 * t = 10 + 144 * (t + 1)
      ring
    show sparse Nat.size TriplingMersenneSupport.paperRequests (10 + 144 * (t + 1)) = true
    refine sparse_iff.mpr ⟨ray0, ray0_mem, t, by decide, par, by omega, ?_⟩
    rw [src]
    exact survive_size alive

#print axioms val_le
#print axioms slopes
#print axioms every_threeAdicClass_S_cofinal
end CollatzConjecture.SparseThreeAdicCofinal
