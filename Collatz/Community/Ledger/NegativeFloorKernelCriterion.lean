import Collatz.Community.Ledger.NegativeFloorBinarySection
import Collatz.Community.Ledger.KernelDepthIdentity
import Collatz.Community.Ledger.TriplingFixedNegativeJumpGrid
import Mathlib.Data.Nat.Factorization.Basic

/-! # Recovering a binary kernel from one section of an invariant predicate

At grade `G`, the normalized negative floor lets us reconstruct every odd input
from the binary section with `G` trailing ones and `L` further zeros. The delay
`L` is arbitrary. A selector depending on a residue modulo `3^G` suffices.
Kernel finiteness is therefore equivalent to one depth identity on this section.
The identity itself and the supply of the fixed-grade jumps are open hypotheses.
-/

namespace CollatzConjecture.NegativeFloorKernelCriterion

open KernelSectionTransport NegativeFloorBinarySection
open private B same_trit halves from Collatz.Community.Ledger.TriplingBareNegativeOne48

private theorem clock_exists (G L r : ℕ) :
    ∃ k : ℕ, L ≤ k ∧ 3^G ∣ 2^k * (3*r+2) + 1 := by
  let x := 4^L * (3*r+2)
  let q := 3^(1+G)
  have hq : q = 3 * 3^G := by dsimp [q]; rw [pow_add]; simp
  have qpos : 0 < q := by dsimp [q]; positivity
  have hx : x % 3 = 2 := by simp [x, Nat.mul_mod, Nat.pow_mod]
  obtain ⟨i, b, h⟩ := same_trit G x (q-1) (by omega) (by omega)
  refine ⟨62*i+2*L, by omega, ?_⟩
  have scale : 2^(62*i+2*L) * (3*r+2) = B^i * x := by
    dsimp [B, x]
    rw [pow_add, pow_mul, pow_mul]
    exact Nat.mul_assoc _ _ _
  rw [scale, h]
  change 3^G ∣ q-1+q*b+1
  have eqn : q-1+q*b+1 = q*(b+1) := by rw [Nat.mul_add_one]; omega
  exact eqn ▸ dvd_mul_of_dvd_left (hq ▸ dvd_mul_left _ _) _

private theorem odd_step (n : ℕ) : shortcutStep (2*n+1) = 3*n+2 := by
  simp [shortcutStep]
  omega

/-- Each odd input has the label of a selected column entry. -/
theorem odd_reconstruction {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) {G : ℕ} (floor : Floor P G) (L : ℕ) :
    ∃ shift : Fin (3^G) → ℕ, ∀ n : ℕ,
      P (2*n+1) ↔ column P G L (2^(shift ⟨n % 3^G, Nat.mod_lt _ (by positivity)⟩) * (3*n+2)) := by
  classical
  choose k hk hd using fun r : Fin (3^G) => clock_exists G L r.val
  refine ⟨fun r => k r - L, ?_⟩
  intro n
  let r : Fin (3^G) := ⟨n % 3^G, Nat.mod_lt _ (by positivity)⟩
  have residue : r.val ≡ n [MOD 3^G] := Nat.mod_modEq _ _
  have transport := ((((residue.mul_left 3).add_right 2).mul_left (2^(k r))).add_right 1)
  have div : 3^G ∣ 2^(k r) * (3*n+2) + 1 :=
    Nat.modEq_zero_iff_dvd.mp (transport.symm.trans (Nat.modEq_zero_iff_dvd.mpr (hd r)))
  exact ((hp _ (by omega)).trans (Iff.of_eq (congrArg P (odd_step n)))).trans
    (section_relay hp floor (by omega) (hk r) div)

/-- Every label realized at a positive integer recurs arbitrarily far out in the column. -/
theorem cofinal_column {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) {G : ℕ} (floor : Floor P G)
    (L n : ℕ) (hn : 0 < n) (bound : ℕ) :
    ∃ j : ℕ, bound ≤ j ∧ (P n ↔ column P G L j) := by
  obtain ⟨d, _, ⟨t, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have inv : ∀ x, P x ↔ P (shortcutStep x) := fun x => by
    rcases Nat.eq_zero_or_pos x with h | h
    · simp [h, shortcutStep]
    · exact hp x h
  obtain ⟨k, hk, hd⟩ := clock_exists G (L + bound) t
  refine ⟨2^(k-L) * (3*t+2), ?_, ?_⟩
  · have h₁ : bound ≤ 2^(k-L) := (by omega : bound ≤ k-L).trans (k-L).lt_two_pow_self.le
    exact h₁.trans (Nat.le_mul_of_pos_right _ (by omega))
  exact (halves inv d _).trans (((hp _ (by omega)).trans (Iff.of_eq (congrArg P (odd_step t)))).trans
    (section_relay hp floor (by omega) (by omega) hd))

theorem positive_constant_iff_column_tail {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) {G : ℕ} (floor : Floor P G)
    (L : ℕ) (label : Prop) :
    (∀ n : ℕ, 0 < n → (P n ↔ label)) ↔
      ∃ cutoff : ℕ, ∀ j : ℕ, cutoff ≤ j → (column P G L j ↔ label) := by
  constructor
  · intro h
    refine ⟨1, fun j hj => h _ ?_⟩
    have := Nat.mul_pos (Nat.two_pow_pos (G+L)) (show 0 < j by omega)
    omega
  rintro ⟨cutoff, h⟩ n hn
  obtain ⟨j, hj, equal⟩ := cofinal_column hp floor L n hn cutoff
  exact equal.trans (h j hj)

theorem binFinite_iff_column {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) {G : ℕ} (floor : Floor P G) (L : ℕ) :
    BinFinite P ↔ BinFinite (column P G L) := by
  constructor
  · intro h
    apply h.section
    have hpow : 2^G ≤ 2^(G+L) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos := Nat.two_pow_pos G
    omega
  intro ha
  obtain ⟨shift, hshift⟩ := odd_reconstruction hp floor L
  let a (r : Fin (3^G)) := 2^(shift r) * 3
  let b (r : Fin (3^G)) := 2^(shift r) * 2
  apply BinFinite.of_even_odd (ha.piecewiseAffine (by positivity) a b)
  · intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact propext (by simpa [shortcutStep, Nat.even_iff] using hp (2*n) (by omega))
  intro n
  apply propext
  simpa only [a, b, Nat.mul_add, Nat.mul_assoc] using hshift n

/-- Each row at depth `m+1` is equal, at every index, to one row through depth `m`. -/
def DepthIdentity (a : ℕ → Prop) : Prop :=
  ∃ m : ℕ, ∀ r : ℕ, r < 2^(m+1) →
    ∃ e : ℕ, e ≤ m ∧ ∃ s : ℕ, s < 2^e ∧
      ∀ n : ℕ, a (2^(m+1)*n+r) = a (2^e*n+s)

/-- The remaining universal sequence identity under the normalized negative floor. -/
theorem binFinite_iff_single_column_identity {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) {G : ℕ} (floor : Floor P G) (L : ℕ) :
    BinFinite P ↔ DepthIdentity (column P G L) :=
  (binFinite_iff_column hp floor L).trans (KernelDepthIdentity.binFinite_iff_depthIdentity _)

/-- The same criterion using precisely the fixed-grade hard-half jump of the landed calibration. -/
theorem fixed_jump_kernel_iff {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) (G : ℕ) (hG : 1 ≤ G)
    (jump : ∀ w : ℕ, 0 < w → Odd w → (3^G*w) % 4 = 1 →
      (P (3^G*w-1) ↔ P (3^(G+1)*w-1))) (L : ℕ) :
    BinFinite P ↔ DepthIdentity (column P G L) :=
  binFinite_iff_single_column_identity hp
    ((TriplingFixedNegativeJumpGrid.deep_jump_iff_negative_floor hp G hG).mp jump) L

end CollatzConjecture.NegativeFloorKernelCriterion

#print axioms CollatzConjecture.NegativeFloorKernelCriterion.fixed_jump_kernel_iff
#print axioms CollatzConjecture.NegativeFloorKernelCriterion.cofinal_column
