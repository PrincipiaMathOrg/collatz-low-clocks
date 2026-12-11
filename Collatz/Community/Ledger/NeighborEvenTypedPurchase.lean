import Collatz.Community.Ledger.DeepTypedPurchase

namespace CollatzConjecture.NeighborEvenTypedPurchase
open TriplingAffineRoute TriplingTowerForkRoute TriplingNineStackedThree EvenCoverActualParent
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private cap_rank from Collatz.Community.Ledger.ThreeLow224RankWindow
open private bottom_data from Collatz.Community.Ledger.TriplingNineStackedThree
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def source (q : ℕ) := 12106 + 62208*q

def gates : List Form := [(14347,73728), (172171,884736)]

private def allowed (f : Form) := gates.contains f
private def left := TriplingProfile214.unpack 1000 0x12b2e49
private def right := TriplingProfile214.unpack 1000 0x32be81d0c8ec381dbd7
private def endpoint : Form := (96842,497664)

/-- Both words on this progression meet using only the two listed gates. -/
theorem cover {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (q : ℕ)
    (pay : ∀ f ∈ gates, P (value f q) ↔ P (9*value f q-1)) :
    P (source q) ↔ P (9*source q-1) := by
  have use_gate : ∀ f : Form, 0 < value f q → value f q % 9 = 1 → allowed f = true →
      (P (value f q) ↔ P (9*value f q-1)) := by
    intro f _ _ good
    exact pay f (List.contains_iff_mem.mp good)
  have low := walk_label (k:=q) inv use_gate left (6053,31104) endpoint (by decide +kernel)
  have high := walk_label (k:=q) inv use_gate right (122573,629856) endpoint (by decide +kernel)
  have eq : source q = 10 + 144*(84 + 432*q) := by unfold source; omega
  rw [eq]
  apply (TriplingProfile214.target_iff inv (84 + 432*q)).mpr
  convert low.trans high.symm using 2 <;> unfold value <;> omega

#print axioms cover

/-- Uniform budget multiplier, using the common upper bound for both row-303 gates. -/
def gain : ℕ := 100000000000000000

private theorem weight_margin : 15 * gain ≤ weight 5 := by decide +kernel

theorem gate_bounds (q : ℕ) {f : Form} (mem : f ∈ gates) :
    0 < value f q ∧ value f q % 144 = 91 ∧ value f q < 15 * source q := by
  simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h | h <;> subst f <;> unfold value source <;> dsimp <;> omega

theorem price (q : ℕ) : W (source q) = ExactEvenGatePrice.rate * source q := by
  have shape : source q = 10 + 288*(42+216*q) := by unfold source; omega
  rw [shape, ExactEvenGatePrice.price]

theorem fee (q : ℕ) {f : Form} (mem : f ∈ gates) :
    gain * W (value f q) < W (source q) := by
  obtain ⟨_,row,small⟩ := gate_bounds q mem
  have bot : Bottom (value f q) := Or.inr (Or.inl row)
  obtain ⟨free,_,low⟩ := bottom_data _ bot
  have cap := cap_rank 1 (value f q) (by decide)
  change W (value f q) ≤ 2097152000 * rank (value f q) at cap
  rw [rank, ite_eq_left free, low] at cap
  change W (value f q) ≤ 2097152000 * (1 * value f q) at cap
  rw [Nat.one_mul] at cap
  have size : gain * value f q < weight 5 * source q := calc
    gain * value f q < gain * (15 * source q) :=
      Nat.mul_lt_mul_of_pos_left small (by decide +kernel)
    _ = (15 * gain) * source q := by rw [← Nat.mul_assoc, Nat.mul_comm gain 15]
    _ ≤ weight 5 * source q := Nat.mul_le_mul_right _ weight_margin
  calc
    gain * W (value f q) ≤ gain * (2097152000 * value f q) := Nat.mul_le_mul_left _ cap
    _ = 2097152000 * (gain * value f q) := Nat.mul_left_comm _ _ _
    _ < 2097152000 * (weight 5 * source q) := Nat.mul_lt_mul_of_pos_left size (by decide)
    _ = W (source q) := by
      exact (Nat.mul_assoc 2097152000 (weight 5) (source q)).symm.trans (price q).symm

#print axioms gate_bounds
#print axioms fee

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {q B : ℕ}
    (fit : W (source q) ≤ gain * W B) (outer : TriplingAgreementBelowWith W P B) :
    P (source q) ↔ P (9 * source q - 1) := by
  apply cover inv q
  intro f mem
  obtain ⟨pos,row,_⟩ := gate_bounds q mem
  have unit := (bottom_data _ (Or.inr (Or.inl row))).2.1
  exact outer _ pos unit (Nat.lt_of_mul_lt_mul_left ((fee q mem).trans_le fit))

open Finset in
def frontier (B : ℕ) := (DeepTypedPurchase.frontier B).filter fun d =>
  ¬(d % 62208 = 12106 ∧ W d ≤ gain * W B)

open Finset in
theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9*n-1))) ↔
    (∀ B, Bottom B → TriplingAgreementBelowWith W P B → ∀ d ∈ frontier B, P d ↔ P (9*d-1)) := by
  constructor
  · intro all B bot outer d mem
    exact (DeepTypedPurchase.criterion inv).mp all B bot outer d (mem_filter.mp mem).1
  · intro all
    apply (DeepTypedPurchase.criterion inv).mpr
    intro B bot outer d mem
    by_cases fits : d % 62208 = 12106 ∧ W d ≤ gain * W B
    · let q := d / 62208
      have form : d = source q := by dsimp [source,q]; omega
      have ok : W (source q) ≤ gain * W B := form ▸ fits.2
      rw [form]
      exact pay inv ok outer
    · exact all B bot outer d (mem_filter.mpr ⟨mem,fits⟩)

#print axioms pay
#print axioms criterion
end CollatzConjecture.NeighborEvenTypedPurchase
