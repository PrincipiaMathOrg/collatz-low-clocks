import Collatz.Community.Ledger.HeightOneDenseOriginalBuyers
import Collatz.Community.Ledger.HeightOneBinaryDepthBudget
import Collatz.Community.Ledger.HeightOneScaleWindows

namespace CollatzConjecture.HeightOneOriginalWindowCount
open Finset FullHorizonOccupancy
open HeightOneDenseOriginalBuyers (Paid)
open HeightOneWalletBallot (gate)
open HeightOneBinaryDepthBudget (m gate_budget_of_le depth_budget_of_le)

private abbrev cap : ℕ := 9*2^2131

private theorem pass_larger {c C : ℕ} (le : c ≤ C) (n x : ℕ)
    (h : prefixPass (gate c) n x = true) : prefixPass (gate C) n x = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixPass, Bool.and_eq_true] at h ⊢
    refine ⟨ih h.1, ?_⟩
    let o := shortcutOddCount (n+1) x
    have test : 2^(n+1)*256^o < c*769^o := of_decide_eq_true h.2
    exact decide_eq_true (test.trans_le (Nat.mul_le_mul_right (769^o) le))

/-- A single finite horizon and the larger gate work for both price rules. -/
private theorem pay (n z : ℕ)
    (lo : prefixPass (gate cap) n (1+z) ≠ true)
    (hi : prefixPass (gate cap) n (8+9*z) ≠ true) : Paid z := by
  have esc {F : ℕ} (small : F ≤ cap) (large : 9*F ≤ cap) :
      ¬ HeightOnePermanentBallot.surviving F (1+z) := by
    rintro (h | h)
    · exact lo (pass_larger small n _ (h n))
    · have hu := pass_larger large n _ (h n)
      rw [show 9*(1+z)-1=8+9*z by omega] at hu
      exact hi hu
  have three := esc (F := 2^2131) (Nat.le_mul_of_pos_left _ (by decide : 0 < 9)) (le_refl _)
  have sparse := esc (F := 196609) (by decide +kernel) (by decide +kernel)
  exact ⟨fun _ inv valid below => HeightOnePermanentOriginalBuyers.three_original inv valid below three,
    fun _ inv below => HeightOnePermanentOriginalBuyers.sparse_original inv (by omega) below sparse⟩

private def passing (a d u M : ℕ) : Finset ℕ :=
  (range (2^(5*M))).filter (fun t => prefixPass (gate cap) (5*M) (a+2^d*u*t) = true)

private theorem one {a d u M : ℕ} (odd : Odd u) (large : 10000 ≤ M) (wide : d ≤ 5*M) :
    (3^(3*M)*2^(2*M))*(passing a d u M).card ≤ 2^d*5^(5*M) :=
  HeightOneAffineBallot.weighted_affine_bound (C := cap) (m := M) (e := d) (a := a) (u := u)
    (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by omega) (gate_budget_of_le large) wide odd

/-- For every translate and odd cofactor of a prescribed stride, at most 2⁻ᵏ
of any sufficiently long interval can fail the two actual original-price comparisons. -/
theorem uniform {a d u k N : ℕ} (odd : Odd u) (long : 2^(5*m (d+k)) ≤ N)
    (bad : Finset ℕ) (fails : ∀ t ∈ bad, t < N ∧ ¬ Paid (a+2^d*u*t)) :
    2^k*bad.card ≤ N := by
  obtain ⟨M,fits,NM,MN⟩ := HeightOneScaleWindows.window (m (d+k)) N long
  have large : 10000 ≤ M := by unfold m at fits; omega
  have wide : d ≤ 5*M := by unfold m at fits; omega
  let D := 3^(3*M)*2^(2*M)
  let K := 5^(5*M)
  let L := passing (1+a) d u M
  let U := passing (8+9*a) d (9*u) M
  have sub : bad ⊆ L ∪ U := by
    intro t ht
    obtain ⟨bound,no⟩ := fails t ht
    have hr := mem_range.mpr (bound.trans_le NM)
    by_contra miss
    apply no
    apply pay (5*M)
    · intro passed
      apply miss
      exact mem_union_left _ (mem_filter.mpr ⟨hr, by simpa only [Nat.add_assoc] using passed⟩)
    · intro passed
      apply miss
      have eq : 8+9*(a+2^d*u*t) = (8+9*a)+2^d*(9*u)*t := by ring
      rw [eq] at passed
      exact mem_union_right _ (mem_filter.mpr ⟨hr,passed⟩)
  have lo : D*L.card ≤ 2^d*K := one odd large wide
  have ou : Odd (9*u) := (show Odd (9:ℕ) from ⟨4,rfl⟩).mul odd
  have hi : D*U.card ≤ 2^d*K := one ou large wide
  have raw : D*bad.card ≤ 2*(2^d*K) := calc
    _ ≤ D*(L.card+U.card) := Nat.mul_le_mul_left D ((card_le_card sub).trans (card_union_le ..))
    _ = D*L.card+D*U.card := Nat.mul_add _ _ _
    _ ≤ 2^d*K+2^d*K := Nat.add_le_add lo hi
    _ = _ := (two_mul _).symm
  have budget := depth_budget_of_le fits
  have c : (32:ℕ)*2 ≤ 2^1377*37778931862957157515264 := by decide +kernel
  have bound : D * (32*(2^k*bad.card)) ≤ D * (32*N) := calc
    _ = (32*2^k)*(D*bad.card) := by ac_rfl
    _ ≤ (32*2^k)*(2*(2^d*K)) := Nat.mul_le_mul_left _ raw
    _ = (32*2)*(2^(d+k)*K) := by rw [pow_add]; ac_rfl
    _ ≤ (2^1377*37778931862957157515264)*(2^(d+k)*K) := Nat.mul_le_mul_right _ c
    _ = ((2^1377*37778931862957157515264)*2^(d+k))*K := (Nat.mul_assoc _ _ _).symm
    _ ≤ D*2^(5*M) := budget
    _ ≤ _ := Nat.mul_le_mul_left _ MN
  have pos : 0 < D := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left bound pos) (by decide)

#print axioms uniform
end CollatzConjecture.HeightOneOriginalWindowCount
