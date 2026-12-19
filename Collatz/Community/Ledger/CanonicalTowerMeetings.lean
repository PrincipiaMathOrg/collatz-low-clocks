import Collatz.Community.Ledger.TowerClockPlacement
import Collatz.Community.Ledger.TowerClockChart
import Collatz.Community.Ledger.OrdinaryAffineMeetingClocks

/-!
# Intrinsically unbounded ordinary meetings on canonical tower comparisons

For each sufficiently large physical parent B, one grade and one clock
both grow with its bit length. At least 2^k distinct odd ternary-unit
cofactors fit the common physical price band. The adjacent and gap-two
tower pairs first meet at (k+21,k+21), uniquely even among all pairs
having no larger total clock. Every state through that meeting stays
strictly above B on all three arms.
-/
namespace CollatzConjecture.CanonicalTowerMeetings

open Function
open TowerClockPlacement (Placed)
open TowerClockChart (Both Certificate)

/-- Uniqueness of the first meeting among independent clock pairs
whose sum is no larger than the displayed synchronous receipt. -/
def SumOptimal (c K J : ℕ) := ∀ i j, i+j ≤ 2*J →
    (shortcutStep^[i] (c-1)=shortcutStep^[j] (K*c-1) ↔ i=J ∧ j=J)

private theorem optimal {g n w v : ℕ} (h : Certificate g n w v)
    (large : 3^(2*(n+21)) ≤ 3^g*w) :
    SumOptimal (3^g*w) 3 (n+21) ∧ SumOptimal (3^g*w) 9 (n+21) := by
  constructor
  · intro i j lim
    exact OrdinaryAffineMeetingClocks.tower_sum_optimal (by decide) large
      (h.meeting.adjacent.lower.trans h.meeting.adjacent.upper.symm) h.meeting.adjacent.earlier lim
  · intro i j lim
    exact OrdinaryAffineMeetingClocks.tower_sum_optimal (by decide) large
      (h.meeting.gap.lower.trans h.meeting.gap.upper.symm) h.meeting.gap.earlier lim

/-- Every grade and every specified clock can be realized above an
arbitrary threshold, independently of every prescribed ternary residue
of the cofactor. For an odd ternary-unit tower take a=1, H≥1. -/
theorem every_grade (g n H a threshold : ℕ) :
    ∃ w v, threshold < w ∧ w ≡ a [MOD 3^H] ∧ Certificate g n w v ∧
      SumOptimal (3^g*w) 3 (n+21) ∧ SumOptimal (3^g*w) 9 (n+21) := by
  obtain ⟨w,v,high,res,_,cert⟩ := TowerClockChart.cofinal_at g n H a (max threshold (3^(2*(n+21))))
  have grow : w ≤ 3^g*w := Nat.le_mul_of_pos_left _ (by positivity)
  have threshold' := (le_max_left threshold (3^(2*(n+21)))).trans_lt high
  have bound := ((le_max_right threshold (3^(2*(n+21)))).trans high.le).trans grow
  exact ⟨w,v,threshold',res,cert,optimal cert bound⟩

set_option maxHeartbeats 800000 in
private theorem sum_room {B k r w : ℕ} (loc : Placed B k k r w)
    (large : 2^(3*k+72) ≤ B) : 3^(2*(k+21)) ≤ 3^(k+2)*w := by
  have cap : 3^(k+40) ≤ 2^(2*k+64) := by
    rw [pow_add (3:ℕ) k 40,pow_add (2:ℕ) (2*k) 64,pow_mul (2:ℕ) 2 k]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : (3:ℕ)≤2^2) k)
      (by decide +kernel : (3:ℕ)^40≤2^64)
  have eq : 8*(2^k*2^(2*k+64))=2^(3*k+67) := by
    rw [show 3*k+67=3+(k+(2*k+64)) by omega,pow_add (2:ℕ) 3,pow_add (2:ℕ) k (2*k+64)]
    rfl
  have enough : 8*(2^k*2^(2*k+64)) ≤ B := by
    rw [eq]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3*k+67 ≤ 3*k+72)).trans large
  have gap := enough.trans_lt loc.above
  have lo : 2^(2*k+64) < w := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left gap)
  rw [show 2*(k+21)=(k+2)+(k+40) by omega,pow_add (3:ℕ) (k+2) (k+40)]
  exact Nat.mul_le_mul_left _ (cap.trans lo.le)

structure Paid (B k w : ℕ) : Prop where
  location : Placed B k k (TowerClockChart.residue (k+2) k) w
  odd : Odd w
  crest : (3^(k+2)*w)%8=5
  meeting : ∃ z, Both (3^(k+2)*w) (k+21) z
  clock3 : SumOptimal (3^(k+2)*w) 3 (k+21)
  clock9 : SumOptimal (3^(k+2)*w) 9 (k+21)
  floor : ∀ i ≤ k+21,
    B < shortcutStep^[i] (3^(k+2)*w-1) ∧
    B < shortcutStep^[i] (3*(3^(k+2)*w)-1) ∧
    B < shortcutStep^[i] (9*(3^(k+2)*w)-1)

/-- Each member of the dyadic class in the actual active price band
has the exact clocks and avoids all forward visits at or below B. -/
theorem paid {B k w : ℕ} (deep : 64 ≤ k) (large : 2^(3*k+72) ≤ B)
    (loc : Placed B k k (TowerClockChart.residue (k+2) k) w) : Paid B k w := by
  obtain ⟨v,cert⟩ := TowerClockChart.of_residue loc.dyadic
  obtain ⟨lower,upper⟩ := optimal cert (sum_room loc large)
  refine ⟨loc,cert.odd,cert.crest,⟨_,cert.meeting⟩,lower,upper,?_⟩
  intro i lim
  have high := TowerClockPlacement.floor_room loc deep
  obtain ⟨a,b,d⟩ := TowerClockChart.direct_floor cert.positive cert.equation i lim
  exact ⟨Nat.lt_of_mul_lt_mul_left (high.trans_le a),Nat.lt_of_mul_lt_mul_left (high.trans_le b),
    Nat.lt_of_mul_lt_mul_left (high.trans_le d)⟩

/-- There are at least 2^k distinct paid canonical tower comparisons
at exactly this physical parent, with no full-rank or convergence premise. -/
theorem many_towers {B k : ℕ} (deep : 64 ≤ k) (room : 2^(3*k+72) ≤ B) :
    ∃ f : ℕ→ℕ, StrictMono f ∧ ∀ i < 2^k, Paid B k (f i) := by
  have cap : 2^(3*k+60) ≤ B := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3*k+60 ≤ 3*k+72)).trans room
  obtain ⟨f,inc,located⟩ := TowerClockPlacement.diagonal B k (TowerClockChart.residue (k+2) k) cap
  exact ⟨f,inc,fun i hi => paid deep room (located i hi)⟩

/-- The grade k and optimal independent clocks rise at every original
physical cutoff, even if the cutoff itself obeys other sparse tests. -/
theorem moving {B : ℕ} (large : 264 ≤ B.log2) : let k:=(B.log2-72)/3
    ∃ f : ℕ→ℕ, StrictMono f ∧ ∀ i < 2^k, Paid B k (f i) := by
  dsimp only
  have nz : B≠0 := by rintro rfl;exact (by decide : ¬264 ≤ (0:ℕ).log2) large
  exact many_towers (by omega) ((Nat.le_log2 nz).mp (by omega))

#print axioms every_grade
#print axioms many_towers
#print axioms moving
end CollatzConjecture.CanonicalTowerMeetings
