import Collatz.Community.Ledger.Row314CommonRank

namespace CollatzConjecture.Row314RetainedTariff

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314CommonRank (parent Guard Below)

section
variable (marked : ℕ → Prop) [DecidablePred marked]

def fee (oldFee : ℕ → ℕ) (K b : ℕ) : ℕ :=
  if marked b then oldFee b else K*oldFee b

noncomputable abbrev weight (L : ℕ) (oldFee : ℕ → ℕ) (C K : ℕ) :=
  ThreeRow314Price.weight L (fee marked oldFee K) (K*C)

abbrev Admissible : Prop := ∀ b, marked b → Live b ∧ b % 288 = 82

abbrev BuyMarked (D : ℕ) (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ c, marked c → c ≤ D*b → Q P c

variable {marked}

theorem at_marked {L C K b : ℕ} {oldFee : ℕ → ℕ}
    (eligible : Admissible marked) (hit : marked b) :
    weight marked L oldFee C K b = ThreeRow314Price.weight L oldFee C b := by
  obtain ⟨live,row⟩ := eligible b hit
  rw [weight, ThreeRow314Price.at_open314 live row, ThreeRow314Price.at_open314 live row]
  simp [fee,hit]

theorem at_unmarked {L C K b : ℕ} {oldFee : ℕ → ℕ} (off : ¬marked b) :
    weight marked L oldFee C K b = K*ThreeRow314Price.weight L oldFee C b := by
  classical
  by_cases live : Live b
  · rw [weight, ThreeRow314Price.weight, ThreeRow314Price.weight,
      ThreeRow224Price.at_live live, ThreeRow224Price.at_live live]
    unfold ThreeRow314Price.coefficient
    by_cases row : b % 288 = 82
    · simp only [ite_eq_left row, fee, ite_eq_right off, Nat.mul_assoc]
    · simp only [ite_eq_right row, Nat.mul_assoc]
  · simp only [weight, ThreeRow314Price.weight, ThreeRow224Price.W, ite_eq_right live, Nat.mul_assoc]

theorem marked_lt_iff {L C K a b : ℕ} {oldFee : ℕ → ℕ}
    (eligible : Admissible marked) (ha : marked a) (hb : marked b) :
    weight marked L oldFee C K a < weight marked L oldFee C K b ↔
    ThreeRow314Price.weight L oldFee C a < ThreeRow314Price.weight L oldFee C b := by
  rw [at_marked eligible ha, at_marked eligible hb]

theorem weight_le {L C K : ℕ} {oldFee : ℕ → ℕ}
    (eligible : Admissible marked) (pos : 0 < K) (b : ℕ) :
    weight marked L oldFee C K b ≤ K*ThreeRow314Price.weight L oldFee C b := by
  by_cases hit : marked b
  · rw [at_marked eligible hit]
    exact Nat.le_mul_of_pos_left _ pos
  · exact (at_unmarked hit).le

theorem old_below {P : ℕ → Prop} {L C K b : ℕ} {oldFee : ℕ → ℕ}
    (eligible : Admissible marked) (pos : 0 < K) (off : ¬marked b)
    (below : Below (weight marked L oldFee C K) P b) :
    Below (ThreeRow314Price.weight L oldFee C) P b := by
  intro c cp unit lt
  apply below c cp unit
  calc
    weight marked L oldFee C K c ≤ K*ThreeRow314Price.weight L oldFee C c :=
      weight_le eligible pos c
    _ < K*ThreeRow314Price.weight L oldFee C b := Nat.mul_lt_mul_of_pos_left lt pos
    _ = weight marked L oldFee C K b := (at_unmarked off).symm

theorem below_marked {P : ℕ → Prop} {L C K b : ℕ} {oldFee : ℕ → ℕ}
    (eligible : Admissible marked) (hit : marked b)
    (below : Below (weight marked L oldFee C K) P b) :
    ∀ c, marked c → 0 < c → c % 9 = 1 →
      ThreeRow314Price.weight L oldFee C c < ThreeRow314Price.weight L oldFee C b → Q P c := by
  intro c mark cp unit lt
  exact below c cp unit ((marked_lt_iff eligible mark hit).mpr lt)

theorem buy_marked {P : ℕ → Prop} {L C K D h : ℕ} {oldFee : ℕ → ℕ}
    (eligible : Admissible marked) (margin : C*D < K)
    (bound : ∀ c, oldFee c ≤ C) (guard : Guard h) (off : ¬marked (parent h))
    (positiveFee : 0 < oldFee (parent h))
    (below : Below (weight marked L oldFee C K) P (parent h)) :
    BuyMarked marked D P (parent h) := by
  intro c mark size
  obtain ⟨clive,crow⟩ := eligible c mark
  have cp : 0 < c := by omega
  have unit : c % 9 = 1 := by omega
  have hp : 0 < parent h := by unfold parent; omega
  have row : parent h % 288 = 82 := by unfold parent; omega
  have hlive : Live (parent h) := ⟨Or.inr (Or.inr ⟨h,rfl,guard⟩), Or.inr row⟩
  apply below c cp unit
  rw [at_marked eligible mark, at_unmarked off,
    ThreeRow314Price.at_open314 clive crow, ThreeRow314Price.at_open314 hlive row]
  calc
    oldFee c*c ≤ C*c := Nat.mul_le_mul_right _ (bound c)
    _ ≤ C*(D*parent h) := Nat.mul_le_mul_left _ size
    _ < K*parent h := by rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right margin hp
    _ ≤ K*(oldFee (parent h)*parent h) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ positiveFee)

theorem fee_bound {C K : ℕ} {oldFee : ℕ → ℕ}
    (pos : 0 < K) (bound : ∀ c, oldFee c ≤ C) (b : ℕ) :
    fee marked oldFee K b ≤ K*C := by
  unfold fee
  split
  · exact Nat.le_trans (bound b) (Nat.le_mul_of_pos_left _ pos)
  · exact Nat.mul_le_mul_left _ (bound b)

/-- Previously settled unmarked callbacks keep their old budget. Only
the elected unmarked residual consumes the marked-gate allowance. -/
theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L C K D : ℕ} {oldFee : ℕ → ℕ} {remaining : ℕ → Prop}
    (lp : 0 < L) (cp : 0 < C) (kp : 0 < K) (margin : C*D < K)
    (bound : ∀ c, oldFee c ≤ C) (positiveFee : ∀ h, Guard h → 0 < oldFee (parent h))
    (admissible : Admissible marked) (elected : ∀ h, marked (parent h) → remaining h)
    (settled224 : ∀ k, Below (Row224FourHeights.weight L) P (244+288*k) → Q P (244+288*k))
    (oldPaid : ∀ h, Guard h → ¬remaining h →
      Below (ThreeRow314Price.weight L oldFee C) P (parent h) → Q P (parent h))
    (expensive : ∀ h, Guard h → remaining h → ¬marked (parent h) →
      Below (weight marked L oldFee C K) P (parent h) →
      BuyMarked marked D P (parent h) → Q P (parent h)) :
    (∀ n, 0 < n → n % 9 = 1 → Q P n) ↔
    ∀ h, Guard h → marked (parent h) →
      Below (weight marked L oldFee C K) P (parent h) → Q P (parent h) := by
  classical
  constructor
  · intro all h _ _ _
    exact all _ (by unfold parent; omega) (by unfold parent; omega)
  intro markedStep
  apply (ThreeRow314Price.criterion inv lp (Nat.mul_pos kp cp) (fee_bound (marked := marked) kp bound) settled224).mpr
  intro h guard below
  by_cases hit : marked (parent h)
  · exact markedStep h guard hit below
  by_cases need : remaining h
  · exact expensive h guard need hit below
      (buy_marked admissible margin bound guard hit (positiveFee h guard) below)
  · exact oldPaid h guard need (old_below admissible kp (fun m => need (elected h m)) below)

end

#print axioms at_marked
#print axioms marked_lt_iff
#print axioms buy_marked
#print axioms criterion
end CollatzConjecture.Row314RetainedTariff
