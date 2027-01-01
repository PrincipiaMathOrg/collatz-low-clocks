import Collatz.Community.Ledger.Row314RebookedFootprints

namespace CollatzConjecture.Row314GradedTransport
open ThreeRow224Price (Live)
open Row314CommonRank (Paid parent)
open Row314StratifiedPrice (Floor Middle Keep gradeCharge highCharge)
set_option exponentiation.threshold 2048

def gain : ℕ := 2^538
theorem gain_pos : 0<gain := by decide
theorem scale_eq : gain*gradeCharge=highCharge := by decide

theorem keep_mono {A X Y : ℕ → Prop} (sub : ∀ b, Y b → X b) {b : ℕ} (hit : Keep A Y b) : Keep A X b := by
  have base {c : ℕ} (h : Row314JointPrice.Base (Row314StratifiedPrice.Extra A Y) c) :
      Row314JointPrice.Base (Row314StratifiedPrice.Extra A X) c := by
    rcases h with foot|floor|graded
    · exact Or.inl foot
    · exact Or.inr (Or.inl floor)
    · exact Or.inr (Or.inr (sub _ graded))
  rcases hit with first|second|⟨t,eq,h⟩
  · exact Or.inl (base first)
  · exact Or.inr (Or.inl second)
  · exact Or.inr (Or.inr ⟨t,eq,base h⟩)

private theorem keeps_floor {A X : ℕ → Prop} {b : ℕ} (hit : Floor A b) : Keep A X b := by
  rcases hit with h|h|⟨t,eq,a⟩
  · exact Row314JointPrice.keep_of_extra (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨t,eq,Or.inr (Or.inl a)⟩)

private theorem keeps_middle {A X : ℕ → Prop} {b : ℕ} (hit : Middle b) : Keep A X b := by
  rcases hit with h|⟨t,eq,h⟩
  · exact Row314JointPrice.keep_of_foot h
  · exact Or.inr (Or.inr ⟨t,eq,Or.inl h⟩)

theorem price_dichotomy {A X Y : ℕ → Prop} (G : ℕ → ℕ) (sub : ∀ b, Y b → X b) (b : ℕ) :
    Row314StratifiedPrice.price A Y G b=Row314StratifiedPrice.price A X G b ∨
      (Row314StratifiedPrice.price A X G b=gradeCharge ∧ Row314StratifiedPrice.price A Y G b=highCharge) := by
  classical
  by_cases tag : b%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised b
  · by_cases held : Keep A Y b
    · exact Or.inl (by simp [Row314StratifiedPrice.price,tag,held,keep_mono sub held])
    by_cases old : Keep A X b
    · have low : ¬Floor A b := fun f => held (keeps_floor f)
      have mid : ¬Middle b := fun m => held (keeps_middle m)
      exact Or.inr ⟨by simp [Row314StratifiedPrice.price,tag,old,low,mid],by simp [Row314StratifiedPrice.price,tag,held]⟩
    exact Or.inl (by simp [Row314StratifiedPrice.price,tag,held,old])
  exact Or.inl (by simp [Row314StratifiedPrice.price,tag])

theorem price_mono {A X Y : ℕ → Prop} (G : ℕ → ℕ) (sub : ∀ b, Y b → X b) (b : ℕ) :
    Row314StratifiedPrice.price A X G b ≤ Row314StratifiedPrice.price A Y G b := by
  rcases price_dichotomy (A:=A) G sub b with e|⟨old,new⟩
  · exact e.ge
  rw [old,new]
  decide

theorem weight_dichotomy {S A X Y : ℕ → Prop} (G : ℕ → ℕ) (L : ℕ) (sub : ∀ b, Y b → X b) (b : ℕ) :
    Row314FlexiblePrice.weight S A Y G L b=Row314FlexiblePrice.weight S A X G L b ∨
    Row314FlexiblePrice.weight S A Y G L b=gain*Row314FlexiblePrice.weight S A X G L b := by
  classical
  by_cases active : Live b ∧ b%288=82
  · simp only [Row314FlexiblePrice.weight,Row314TariffBottom.weight,ThreeRow314Price.at_open314 active.1 active.2]
    by_cases one : b%576=82
    · exact Or.inl (by simp [Row314FlexiblePrice.price,one])
    rw [Row314FlexiblePrice.at_not_one G one,Row314FlexiblePrice.at_not_one G one]
    rcases price_dichotomy (A:=A) G sub b with e|⟨old,new⟩
    · exact Or.inl (by rw [e])
    exact Or.inr (by rw [old,new,←Nat.mul_assoc,scale_eq])
  exact Or.inl (by simp [Row314FlexiblePrice.weight,Row314TariffBottom.weight,ThreeRow314Price.at_protected active])

/-- Every type of witnessed Paid certificate carries across a preserved strict order at its caller. -/
theorem paid_of_order {W V : ℕ → ℕ} {h : ℕ}
    (carry : ∀ c, W c<W (parent h) → V c<V (parent h)) (old : Paid W h) : Paid V h := by
  rcases old with m|⟨a,j,k,o,t,eq,left,right,lt⟩|⟨c,pos,row,lt,left,right⟩|⟨cert,less⟩
  · exact Or.inl m
  · exact Or.inr (Or.inl ⟨a,j,k,o,t,eq,left,right,carry _ lt⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c,pos,row,carry _ lt,left,right⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨cert,fun c live row small => carry c (less c live row small)⟩))

theorem paid_at_raised {S A X Y : ℕ → Prop} (G : ℕ → ℕ) (L : ℕ) (sub : ∀ b, Y b → X b) {h : ℕ}
    (raised : Row314FlexiblePrice.weight S A X G L (parent h)<Row314FlexiblePrice.weight S A Y G L (parent h))
    (old : Paid (Row314FlexiblePrice.weight S A X G L) h) : Paid (Row314FlexiblePrice.weight S A Y G L) h := by
  apply paid_of_order _ old
  intro c lt
  rcases weight_dichotomy (S:=S) (A:=A) G L sub (parent h) with same|src
  · omega
  rw [src]
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left lt gain_pos)
  rcases weight_dichotomy (S:=S) (A:=A) G L sub c with same|change
  · rw [same]
    exact Nat.le_mul_of_pos_left _ gain_pos
  exact change.le

#print axioms paid_at_raised
end CollatzConjecture.Row314GradedTransport
