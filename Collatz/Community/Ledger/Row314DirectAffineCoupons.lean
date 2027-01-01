import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.Row314PaidCrossed
import Collatz.Community.Ledger.Row314BatchFloorDoubling

namespace CollatzConjecture.Row314DirectAffineCoupons

open Row314SmallerTransfers (Meets)

abbrev Form := ℕ × ℕ
def val (a : Form) (k : ℕ) : ℕ := a.1 + a.2 * k
def cut (a : Form) (r m : ℕ) : Form := (val a r, a.2 * m)
def upper (a : Form) : Form := (9 * a.1 - 1, 9 * a.2)
noncomputable abbrev stock := Row314CostedPointed.oldWeight Row314FootRank.high Row314TwoFamilyIndependentPointed.fee

theorem val_cut (s : Form) (r m k : ℕ) : val (cut s r m) k = val s (r + m * k) := by
  simp [val, cut, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private theorem val_upper (a : Form) (pos : 0 < a.1) (k : ℕ) :
    val (upper a) k = 9 * val a k - 1 := by
  simp [val, upper, Nat.mul_add, Nat.mul_assoc]
  omega

def agree (hs hd : ℕ) (s d : Form) : Bool :=
  match Row314AffineWordReplay.run hs s.1 s.2, Row314AffineWordReplay.run hd d.1 d.2 with
  | some a, some b => a == b
  | _, _ => false

theorem meet_of_agree {hs hd : ℕ} {s d : Form} (v : agree hs hd s d = true) (k : ℕ) :
    Meets (val s k) (val d k) := by
  cases e : Row314AffineWordReplay.run hs s.1 s.2 with
  | none => simp [agree, e] at v
  | some a =>
    cases f : Row314AffineWordReplay.run hd d.1 d.2 with
    | none => simp [agree, e, f] at v
    | some b =>
      have eqn : a = b := by simpa [agree, e, f] using v
      subst b
      refine ⟨hs, hd, ?_⟩
      exact (Row314AffineWordReplay.sound hs s.1 s.2 a.1 a.2 e k).trans
        (Row314AffineWordReplay.sound hd d.1 d.2 a.1 a.2 f k).symm

def Bought (s : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d % 9 = 1 ∧ stock d < 2^65 * s ∧
    ((Meets s d ∧ Meets (9*s-1) (9*d-1)) ∨ (Meets s (9*d-1) ∧ Meets (9*s-1) d))

def valid (s d : Form) (hs hd fee : ℕ) (cross : Bool) : Bool :=
  decide (0 < s.1 ∧ 0 < d.1 ∧ d.1 % 9 = 1 ∧ d.2 % 9 = 0 ∧
    fee * d.1 < 2^65 * s.1 ∧ fee * d.2 ≤ 2^65 * s.2) &&
    (if cross then agree hs hd s (upper d) && agree hs hd (upper s) d
     else agree hs hd s d && agree hs hd (upper s) (upper d))

theorem grant {s d : Form} {hs hd fee : ℕ} {cross : Bool}
    (wallet : ∀ k, stock (val d k) ≤ fee * val d k)
    (v : valid s d hs hd fee cross = true) (k : ℕ) : Bought (val s k) := by
  obtain ⟨numbers, paths⟩ := Bool.and_eq_true_iff.mp v
  obtain ⟨sp, dp, unit, stride, margin, rate⟩ := of_decide_eq_true numbers
  refine ⟨val d k, by unfold val; omega, ?_, ?_, ?_⟩
  · simp [val, Nat.add_mod, Nat.mul_mod, unit, stride]
  · apply lt_of_le_of_lt (wallet k)
    have slopes := Nat.mul_le_mul_right k rate
    simp only [val, Nat.mul_add, Nat.mul_assoc] at *
    omega
  · cases cross
    · obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp paths
      exact Or.inl ⟨meet_of_agree first k, by
        simpa only [val_upper s sp, val_upper d dp] using meet_of_agree second k⟩
    · obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp paths
      exact Or.inr ⟨by simpa only [val_upper d dp] using meet_of_agree first k, by
        simpa only [val_upper s sp] using meet_of_agree second k⟩

theorem funded {h s : ℕ} (addr : Row314CommonRank.parent h = s)
    (price : stock s = 2^65 * s) (paid : Bought s) :
    Row314CommonRank.Paid stock h ∨ Row314PaidCrossed.Crossed stock h := by
  obtain ⟨d, pos, unit, cheaper, paths⟩ := paid
  rw [← price, ← addr] at cheaper
  rw [← addr] at paths
  rcases paths with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨d, pos, unit, cheaper, lo, hi⟩)))
  · exact Or.inr ⟨d, pos, unit, cheaper, lo, hi⟩

end CollatzConjecture.Row314DirectAffineCoupons
