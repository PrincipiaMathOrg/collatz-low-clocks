import Collatz.Community.Ledger.Row314RegisteredCarryWallet
import Collatz.Community.Ledger.Row314BoardCrestTriple

namespace CollatzConjecture.Row314Raw53ComplementaryUpper
open Function
open Row314DirectAffineCoupons (Form val cut upper agree meet_of_agree stock)
open Row314RegisteredCarryCharts (Chart source donor buyer)
open Row314RegisteredCarryWallet (registrationFits original_price)
open Row314RunOneSourceOriginalClient (Witness)
open Row314SmallerTransfers (Meets)
set_option maxHeartbeats 3000000

def lowerDonor (c : Chart) : Form := if c.crossed then upper (donor c) else donor c
def upperDonor (c : Chart) : Form := if c.crossed then donor c else upper (donor c)

def wallet (c : Chart) (s : Form) : Bool :=
  registrationFits c.foot c.used c.index c.unitIndex &&
    decide (0 < s.1 ∧ 0 < (donor c).1 ∧ (donor c).1 % 9 = 1 ∧ (donor c).2 % 9 = 0 ∧
      2^30 * (donor c).1 < 2^65 * s.1 ∧ 2^30 * (donor c).2 ≤ 2^65 * s.2) &&
    agree 24 c.donorClock s (lowerDonor c)

private theorem val_upper (a : Form) (pos : 0 < a.1) (k : ℕ) :
    val (upper a) k = 9 * val a k - 1 := by
  simp [val, upper, Nat.mul_add, Nat.mul_assoc]
  omega

private theorem offer (c : Chart) (s : Form) (k : ℕ) (paid : wallet c s = true)
    (hi : Meets (9*val s k-1) (val (upperDonor c) k)) : Witness (val s k) := by
  obtain ⟨num,lo⟩ := Bool.and_eq_true_iff.mp paid
  obtain ⟨registered,checks⟩ := Bool.and_eq_true_iff.mp num
  obtain ⟨_,dp,unit,stride,margin,rate⟩ := of_decide_eq_true checks
  have fee : stock (val (donor c) k) = 2^30 * val (donor c) k :=
    original_price _ _ _ _ registered k
  refine ⟨val (donor c) k,by unfold val; omega,?_,?_,?_⟩
  · simp [val,Nat.add_mod,Nat.mul_mod,unit,stride]
  · change stock (val (donor c) k) < 2^65 * val s k
    rw [fee]
    have slopes := Nat.mul_le_mul_right k rate
    simp only [val,Nat.mul_add,Nat.mul_assoc] at *
    omega
  · have low := meet_of_agree lo k
    cases h : c.crossed with
    | false => exact Or.inl ⟨by simpa [lowerDonor,h] using low,by simpa [upperDonor,h,val_upper _ dp] using hi⟩
    | true => exact Or.inr ⟨by simpa [lowerDonor,h,val_upper _ dp] using low,by simpa [upperDonor,h] using hi⟩

/-- The right head is exactly three times the left head plus two on the complete affine domain. -/
def triple (hs hd : ℕ) (a b : Form) : Bool :=
  match Row314AffineWordReplay.run hs a.1 a.2, Row314AffineWordReplay.run hd b.1 b.2 with
  | some x, some y => decide (y.1 = 3*x.1+2 ∧ y.2 = 3*x.2)
  | _,_ => false

private theorem triple_sound {hs hd : ℕ} {a b : Form} (ok : triple hs hd a b = true) (k : ℕ) :
    shortcutStep^[hd] (val b k) = 3*(shortcutStep^[hs] (val a k))+2 := by
  cases ea : Row314AffineWordReplay.run hs a.1 a.2 with
  | none => simp [triple,ea] at ok
  | some x =>
    cases eb : Row314AffineWordReplay.run hd b.1 b.2 with
    | none => simp [triple,ea,eb] at ok
    | some y =>
      have fits : y.1 = 3*x.1+2 ∧ y.2 = 3*x.2 := by simpa [triple,ea,eb] using ok
      unfold val
      rw [Row314AffineWordReplay.sound _ _ _ _ _ eb k,Row314AffineWordReplay.sound _ _ _ _ _ ea k,
          fits.1,fits.2]
      ring

def validPair (r m : ℕ) (a b : Chart) : Bool :=
  let s := cut source r m
  wallet a s && wallet b s && triple a.donorClock 24 (upperDonor a) (upper s) &&
    triple 24 b.donorClock (upper s) (upperDonor b)

theorem purchase (r m : ℕ) (a b : Chart) (ok : validPair r m a b = true) (k : ℕ) :
    Witness (val source (r+m*k)) := by
  let s := cut source r m
  obtain ⟨hw,up⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ww,down⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨wa,wb⟩ := Bool.and_eq_true_iff.mp ww
  have hp : 0 < s.1 := by simp [s,cut,val]
  have line := triple_sound down k
  have lift := triple_sound up k
  change shortcutStep^[24] (val (upper s) k) = 3 * shortcutStep^[a.donorClock] (val (upperDonor a) k) + 2 at line
  change shortcutStep^[b.donorClock] (val (upperDonor b) k) = 3 * shortcutStep^[24] (val (upper s) k) + 2 at lift
  rw [val_upper s hp] at line lift
  let x := shortcutStep^[a.donorClock] (val (upperDonor a) k)
  obtain ⟨h,one|two⟩ := Row314BoardCrestTriple.synchronous x
  · rw [← Row314DirectAffineCoupons.val_cut]
    apply offer a s k wa
    refine ⟨h+24,h+a.donorClock,?_⟩
    rw [iterate_add_apply,iterate_add_apply,line]
    exact one.symm
  · rw [← Row314DirectAffineCoupons.val_cut]
    apply offer b s k wb
    refine ⟨h+24,h+b.donorClock,?_⟩
    rw [iterate_add_apply,iterate_add_apply,lift,line]
    have recenter : 3*(3*x+2)+2=9*x+8 := by ring
    change shortcutStep^[h] (3*x+2) = shortcutStep^[h] (3*(3*x+2)+2)
    rwa [recenter]

theorem original (r m : ℕ) (a b : Chart) (ok : validPair r m a b = true) (k : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (r+m*k))) :
    ThreeLowPairRank.Q P (buyer (r+m*k)) := by
  apply Row314RunOneSourceOriginalClient.consume (321148848+1162261467*(r+m*k)) _ inv prior
  intro h v addr param
  have same : v=r+m*k := by omega
  subst v
  exact Row314RunOneSourceOriginalClient.funded_of_witness addr
    (Row314RunOneSourceOriginalClient.selected_stock _) (purchase r m a b ok k)

#print axioms purchase
#print axioms original
end CollatzConjecture.Row314Raw53ComplementaryUpper
