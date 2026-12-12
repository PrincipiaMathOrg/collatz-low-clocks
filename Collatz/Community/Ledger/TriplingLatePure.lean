import Collatz.Community.Ledger.TriplingJointSparse
import Collatz.Community.Ledger.TriplingCofactorWindows

/-! Long post-exit delay even on successful pure requests. -/
namespace CollatzConjecture.TriplingLatePure
open Function TriplingJointExit TriplingMersenneIndexPrecision TriplingReturnWindows
open private halves from Collatz.Community.Ledger.TriplingCofactorWindows
open private adjacent from Collatz.Community.Ledger.TriplingReturnWindows

set_option maxHeartbeats 1500000

private theorem growth (n i : ℕ) : 2^i*(shortcutStep^[i] n + 1) ≤ 3^i*(n+1) := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    have e : 2*(shortcutStep n+1) ≤ 3*(n+1) := by unfold shortcutStep; split <;> omega
    rw [iterate_succ_apply,pow_succ,pow_succ]
    calc
      _ = 2*(2^i*(shortcutStep^[i] (shortcutStep n)+1)) := by ring
      _ ≤ 2*(3^i*(shortcutStep n+1)) := Nat.mul_le_mul_left 2 (ih _)
      _ = 3^i*(2*(shortcutStep n+1)) := by ring
      _ ≤ 3^i*(3*(n+1)) := Nat.mul_le_mul_left _ e
      _ = _ := by ring

/-- Independent clocks p and q, any point even in the full unreduced interval. -/
theorem cheap_delay {m h y p q : ℕ} (_mp : 0 < m)
    (cash : (y+1)/2 < 2^h*m)
    (meet : shortcutStep^[p] (crest m h) = shortcutStep^[q] y) :
    3^h < 3^(max p q)*2^(h+1) := by
  let d := max p q-q
  have de : d+q=max p q := by dsimp [d]; omega
  have low : 3^h*m ≤ 2^p*(shortcutStep^[p] (crest m h)+1) := by
    have a := TriplingSparseWitness.half_bound p (crest m h)
    have b : 0 < 2^p := by positivity
    rw [mul_add,mul_one]
    unfold crest at *
    omega
  rw [meet] at low
  have yb : y+1 < 2^(h+1)*m := by rw [pow_succ,show 2^h*2*m=2*(2^h*m) by ring]; omega
  apply Nat.lt_of_mul_lt_mul_right (a:=m)
  calc
    _ ≤ 2^p*(shortcutStep^[q] y+1) := low
    _ ≤ 2^(d+q)*(shortcutStep^[q] y+1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 2^d*(2^q*(shortcutStep^[q] y+1)) := by rw [pow_add,mul_assoc]
    _ ≤ 3^d*(3^q*(y+1)) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (growth y q)
    _ = 3^(max p q)*(y+1) := by rw [←mul_assoc,←pow_add,de]
    _ < 3^(max p q)*(2^(h+1)*m) := Nat.mul_lt_mul_of_pos_left yb (by positivity)
    _ = _ := by ring

theorem delay {L h : ℕ} (lh : L ≤ h) (dv : 2^L ∣ crest 1 h) :
    ∀ k, h < k → ∀ i j : ℕ,
      shortcutStep^[i] (crest 1 h) = shortcutStep^[j] (crest 1 k) → L < max i j := by
  intro k hk i j e
  by_contra! le
  have a : crest 1 h+1=1*3^h := by
    unfold crest; have : 0 < 3^h := by positivity
    omega
  have b : crest 1 k+1=3^(k-h)*3^h := by
    rw [←pow_add,Nat.sub_add_cancel hk.le]
    unfold crest; have : 0 < 3^k := by positivity
    omega
  have ij := (TriplingMersennePostSynchronization.synchronize a b (by decide)
    ((by decide : Odd (3:ℕ)).pow) (Nat.pow_le_pow_right (by decide) (le.trans lh)) e).1
  subst j
  obtain ⟨v,d⟩ := dvd_trans (pow_dvd_pow 2 (show i ≤ L by omega)) dv
  have gt : crest 1 h < crest 1 k := by
    have lt := Nat.pow_lt_pow_right (show 1 < 3 by decide) hk
    unfold crest
    have : 0 < 3^h := by positivity
    omega
  rw [d,halves] at e
  have loss := TriplingSparseWitness.half_bound i (crest 1 k)
  rw [←e,←d] at loss
  omega

/-- In every prescribed post-exit delay range, a full arithmetic progression
of pure sparse indices has both the adjacent and the gap-three mergers. -/
theorem late_pure (L : ℕ) :
    ∃ b D t : ℕ, 0 < D ∧ L < t ∧ ∀ z : ℕ,
      let j := b+D*z
      let h := 250+4374*j
      TriplingJointSparse.Receipt j 1 t ∧
      shortcutStep^[2+t] (crest 1 h) = shortcutStep^[2+t] (crest 1 (h+1)) ∧
      (∀ k, h < k → ∀ i r : ℕ,
        shortcutStep^[i] (crest 1 h) = shortcutStep^[r] (crest 1 k) → L < max i r) := by
  obtain ⟨a,ha,_⟩ := full_image L 1 (by decide)
  obtain ⟨b,D,t,pd,f⟩ := indices [1,3] (by simp) a.val (2^L) L (by positivity)
  have aux (z : ℕ) :
      let j := b+D*z
      let h := 250+4374*j
      L < t ∧ TriplingJointSparse.Receipt j 1 t ∧
      shortcutStep^[2+t] (crest 1 h) = shortcutStep^[2+t] (crest 1 (h+1)) ∧
      (∀ k, h < k → ∀ i r : ℕ,
        shortcutStep^[i] (crest 1 h) = shortcutStep^[r] (crest 1 k) → L < max i r) := by
    let j := b+D*z
    let h := 250+4374*j
    obtain ⟨large,md,hit⟩ := f z
    have mod : 3^h ≡ 1 [MOD 2^L] :=
      (((precision L j a.val).mpr md).trans ha).of_dvd (pow_dvd_pow 2 (by omega))
    have dv : 2^L ∣ crest 1 h := by
      unfold crest
      rw [mul_one]
      exact (Nat.modEq_iff_dvd' (show 1 ≤ 3^h from Nat.succ_le_of_lt (by positivity))).mp mod.symm
    have slow := delay (show L ≤ h by dsimp [h,j]; omega) dv
    have one := hit 1 (by simp)
    have three := hit 3 (by simp)
    have recpt : TriplingJointSparse.Receipt j 1 t :=
      TriplingJointSparse.receipt (by decide) (by unfold TriplingMersenneArithmetic.exponent; omega) one
    unfold Hit at one three
    rw [mul_one] at one
    rw [mul_comm (centerPower _) 3] at three
    have pair := adjacent ((by decide : Odd (3:ℕ)).pow) one three
    have long : shortcutStep^[t] (crest 1 h) = shortcutStep^[t] (crest 1 (h+3)) := by
      unfold crest
      rw [mul_one,mul_one,show 3^(h+3)=27*3^h by rw [pow_add]; ring]
      exact one
    refine ⟨by simpa using slow (h+3) (by omega) t t long,recpt,?_,slow⟩
    change shortcutStep^[2+t] (crest 1 h) = shortcutStep^[2+t] (crest 1 (h+1))
    unfold crest
    rw [mul_one,mul_one,pow_succ,mul_comm (3^h) 3]
    exact pair
  exact ⟨b,D,t,pd,(aux 0).1,fun z => (aux z).2⟩

#print axioms cheap_delay
#print axioms delay
#print axioms late_pure
end CollatzConjecture.TriplingLatePure
