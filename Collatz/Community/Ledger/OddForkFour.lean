import Collatz.Community.Ledger.OddForkConstruction
import Collatz.Community.Ledger.SingleRunBoundary

/- Concrete arithmetic illustration. The totals describe these progressions
   alone, without any claim of disjointness from prior families. -/
namespace CollatzConjecture.OddForkFour
open Function NegativePrefix OddForkConstruction FirstForkClock
set_option autoImplicit false
set_option maxHeartbeats 1000000

def base (t : ℕ) := 72566607 + 76527504*t
def long (t : ℕ) := 71440108307768934399 + 168285760985348702208*t

/-- Double four times, then use inverse odd steps at 16, 88, 118, 79.
    The resulting affine shift is 53. -/
private theorem shift : ∃ w, Path w 8 53 ∧ w.length=12 := by
  have p16 : Path [true,true,true,true] 4 16 :=
    .dbl (.dbl (.dbl (.dbl .root rfl) rfl) rfl) rfl
  have p11 := Path.odd (v:=11) p16 (by decide) rfl
  have p88 := Path.dbl (Path.dbl (Path.dbl p11 rfl) rfl) rfl
  have p59 := Path.odd (v:=59) p88 (by decide) rfl
  have p79 := Path.odd (v:=79) (Path.dbl p59 rfl) (by decide) rfl
  exact ⟨_,Path.odd (v:=53) p79 (by decide) rfl,rfl⟩

theorem broad (t : ℕ) : Contact (base t) 4 26 ∧ MeetsSmaller (base t) ∧
    (base t < 2^71 ↔ t < 30854047473374) := by
  obtain ⟨w,hp,hl⟩ := shift
  have hd : 2^4 ∣ base t+1 := by unfold base; norm_num; omega
  have hc : 2^8*(base t+1) ≡ 53-1 [MOD 3^14] := by
    unfold Nat.ModEq base
    norm_num
    omega
  have he := contact (h:=4) (a:=14) hp hl (by decide) (by decide) hd hc
  exact ⟨he,he.smaller,by unfold base; norm_num; omega⟩

/-- No single odd run followed by any number of halvings can find a
    smaller source at this fourth visit within the indicated range. -/
theorem no_single {t : ℕ} (hu : base t < 2^71) :
    ¬Single (base t) (shortcutStep^[4] (base t)) := by
  have hd : 2^4 ∣ base t+1 := by unfold base; norm_num; omega
  have hx := shortcutIterate_add_one_of_allOdd (odd_run hd)
  have h3 : 3 ∣ base t := by unfold base; omega
  rintro ⟨a,b,v,he,hm⟩
  obtain ⟨_,c,_,hc,hv⟩ := four_odd (by unfold base; omega) hu le_rfl hx he hm
  cases c with
  | zero => rw [pow_zero,one_mul] at hc hv; omega
  | succ c =>
    have hd3 : 3 ∣ base t+1 := by
      rw [←hc,pow_succ',mul_assoc]
      exact dvd_mul_right _ _
    omega

/-- After H odd departures the start cannot be regained through clock
    L when 2^L < 3^H, even if every subsequent step halves. -/
theorem survives {n H L : ℕ} (ho : AllOddShortcutPrefix H n)
    (hg : 2^L < 3^H) {i : ℕ} (hi : 0 < i) (hil : i ≤ L) :
    n < shortcutStep^[i] n := by
  by_cases h : i ≤ H
  · have hb := shortcutIterate_add_one_of_allOdd
      (show AllOddShortcutPrefix i n from fun k hk => ho k (by omega))
    have hl := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left (by decide : 2 < (3:ℕ)) hi.ne') (Nat.succ_pos n)
    rw [← hb] at hl
    exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left hl)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show H ≤ i by omega)
  have hb := shortcutIterate_add_one_of_allOdd ho
  have hc := shortcutSlope_mul_le_shortcutIterate r (shortcutStep^[H] n)
  have hd : shortcutStep^[H] n ≤ 2^r*shortcutStep^[i] n := by
    rw [hr,add_comm,iterate_add_apply]
    exact (Nat.le_mul_of_pos_left _ (shortcutSlope_pos _ _)).trans hc
  have he : 2^H * shortcutStep^[H] n ≤ 2^L * shortcutStep^[i] n := by
    apply (Nat.mul_le_mul_left _ hd).trans
    rw [←mul_assoc,←pow_add,←hr]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hil)
  have hf : 2^H < 3^H := (Nat.pow_le_pow_right (by decide) (show H ≤ L by omega)).trans_lt hg
  apply Nat.lt_of_mul_lt_mul_left (a:=2^L)
  rw [mul_add,mul_add,mul_one,mul_one] at hb
  have := Nat.mul_le_mul_right n hg.le
  omega

/-- Fourteen terms below 2^71 pass every forward comparison through 71
    and have a first contact by the mixed incoming path. -/
theorem illustration (t : ℕ) : (long t < 2^71 ↔ t < 14) ∧
    (∀ i, 0 < i → i ≤ 71 → long t < shortcutStep^[i] (long t)) ∧
    MeetsSmaller (long t) ∧
    (∃ m : ℕ, 0 < m ∧ m < long t ∧ shortcutStep^[26] m = shortcutStep^[4] (long t) ∧
      ∀ i < 26, ∀ k ≤ 4, shortcutStep^[i] m ≠ shortcutStep^[k] (long t)) ∧
    (long t < 2^71 → ¬Single (long t) (shortcutStep^[4] (long t))) := by
  have hd : 2^45 ∣ long t+1 := by unfold long; norm_num; omega
  have ho := odd_run hd
  have he : long t = base (933521996323 + 2199023255552*t) := by unfold long base; ring
  have hc : Contact (long t) 4 26 := by rw [he]; exact (broad _).1
  exact ⟨by unfold long; norm_num; omega,fun _ hi hj => survives ho (by decide) hi hj,
    hc.smaller,fresh hc (fun i hi => ho i (by omega)),by rw [he]; exact no_single⟩

#print axioms broad
#print axioms no_single
#print axioms illustration
end CollatzConjecture.OddForkFour
