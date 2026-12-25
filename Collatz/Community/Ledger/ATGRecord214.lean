import Collatz.Community.Ledger.ATGBox214Labels

/-!
# Localizing the last score minimum on actual escaping paths

Above the explicit small interval, a nonpositive score pays for
one full binary digit of descent every 81,152 steps (317 times 256).
The statement needs no probabilistic input and allows a visit at
the exit date. The initial interval is a separate hypothesis.
-/
namespace CollatzConjecture.ATG.Hankel
open Function

noncomputable def highFactor : ℝ := 98305/32768

theorem high_step {x : ℕ} (hx : 32768 ≤ x) :
    (2 : ℝ) * shortcutStep x ≤ highFactor ^ (if Even x then 0 else 1 : ℕ) * x := by
  have hr : (32768:ℝ) ≤ x := by exact_mod_cast hx
  unfold shortcutStep
  by_cases e : Even x
  · rw [ite_eq_left e, ite_eq_left e, pow_zero,one_mul]
    exact_mod_cast Nat.mul_div_le x 2
  rw [ite_eq_right e,ite_eq_right e,pow_one,highFactor]
  have h : (2:ℝ) * ((3*x+1 : ℕ)/2 : ℕ) ≤ 3*(x:ℝ)+1 := by
    exact_mod_cast Nat.mul_div_le (3*x+1) 2
  linarith

theorem high_iter {j x : ℕ} (h : ∀ i < j, 32768 ≤ shortcutStep^[i] x) :
    (2:ℝ)^j * shortcutStep^[j] x ≤ highFactor ^ shortcutOddCount j x * x := by
  induction j generalizing x with
  | zero => simp [shortcutOddCount]
  | succ j ih =>
    have h0 : 32768 ≤ x := h 0 (by omega)
    have h' := ih (x := shortcutStep x) (fun i hi => by
      rw [← iterate_succ_apply]
      exact h (i+1) (by omega))
    rw [pow_succ, iterate_succ_apply, shortcutOddCount, pow_add]
    have ha : 0 < highFactor := by unfold highFactor; norm_num
    calc
      _ = 2 * ((2:ℝ)^j * shortcutStep^[j] (shortcutStep x)) := by ring
      _ ≤ 2 * (highFactor ^ shortcutOddCount j (shortcutStep x) * shortcutStep x) :=
        mul_le_mul_of_nonneg_left h' (by norm_num)
      _ = highFactor ^ shortcutOddCount j (shortcutStep x) * (2 * shortcutStep x) := by ring
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (high_step h0) (by positivity)

set_option exponentiation.threshold 1024 in
theorem high_power {j p s : ℕ} (hs : 256*317*s ≤ j) (low : 317*p ≤ 200*j) :
    (2:ℝ)^s * highFactor^p ≤ 2^j := by
  have a : 1 ≤ highFactor := by unfold highFactor; norm_num
  have b : 1 ≤ (320/319 : ℝ) := by norm_num
  have hp : 2 ≤ (320/319 : ℝ)^256 := by norm_num
  have hq : 320/319 * highFactor^200 ≤ (2:ℝ)^317 := by
    unfold highFactor
    norm_num
  have h : (0:ℝ) ≤ highFactor := by linarith
  apply le_of_pow_le_pow_left₀ (by decide : 317 ≠ 0) (by positivity)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  calc
    _ ≤ (320/319:ℝ)^j * highFactor^(200*j) := by
      apply mul_le_mul _ (pow_le_pow_right₀ a (show p*317 ≤ 200*j by omega))
          (by positivity) (by positivity)
      calc
        _ ≤ ((320/319:ℝ)^256)^(s*317) := pow_le_pow_left₀ (by norm_num) hp _
        _ ≤ _ := by rw [← pow_mul]; apply pow_le_pow_right₀ b; omega
    _ = (320/319 * highFactor^200)^j := by rw [mul_pow, ← pow_mul]
    _ ≤ _ := by
      rw [mul_comm j 317, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hq _

theorem high_descent {j x s : ℕ} (h : ∀ i < j, 32768 ≤ shortcutStep^[i] x)
    (hs : 81152*s ≤ j) (low : parityScore j x ≤ 0) :
    2^s * shortcutStep^[j] x ≤ x := by
  have b := high_power hs (p := shortcutOddCount j x) (by unfold parityScore at low; omega)
  have c := high_iter h
  have r : (2:ℝ)^s * shortcutStep^[j] x ≤ x := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^j by positivity)
    calc
      _ = 2^s * ((2:ℝ)^j * shortcutStep^[j] x) := by ring
      _ ≤ 2^s * (highFactor^shortcutOddCount j x * x) :=
        mul_le_mul_of_nonneg_left c (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right b (by positivity)
  exact_mod_cast r

/-- Every positive start below the explicit floor stays in this same box. -/
def SafeFloor (L : ℕ) := ∀ n, 0 < n → n < 32768 → stayBit L n = true

theorem high_before_exit {L y x t : ℕ} (h : SafeFloor L)
    (p : 0 < x) (e : firstExit L y t x = true) :
    ∀ i ≤ t, 32768 ≤ shortcutStep^[i] x := by
  intro i hi
  by_contra! low
  have px := shortcut_pos p i
  have he := (stay_spec L px).mp (h _ px low) (t-i)
  rw [← iterate_add_apply, Nat.sub_add_cancel hi] at he
  obtain ⟨a,b,_⟩ := (exit_spec _ _ _ _).mp e
  omega

theorem exit_of_false {L x : ℕ} (p : 0 < x) (e : stayBit L x = false) :
    ∃ y j, firstExit L y j x = true := by
  have h : ∃ i, L < shortcutStep^[i] x := by
    by_contra! he
    exact Bool.false_ne_true (e.symm.trans ((stay_spec L p).mpr he))
  let j := Nat.find h
  refine ⟨_,j,(exit_spec _ _ _ _).mpr ⟨Nat.find_spec h,rfl,?_⟩⟩
  exact fun i hi => le_of_not_gt (Nat.find_min h hi)

/-- The test requires no orbit label and checks at most 81152*s shortcuts. -/
def promptRecord (L s x : ℕ) : Bool := decide (Odd x ∧
  ∀ i : Fin (81152*s), (∀ j : Fin (i.val+1), shortcutStep^[j.val] x ≤ L) →
    0 < parityScore (i.val+1) x)

theorem record_prompt {x L s : ℕ} (hr : fullRecord L x = true) :
    promptRecord L s x = true ∧ stayBit L x = false := by
  obtain ⟨p,od,t,et,strict⟩ := record_spec.mp hr
  obtain ⟨a,_,_⟩ := (exit_spec _ _ _ _).mp et
  constructor
  · rw [promptRecord,decide_eq_true_eq]
    refine ⟨od,fun i hi => strict _ (by omega) ?_⟩
    by_contra! h
    exact (not_lt_of_ge (hi ⟨t,h⟩)) a
  by_contra! h
  exact (not_lt_of_ge ((stay_spec L p).mp (by simpa using h) t)) a

theorem record_factor {x L s : ℕ} (h : SafeFloor L) (p : 0 < x) (hx : x < 2^s) :
    fullRecord L x = true ↔ promptRecord L s x = true ∧ stayBit L x = false := by
  refine ⟨record_prompt,?_⟩
  rintro ⟨hr,he⟩
  rw [promptRecord,decide_eq_true_eq] at hr
  obtain ⟨y,t,et⟩ := exit_of_false p he
  obtain ⟨_,eq,pre⟩ := (exit_spec _ _ _ _).mp et
  refine record_spec.mpr ⟨p,hr.1,t,by rwa [eq],fun i hi hit => ?_⟩
  rcases lt_or_ge (i-1) (81152*s) with small|large
  · have hh := hr.2 ⟨i-1,small⟩ (fun j => pre j.val (by
      have j' : j.val < i-1+1 := j.isLt
      omega))
    simpa [Nat.sub_add_cancel (show 1 ≤ i from hi)] using hh
  by_contra! bad
  have high := high_before_exit h p et
  have e := high_descent (j := i) (x := x) (fun j hj => high j (by omega)) (s := s) (by omega) bad
  exact (not_lt_of_ge ((Nat.le_mul_of_pos_right _ (shortcut_pos p i)).trans e)) hx


end CollatzConjecture.ATG.Hankel

/-!
# A fixed number of clocks from the first failed 214 comparison

A first failed comparison exposes a strict exit record on its bad arm
in fewer than 21*81152 shortcuts. Its address is in the interval allowed
by the original buyer. Testing the equality of the exposed record bits
only at unpaid comparisons suffices for boundedness.
-/

namespace CollatzConjecture.ATG.Hankel
open Function

/-- A specific occurrence of a strict record in the permitted range. -/
def LocalRecord214 (L k z : ℕ) : Prop :=
  ∃ i : Fin (81152*21),
    (∀ j : Fin i.val, shortcutStep^[j.val] z ≤ L) ∧
    parityScore i.val z ≤ 0 ∧
    buyer214 k < 196609 * shortcutStep^[i.val] z ∧
    shortcutStep^[i.val] z ≤ z ∧
    fullRecord L (shortcutStep^[i.val] z) = true

theorem localRecord214_exit {L k z : ℕ} (p : 0 < z)
    (r : LocalRecord214 L k z) : stayBit L z = false := by
  obtain ⟨i,_,_,_,_,h⟩ := r
  obtain ⟨_,_,t,he,_⟩ := record_spec.mp h
  by_contra! bad
  have h' := (stay_spec L p).mp (by simpa using bad) (t+i.val)
  rw [iterate_add_apply] at h'
  exact (not_lt_of_ge h') ((exit_spec _ _ _ _).mp he).1

theorem exit_localRecord214 {H L k z : ℕ} (b : Budget214 L H)
    (h : SafeFloor L) (first : First214 (stayBit L) k)
    (cost : buyer214 k < 196609*H)
    (p : 0 < z) (c : z ≤ 9*buyer214 k) (bad : stayBit L z = false) :
    LocalRecord214 L k z := by
  have safe : z ≤ L := by have := b.size; omega
  have out := outside214 b (stay_internal L) first cost
    (z := z) (by rw [bad,stay_one214 b]; decide)
  obtain ⟨y,t,et⟩ := exit_of_false p bad
  obtain ⟨i,hi⟩ := exists_last_low z t
  obtain ⟨it,recA,_⟩ := exit_to_record p safe et hi
  have pre := ((exit_spec _ _ _ _).mp et).2.2
  have low : parityScore i z ≤ 0 := by simpa [parityScore_zero] using hi.2.1 0 (by omega)
  have f : ∀ j < i, 32768 ≤ shortcutStep^[j] z :=
    fun j hj => high_before_exit h p et _ (by omega)
  have paid := out.watch p i (fun j hj => pre j (by omega))
  have small : shortcutStep^[i] z ≤ z := by
    simpa using high_descent f (s := 0) (by omega) low
  have bound : i < 81152*21 := by
    by_contra! late
    have e := high_descent f late low
    norm_num at e
    unfold buyer214 at paid c
    omega
  exact ⟨⟨i,bound⟩,fun j => pre _ (j.isLt.trans it),low,paid,small,recA⟩

/-- There is no requirement at an already connected pair or when
both finite lists are empty. Each list asks only for actual records. -/
def LocalBalance214 (L H : ℕ) : Prop :=
  ∀ k, buyer214 k < 196609*H →
    ¬ Paid214 L k (buyer214 k) (upper214 k) →
    (LocalRecord214 L k (buyer214 k) ↔ LocalRecord214 L k (upper214 k))

theorem balance214_constant {L H n : ℕ} (b : Budget214 L H) (h : SafeFloor L)
    (bal : LocalBalance214 L H) (p : 0 < n) (s : n ≤ H) :
    stayBit L n = true := by
  by_contra! bad
  obtain ⟨k,c,first⟩ := first214 b (stay_internal L) p s
    (by rwa [stay_one214 b])
  have cost := c.trans_le (Nat.mul_le_mul_left _ s)
  have hb := bal k cost (fun path => first.bad (path.labels (stay_internal L) first))
  have same : ∀ z, 0 < z → z ≤ 9*buyer214 k →
      (stayBit L z = false ↔ LocalRecord214 L k z) :=
    fun _ hz g => ⟨exit_localRecord214 b h first cost hz g,localRecord214_exit hz⟩
  apply first.bad
  unfold Agrees214
  have lo := same (buyer214 k) (by unfold buyer214; omega) (by omega)
  have up := same (upper214 k) (by unfold upper214; omega)
    (by unfold buyer214 upper214; omega)
  rw [hb] at lo
  simp only [Bool.eq_false_iff] at lo up
  exact Bool.eq_iff_iff.mpr (not_iff_not.mp (lo.trans up.symm))

theorem stay_of_localBalance214
    (h : ∀ M, ∃ L H, M ≤ H ∧ Budget214 L H ∧ SafeFloor L ∧ LocalBalance214 L H) :
    NoDivergentOrbit := by
  intro n p
  obtain ⟨L,H,s,b,safe,bal⟩ := h n
  have hs := (stay_spec L p).mp (balance214_constant b safe bal p s)
  refine ⟨2*L,fun i => ?_⟩
  obtain ⟨j,hj|hj⟩ := compare_steps n i <;> have := hs j <;> omega

end CollatzConjecture.ATG.Hankel
