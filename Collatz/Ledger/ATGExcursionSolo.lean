import Collatz.Ledger.ATGExcursionDigits

/-! # Individual first passages pay for an omitted pair -/

namespace CollatzConjecture.ATGExcursionSolo

open ATGExcursionState ATGExcursionSum ATGExcursionTail ATGExcursionPrice ATGExcursionDigits

abbrev unit : ℕ := 524288
abbrev limit : ℕ := 1073741824

def Cuts (k : ℕ → ℕ) : Prop :=
  ∀ t ≤ 512, k t ≤ 400 ∧ 3^(k t) ≤ 23*2^t ∧ 23*2^t < 3^(k t+1)

variable {k : ℕ → ℕ}

theorem Cuts.below (h : Cuts k) {t : ℕ} (ht : t ≤ 512) (p : ℕ) :
    3^p ≤ 23*2^t ↔ p ≤ k t := by
  constructor
  · intro hp
    by_contra! hn
    have hb := (h t ht).2.2
    exact absurd ((Nat.pow_le_pow_right (by decide : 0 < 3) hn).trans hp) (not_le.mpr hb)
  · intro hp
    exact (Nat.pow_le_pow_right (by decide) hp).trans (h t ht).2.1

theorem Cuts.mono (h : Cuts k) {t : ℕ} (ht : t < 512) : k t ≤ k (t+1) := by
  apply (h.below ht _).mp
  have he := (h t ht.le).2.1
  rw [pow_succ]
  omega

theorem Cuts.next (h : Cuts k) {t P : ℕ} (ht : t < 512) (hp : P ≤ k t)
    {d : ℕ} (hd : d ≤ 1) : P+d ≤ k (t+1)+1 := by
  have := h.mono ht
  omega

def cash (k : ℕ → ℕ) (t : ℕ) := (2*k t + 5)*unit
def size (k : ℕ → ℕ) (t : ℕ) := (k t+1)*32

def solo (k : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) (cash k 512 <<< size k 512)
    (fun d prev =>
      let t := 511-d
      average (k t+1) (prev+(prev >>> 32)) + (cash k t <<< size k t))

def row (k : ℕ → ℕ) (t : ℕ) := solo k (512-t)
def value (k : ℕ → ℕ) (t p : ℕ) := digit (row k t) p
def live (k : ℕ → ℕ) (t : ℕ) := low (k t+1) (row k t)
def discard (k : ℕ → ℕ) (t q : ℕ) :=
  low (k t+1) (live k t + (live k t <<< (32*q)))

theorem cash_lt (h : Cuts k) {t : ℕ} (ht : t ≤ 512) : cash k t < limit := by
  have := (h t ht).1
  unfold limit cash unit
  omega

theorem row_end (k : ℕ → ℕ) :
    row k 512 = (cash k 512 <<< size k 512) + 0 := by rfl

theorem row_step (k : ℕ → ℕ) {t : ℕ} (ht : t < 512) :
    row k t = (cash k t <<< size k t) +
      average (k t+1) (row k (t+1)+(row k (t+1) >>> 32)) := by
  unfold row
  rw [show 512-t = (512-(t+1))+1 by omega, add_comm (cash k t <<< _)]
  change average (k (511-(512-(t+1)))+1) _ +
    (cash k (511-(512-(t+1))) <<< size k (511-(512-(t+1)))) = _
  rw [show 511-(512-(t+1)) = t by omega]
  rfl

theorem value_hit (h : Cuts k) {t : ℕ} (ht : t ≤ 512) :
    value k t (k t+1) = cash k t := by
  have hv := (cash_lt h ht).trans (by decide : limit < base)
  unfold value
  rcases lt_or_eq_of_le ht with he|rfl
  · rw [row_step k he]
    exact insert_top _ _ _ hv (average_lt _ _)
  · rw [row_end]
    exact insert_top _ _ _ hv (by positivity)

theorem value_last {p : ℕ} (hp : p ≤ k 512) : value k 512 p = 0 := by
  rw [value, row_end, size, insert_low _ _ _ (Nat.lt_succ_of_le hp), digit_div, Nat.zero_div,
    Nat.zero_mod]

theorem value_step_aux (h : Cuts k) {t : ℕ} (ht : t < 512)
    (ha : ∀ p ≤ k (t+1)+1, value k (t+1) p < limit)
    {p : ℕ} (hp : p ≤ k t) :
    value k t p = (value k (t+1) p + value k (t+1) (p+1) + 1)/2 := by
  have clean : Clean (row k (t+1)) (k t+1) := by
    intro i hi
    exact (ha i (by have := h.mono ht; omega)).trans (by decide)
  have clean' : Clean (row k (t+1) >>> 32) (k t+1) := by
    intro i hi
    rw [show 32 = 1*32 by decide, down]
    exact (ha _ (by have := h.mono ht; omega)).trans (by decide)
  have hshift : digit (row k (t+1) >>> 32) p = value k (t+1) (p+1) := by
    rw [show 32 = 1*32 by decide, down, Nat.add_comm 1 p]
    rfl
  rw [value, row_step k ht, size, insert_low _ _ _ (Nat.lt_succ_of_le hp),
    average_digit clean clean' (Nat.lt_succ_of_le hp), hshift]
  rfl

theorem value_lt (h : Cuts k) {t : ℕ} (ht : t ≤ 512) (p : ℕ) (hp : p ≤ k t+1) :
    value k t p < limit := by
  induction ht using Nat.decreasingInduction generalizing p with
  | self =>
    rcases lt_or_eq_of_le hp with h'|rfl
    · rw [value_last (by omega)]
      decide
    · rw [value_hit h le_rfl]
      exact cash_lt h le_rfl
  | of_succ t ht ih =>
    rcases lt_or_eq_of_le hp with h'|rfl
    · rw [value_step_aux h ht ih (by omega)]
      have h₁ := ih p (by have := h.mono ht; omega)
      have h₂ := ih (p+1) (by have := h.mono ht; omega)
      omega
    · rw [value_hit h ht.le]
      exact cash_lt h ht.le

theorem value_step (h : Cuts k) {t p : ℕ} (ht : t < 512) (hp : p ≤ k t) :
    value k t p = (value k (t+1) p + value k (t+1) (p+1) + 1)/2 :=
  value_step_aux h ht (value_lt h ht) hp

theorem live_digit {t i : ℕ} (hi : i ≤ k t) :
    digit (live k t) i = value k t i :=
  digit_low _ _ (Nat.lt_succ_of_le hi)

theorem pushed (k : ℕ → ℕ) {t i : ℕ} (hi : i ≤ k t) (q : ℕ) :
    digit (live k t <<< (32*q)) i =
      if q ≤ i then value k t (i-q) else 0 := by
  rw [Nat.mul_comm 32 q]
  split
  · rename_i hq
    have hd := up (live k t) q (i-q)
    rw [Nat.add_sub_of_le hq, live_digit (by omega)] at hd
    exact hd
  · exact up_small _ (by omega)

theorem discard_digit (h : Cuts k) {t : ℕ} (ht : t ≤ 512) (q : ℕ)
    {p : ℕ} (hp : p ≤ k t) :
    digit (discard k t q) p = value k t p + if q ≤ p then value k t (p-q) else 0 := by
  rw [discard, digit_low _ _ (Nat.lt_succ_of_le hp), two_add, live_digit hp, pushed k hp]
  intro j hj
  rw [live_digit (hj.trans hp), pushed k (hj.trans hp)]
  have h₁ := value_lt h ht j (by omega)
  have h₂ := value_lt h ht (j-q) (by omega)
  unfold limit at h₁ h₂
  unfold base
  split <;> omega

theorem discard_clean (h : Cuts k) {t : ℕ} (ht : t ≤ 512) (q : ℕ) :
    Clean (discard k t q) (k t+1) := by
  intro i hi
  rw [discard_digit h ht q (by omega)]
  have h₁ := value_lt h ht i (by omega)
  have h₂ := value_lt h ht (i-q) (by omega)
  unfold limit at h₁ h₂
  unfold ATGExcursionDigits.guard
  split <;> omega

theorem arm_step (h : Cuts k) {t : ℕ} (ht : t < 512) (z : ℕ)
    (hp : shortcutOddCount t z ≤ k t) :
    value k (t+1) (shortcutOddCount (t+1) z) +
    value k (t+1) (shortcutOddCount (t+1) (z+2^t)) ≤
    2 * value k t (shortcutOddCount t z) := by
  have h0 := (expose t z 0).1
  have h1 := (expose t z 1).1
  simp only [mul_zero, add_zero, mul_one] at h0 h1
  have ho : Odd ((3:ℕ)^shortcutOddCount t z) := (by decide : Odd (3:ℕ)).pow
  rw [Nat.odd_iff] at ho
  rw [h0,h1,Nat.add_mod _ (3^_),ho,value_step h ht hp]
  rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[t] z) with he|he <;>
    rw [he] <;> norm_num <;> omega

theorem grade_le {t : ℕ} (z : ℕ) (v : ℕ) :
    shortcutOddCount (t+1) (z+2^t*v) ≤ shortcutOddCount t z + 1 := by
  rw [(expose t z v).1]
  omega

theorem pay_hit (h : Cuts k) {t z : ℕ} (ht : t ≤ 512) (he : Large 23 t z)
    (h₀ : shortcutOddCount t z ≤ k t+1) (h₁ : shortcutOddCount t (z+1) ≤ k t+1) :
    unit * charge t z ≤ value k t (shortcutOddCount t z) +
      value k t (shortcutOddCount t (z+1)) := by
  rw [Large, shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow] at he
  have hmax : k t < shortcutOddCount t z ∨ k t < shortcutOddCount t (z+1) := by
    rcases he with he|he
    · exact Or.inl (lt_of_not_ge fun g => (not_le.mpr he) ((h.below ht _).mpr g))
    · exact Or.inr (lt_of_not_ge fun g => (not_le.mpr he) ((h.below ht _).mpr g))
  have hprice : charge t z ≤ 2*k t+5 := by
    unfold charge orderPair
    split <;> dsimp only <;> exact (min_le_right _ _).trans (by omega)
  have hcash : unit * charge t z ≤ cash k t := by
    rw [cash, Nat.mul_comm unit]
    exact Nat.mul_le_mul_right _ hprice
  rcases hmax with hmax|hmax
  · rw [show shortcutOddCount t z = k t+1 by omega, value_hit h ht]
    omega
  · rw [show shortcutOddCount t (z+1) = k t+1 by omega, value_hit h ht]
    omega

theorem join {r a b x y u : ℕ} (h₀ : unit*a ≤ 2^r*x) (h₁ : unit*b ≤ 2^r*y)
    (hxy : x+y ≤ 2*u) : unit*(a+b) ≤ 2^(r+1)*u := by
  rw [Nat.mul_add, pow_succ, Nat.mul_assoc]
  exact (Nat.add_le_add h₀ h₁).trans (by rw [← Nat.mul_add]; gcongr)

theorem pay_both (h : Cuts k) {r t : ℕ} (ht : t+r = 512) (z : ℕ)
    (h₀ : shortcutOddCount t z ≤ k t+1) (h₁ : shortcutOddCount t (z+1) ≤ k t+1) :
    unit * cost r t z ≤ 2^r * (value k t (shortcutOddCount t z) +
      value k t (shortcutOddCount t (z+1))) := by
  induction r generalizing t z with
  | zero =>
    by_cases he : Large 23 t z
    · exact (Nat.mul_le_mul_left _ (cost_large he 0)).trans
        (by rw [pow_zero, one_mul, one_mul]; exact pay_hit h (by omega) he h₀ h₁)
    · rw [cost_zero, show toll t z = 0 from ite_eq_right fun g => he g.1.1,mul_zero]
      omega
  | succ r ih =>
    have ht' : t < 512 := by omega
    by_cases he : Large 23 t z
    · refine (Nat.mul_le_mul_left _ (cost_large he _)).trans ?_
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (pay_hit h ht'.le he h₀ h₁)
    have hp : shortcutOddCount t z ≤ k t ∧ shortcutOddCount t (z+1) ≤ k t := by
      rw [Large, shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow] at he
      exact ⟨(h.below ht'.le _).mp (le_of_not_gt fun g => he (.inl g)),
             (h.below ht'.le _).mp (le_of_not_gt fun g => he (.inr g))⟩
    have nex (x : ℕ) (hx : shortcutOddCount t x ≤ k t) (v : ℕ) :
        shortcutOddCount (t+1) (x+2^t*v) ≤ k (t+1)+1 :=
      (grade_le x v).trans (h.next ht' hx le_rfl)
    rw [cost_step _ _ _ he]
    refine join (ih (t := t+1) (by omega) z (by simpa using nex z hp.1 0)
      (by simpa using nex (z+1) hp.2 0))
        (ih (t := t+1) (by omega) (z+2^t) (by simpa using nex z hp.1 1)
          (by simpa [Nat.add_right_comm] using nex (z+1) hp.2 1)) ?_
    have ea := arm_step h ht' z hp.1
    have eb := arm_step h ht' (z+1) hp.2
    rw [show z+1+2^t = z+2^t+1 by omega] at eb
    omega

theorem pay_discard (h : Cuts k) {r t z P : ℕ} (ht : t+r = 512)
    {s : Shape} (fit : Fit s t z P) (hp : P ≤ k t) :
    unit * cost r t z ≤ 2^r * digit (discard k t s.q) P := by
  obtain ⟨x,y,o,hh,hp',ha,hb⟩ := fit
  rw [discard_digit h (by omega) _ hp, ite_eq_left (by omega : s.q ≤ P),
    show P-s.q = shortcutOddCount t x by omega, ← hp']
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [Nat.add_comm (value k t (shortcutOddCount t (x+1)))]
    exact pay_both h ht _ (by omega) (by omega)
  · exact pay_both h ht _ (by omega) (by omega)

end CollatzConjecture.ATGExcursionSolo

#print axioms CollatzConjecture.ATGExcursionSolo.Cuts.below
#print axioms CollatzConjecture.ATGExcursionSolo.Cuts.mono
#print axioms CollatzConjecture.ATGExcursionSolo.Cuts.next
#print axioms CollatzConjecture.ATGExcursionSolo.cash_lt
#print axioms CollatzConjecture.ATGExcursionSolo.row_end
#print axioms CollatzConjecture.ATGExcursionSolo.row_step
#print axioms CollatzConjecture.ATGExcursionSolo.value_hit
#print axioms CollatzConjecture.ATGExcursionSolo.value_last
#print axioms CollatzConjecture.ATGExcursionSolo.value_step_aux
#print axioms CollatzConjecture.ATGExcursionSolo.value_lt
#print axioms CollatzConjecture.ATGExcursionSolo.value_step
#print axioms CollatzConjecture.ATGExcursionSolo.live_digit
#print axioms CollatzConjecture.ATGExcursionSolo.pushed
#print axioms CollatzConjecture.ATGExcursionSolo.discard_digit
#print axioms CollatzConjecture.ATGExcursionSolo.discard_clean
#print axioms CollatzConjecture.ATGExcursionSolo.arm_step
#print axioms CollatzConjecture.ATGExcursionSolo.grade_le
#print axioms CollatzConjecture.ATGExcursionSolo.pay_hit
#print axioms CollatzConjecture.ATGExcursionSolo.join
#print axioms CollatzConjecture.ATGExcursionSolo.pay_both
#print axioms CollatzConjecture.ATGExcursionSolo.pay_discard
