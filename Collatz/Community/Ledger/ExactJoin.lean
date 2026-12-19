import Mathlib

/-!
# Exact joins for shortcut orbits

Words are written in inverse order, with true for an inverse odd step.
Their two checked portions may overlap. The integer defect and the formal
error are defined on all words, including those with no legal path.
-/

namespace CollatzConjecture.ExactJoin

variable {q R r k t : ℕ} {Δ : ℤ} {B : ℝ}

private theorem two_three : IsCoprime (2:ℤ) 3 := by
  exact ⟨-1,1,by norm_num⟩

/-- The arithmetic form of (5), with no assumptions on the word. -/
theorem zero_of_precision
    (initial : (3:ℤ)^(q+R) ∣ Δ) (terminal : (2:ℤ)^k ∣ Δ)
    (size : |(Δ:ℝ)| ≤ 2^t * 3^q * B)
    (precision : (2:ℝ)^t * B < 2^k * 3^R) : Δ = 0 := by
  by_contra h
  have both : (2:ℤ)^k * 3^(q+R) ∣ Δ := two_three.pow.mul_dvd terminal initial
  have dvd : (2:ℤ)^k * 3^(q+R) ∣ |Δ| := by
    rcases le_total 0 Δ with p | p
    · rwa [abs_of_nonneg p]
    · rw [abs_of_nonpos p]
      exact dvd_neg.mpr both
  have lo : (2:ℝ)^k * 3^(q+R) ≤ |(Δ:ℝ)| := by
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr h) dvd
  rw [pow_add] at lo
  linarith only [size,lo,mul_lt_mul_of_pos_right precision (by positivity : 0 < (3:ℝ)^q)]

def offset : List Bool → ℤ
  | [] => 0
  | b :: w => 2^w.length * (if b then 1 else 0) + (if b then 3 else 1) * offset w

def defect (m y : ℕ) (w : List Bool) : ℤ :=
  2^w.length * m - offset w - 3^(w.count true)*y

def step (y : ℕ) : ℕ := if y%2 = 0 then y/2 else (3*y+1)/2

/-- First n forward parities from y, in reverse order. -/
def itinerary : ℕ → ℕ → List Bool
  | 0, _ => []
  | n+1, y => itinerary n (step y) ++ [decide (y%2 = 1)]

def Run (m : ℕ) (w : List Bool) (y : ℕ) : Prop :=
  itinerary w.length y = w ∧ step^[w.length] y = m

variable {m y z : ℕ} {u v w : List Bool}

theorem offset_append (u v : List Bool) :
    offset (u++v) = 2^v.length * offset u + 3^(u.count true) * offset v := by
  induction u with
  | nil => simp [offset]
  | cons b u ih =>
    cases b <;> simp [offset,ih,pow_add]
    ring

theorem defect_append (m z y : ℕ) (u v : List Bool) :
    defect m y (u++v) =
      2^v.length * defect m z u + 3^(u.count true) * defect z y v := by
  simp only [defect,offset_append,List.length_append,List.count_append,pow_add]
  ring

private theorem single (y : ℕ) :
    defect (step y) y [decide (y%2 = 1)] = 0 := by
  by_cases p : y%2 = 1
  · simp [p,defect,offset,step]
    omega
  · have h : y%2 = 0 := by omega
    simp [defect,offset,step,h]
    omega

private theorem bit {b : Bool} (d : (2:ℤ) ∣ defect (step y) y [b]) :
    decide (y%2 = 1) = b := by
  obtain ⟨z,h⟩ := d
  cases b <;> simp [defect,offset] at h ⊢ <;> omega

/-- Exact affine equality is equivalent to the claimed forward orbit,
including the parity at every clock. -/
theorem zero_iff_run : defect m y w = 0 ↔ Run m w y := by
  induction w using List.reverseRecOn generalizing y with
  | nil => simp [defect,offset,Run,itinerary]
           omega
  | append_singleton u b ih =>
    have rep := defect_append m (step y) y u [b]
    simp only [List.length_singleton,pow_one] at rep
    have rwRun : Run m (u++[b]) y ↔
        Run m u (step y) ∧ decide (y%2 = 1) = b := by
      simp only [Run,List.length_append,List.length_singleton,itinerary,
        Function.iterate_succ_apply]
      constructor
      · rintro ⟨hc,he⟩
        have hj := congrArg List.getLast? hc
        have hb : decide (y%2 = 1) = b := by simpa using hj
        rw [hb] at hc
        exact ⟨⟨List.append_cancel_right hc,he⟩,hb⟩
      · rintro ⟨⟨hc,he⟩,hb⟩
        exact ⟨by rw [hc,hb],he⟩
    rw [rwRun,← ih,rep]
    constructor
    · intro h
      have d : (2:ℤ) ∣ 3^(u.count true)*defect (step y) y [b] :=
        ⟨-defect m (step y) u, by linarith only [h]⟩
      have co : IsCoprime (2:ℤ) (3^(u.count true)) := by
        simpa only [pow_one] using two_three.pow (m:=1) (n:=u.count true)
      have hb := bit (co.dvd_of_dvd_mul_left d)
      rw [← hb,single] at h
      exact ⟨by linarith only [h],hb⟩
    · rintro ⟨hz,hb⟩
      rw [← hb,single,hz]
      ring

theorem initial_dvd (split : w = u++v) (legal : Run m u z) :
    (3:ℤ)^(u.count true) ∣ defect m y w := by
  rw [split,defect_append m z y,zero_iff_run.mpr legal,mul_zero,zero_add]
  exact dvd_mul_right _ _

theorem terminal_dvd (split : w = u++v) (matchParity : itinerary v.length y = v) :
    (2:ℤ)^v.length ∣ defect m y w := by
  have legal : Run (step^[v.length] y) v y := ⟨matchParity,rfl⟩
  rw [split,defect_append m (step^[v.length] y) y,zero_iff_run.mpr legal,mul_zero,add_zero]
  exact dvd_mul_right _ _

/-- Initial and terminal checks on any two factorizations of the same word. -/
theorem join_of_size
    (checked : ∃ u v z, w = u++v ∧ u.count true = q+R ∧ Run m u z)
    (matched : ∃ u v, w = u++v ∧ v.length = k ∧ itinerary k y = v)
    (size : |(defect m y w:ℝ)| ≤ 2^t * 3^q * B)
    (precision : (2:ℝ)^t * B < 2^k * 3^R) : Run m w y := by
  obtain ⟨u,v,z,s,hc,p⟩ := checked
  obtain ⟨u',v',s',hl,f⟩ := matched
  apply zero_iff_run.mp
  apply zero_of_precision _ _ size precision
  · rw [← hc]
    exact initial_dvd s p
  · rw [← hl]
    apply terminal_dvd s'
    rwa [hl]

noncomputable section

def gain (q : ℕ) (w : List Bool) : ℝ :=
  3^(w.count true)*2^q / (2^w.length * 3^q)

def error (q : ℕ) (w : List Bool) : ℝ :=
  ((offset w:ℝ)+2^w.length)*2^q / (2^w.length * 3^q)

def ProperBound (q : ℕ) (w : List Bool) (Q : ℝ) : Prop :=
  ∀ (u v : List Bool) (b : Bool), w = u ++ b::v → gain q u < Q

theorem error_snoc (q : ℕ) (u : List Bool) (b : Bool) :
    error q (u++[b]) = error q u + if b then gain q u / 2 else 0 := by
  cases b <;> simp [error,gain,offset_append,offset,pow_succ] <;> field_simp
  ring

private theorem gain_early (early : w.count true ≤ q) :
    gain q w ≤ ((2:ℝ)/3)^(q-w.count true) := by
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (List.count_le_length (a:=true) (l:=w))
  calc
    gain q w ≤ (3:ℝ)^(w.count true)*2^q/(2^(w.count true)*3^q) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hp (by positivity))
    _ = ((2:ℝ)/3)^(q-w.count true) := by
      rw [div_pow,pow_sub₀ _ (by norm_num) early,pow_sub₀ _ (by norm_num) early]
      field_simp

variable {Q X : ℝ}

/-- The first q odds cost at most one in total. Each subsequent odd
costs at most half the upper bound for proper prefix gains. -/
theorem error_bound (proper : ProperBound q w Q) :
    0 ≤ error q w ∧
    error q w ≤ ((2:ℝ)/3)^(q-w.count true) + ((w.count true-q:ℕ):ℝ)*Q/2 := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [error,offset,div_pow]
    positivity
  | append_singleton u b ih =>
    have sub : ProperBound q u Q := by
      rintro v s a rfl
      exact proper v (s++[b]) a (by simp)
    obtain ⟨lo,hi⟩ := ih sub
    have endGain : gain q u < Q := proper u [] b rfl
    have gp : 0 < gain q u := by unfold gain; positivity
    rw [error_snoc]
    cases b with
    | false => simpa using And.intro lo hi
    | true =>
      simp only [ite_true,List.count_append,List.count_singleton,beq_self_eq_true]
      refine ⟨by positivity,?_⟩
      by_cases early : u.count true < q
      · have he : q-u.count true = q-(u.count true+1)+1 := by omega
        have ge := gain_early early.le
        rw [he,pow_succ] at ge hi
        rw [Nat.sub_eq_zero_of_le early.le] at hi
        rw [Nat.sub_eq_zero_of_le early]
        push_cast at hi ⊢
        linarith only [hi,ge]
      · have he : u.count true+1-q = u.count true-q+1 := by omega
        rw [he,Nat.sub_eq_zero_of_le (by omega : q ≤ u.count true + 1)]
        rw [Nat.sub_eq_zero_of_le (by omega : q ≤ u.count true)] at hi
        push_cast
        linarith only [hi,endGain]

/-- The relationship between the integer defect and the formal error. -/
theorem defect_eq (rise : 2^q*((m:ℝ)+1) = 3^q*X)
    (odds : w.count true = q+r) (len : w.length = q+t) :
    (defect m y w:ℝ) =
      2^t * 3^q * ((X - (3:ℝ)^r/2^t*y) - error q w) := by
  have hx : X = 2^q*((m:ℝ)+1)/3^q := by
    rw [eq_div_iff (by positivity),rise,mul_comm]
  unfold defect error
  push_cast
  rw [hx,len,odds,pow_add,pow_add]
  field_simp
  ring

theorem defect_bound (rise : 2^q*((m:ℝ)+1) = 3^q*X)
    (odds : w.count true = q+r) (len : w.length = q+t)
    (proper : ProperBound q w Q)
    (endpoint : 0 ≤ X - (3:ℝ)^r/2^t*y ∧ X - (3:ℝ)^r/2^t*y ≤ 1+(r:ℝ)*Q/2) :
    |(defect m y w:ℝ)| ≤ 2^t * 3^q * (1+(r:ℝ)*Q/2) := by
  obtain ⟨lo,hi⟩ := error_bound proper
  rw [odds,Nat.sub_eq_zero_of_le (by omega : q ≤ q+r),pow_zero,
    Nat.add_sub_cancel_left] at hi
  rw [defect_eq rise odds len,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^t*3^q)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_sub_le_iff]
  exact ⟨by linarith only [endpoint.2,lo],by linarith only [endpoint.1,hi]⟩

/-- Exact join from (4), (5), proper gains and two independent digit tests.
There is no ordering constraint on the two cuts. -/
theorem exact_join (rise : 2^q*((m:ℝ)+1) = 3^q*X)
    (odds : w.count true = q+r) (len : w.length = q+t)
    (proper : ProperBound q w Q)
    (endpoint : 0 ≤ X - (3:ℝ)^r/2^t*y ∧ X - (3:ℝ)^r/2^t*y ≤ 1+(r:ℝ)*Q/2)
    (checked : ∃ u v z, w = u++v ∧ u.count true = q+R ∧ Run m u z)
    (matched : ∃ u v, w = u++v ∧ v.length = k ∧ itinerary k y = v)
    (precision : (2:ℝ)^t * (1+(r:ℝ)*Q/2) < 2^k * 3^R) :
    itinerary w.length y = w ∧ step^[w.length] y = m :=
  join_of_size checked matched (defect_bound rise odds len proper endpoint) precision

end
end CollatzConjecture.ExactJoin
