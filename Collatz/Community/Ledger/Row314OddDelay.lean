import Collatz.Ledger.BasinDensityBridge
namespace CollatzConjecture.Row314OddDelay
open Function
set_option maxHeartbeats 130000


private theorem odd_step (m : ℕ) (pos : 0 < m) :
    shortcutStep (2*m-1) = 3*m-1 := by
  rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
  omega

/-- When the input is minus one modulo `2^k`, every shortcut in that
prefix stays above its positive starting input. -/
theorem odd_prefix (k m : ℕ) (pos : 0 < m) {j : ℕ} (hj : j ≤ k) :
    2^k*m-1 ≤ shortcutStep^[j] (2^k*m-1) := by
  induction k generalizing m j with
  | zero =>
    have eq : j = 0 := by omega
    subst j
    exact le_rfl
  | succ k ih =>
    cases j with
    | zero => exact le_rfl
    | succ j =>
      have pm : 0 < 2^k*m := Nat.mul_pos (by positivity) pos
      have start : 2^(k+1)*m-1 = 2*(2^k*m)-1 := by rw [pow_succ]; ring_nf
      have next : shortcutStep (2^(k+1)*m-1) = 2^k*(3*m)-1 := by
        rw [start, odd_step _ pm]; ring_nf
      rw [iterate_succ_apply, next]
      have le : 2^(k+1)*m-1 ≤ 2^k*(3*m)-1 := by
        rw [start]
        have eq : 2^k*(3*m) = 3*(2^k*m) := by ring
        rw [eq]
        omega
      exact le.trans (ih (3*m) (by omega) (Nat.le_of_succ_le_succ hj))

/-- Every lower cutoff still leaves an input in an odd-slope progression
whose shifted upper arm has the required power-of-two divisibility. -/
theorem progression_dvd (a s lower : ℕ) (odd : s%2=1) (k : ℕ) :
    ∃ t ≥ lower, 2^k ∣ a+s*t := by
  induction k with
  | zero => exact ⟨lower, le_rfl, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht, q, hq⟩ := ih
    by_cases eq : q%2=0
    · refine ⟨t,ht,q/2,?_⟩
      rw [hq,pow_succ, Nat.mul_assoc]
      congr 1
      omega
    · refine ⟨t+2^k,ht.trans (Nat.le_add_right t (2^k)),(q+s)/2,?_⟩
      have h : q+s = 2*((q+s)/2) := by omega
      calc
        a+s*(t+2^k) = (a+s*t) + 2^k*s := by ring
        _ = 2^k*(q+s) := by rw [hq, Nat.mul_add]
        _ = 2^(k+1)*((q+s)/2) := by rw [pow_succ, Nat.mul_assoc, ← h]


#print axioms odd_prefix
#print axioms progression_dvd
end CollatzConjecture.Row314OddDelay

namespace CollatzConjecture.Row314OddDelayAffine
open Function

private abbrev Chart := ℕ × ℕ
private def eval (a : Chart) (t : ℕ) : ℕ := a.1+a.2*t
private def advance (a : Chart) : Chart :=
  if a.1%2=0 then (a.1/2,a.2/2) else ((3*a.1+1)/2,(3*a.2)/2)

private theorem advance_sound (a : Chart) (evenSlope : a.2%2=0) (t : ℕ) :
    eval (advance a) t = shortcutStep (eval a t) := by
  obtain ⟨a,d⟩ := a
  change d%2=0 at evenSlope
  have slope : d=2*(d/2) := by omega
  have term : d*t=2*((d/2)*t) := by linear_combination slope*t
  have scaled : (3*d)/2=3*(d/2) := by omega
  simp only [eval,advance]
  by_cases h : a%2=0
  · have parity : Even (a+d*t) := Nat.even_iff.mpr (by rw [term]; omega)
    rw [ite_eq_left h, shortcutStep, ite_eq_left parity, term]
    change a/2+d/2*t = (a+2*(d/2*t))/2
    omega
  · have parity : ¬Even (a+d*t) := Nat.not_even_iff.mpr (by rw [term]; omega)
    rw [ite_eq_right h, shortcutStep, ite_eq_right parity, term]
    change (3*a+1)/2+(3*d/2)*t = (3*(a+2*(d/2*t))+1)/2
    rw [scaled, Nat.mul_assoc]
    omega

private def formAt : ℕ → Chart → Chart
  | 0, a => a
  | k+1, a => formAt k (advance a)

private def screened : ℕ → Chart → Chart → Bool
  | 0, a, c => decide (c.1≤a.1 ∧ c.2≤a.2)
  | k+1, a, c => decide (c.1≤a.1 ∧ c.2≤a.2 ∧ a.2%2=0) && screened k (advance a) c

private theorem pointwise {a c : Chart} (h₁ : c.1≤a.1) (h₂ : c.2≤a.2) (t : ℕ) :
    eval c t ≤ eval a t := Nat.add_le_add h₁ (Nat.mul_le_mul_right _ h₂)

private theorem screened_sound (k : ℕ) (a c : Chart) (test : screened k a c = true) (t : ℕ) :
    eval (formAt k a) t = shortcutStep^[k] (eval a t) ∧
    ∀ j ≤ k, eval c t ≤ shortcutStep^[j] (eval a t) := by
  induction k generalizing a with
  | zero =>
    have h : c.1≤a.1 ∧ c.2≤a.2 := of_decide_eq_true test
    refine ⟨rfl,?_⟩
    intro j hj
    have eq : j=0 := by omega
    subst j
    exact pointwise h.1 h.2 t
  | succ k ih =>
    change decide (c.1≤a.1 ∧ c.2≤a.2 ∧ a.2%2=0) && screened k (advance a) c = true at test
    obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨h₁,h₂,even⟩ : c.1≤a.1 ∧ c.2≤a.2 ∧ a.2%2=0 := of_decide_eq_true here
    obtain ⟨form,smaller⟩ := ih (advance a) rest
    have step := advance_sound a even t
    refine ⟨?_,?_⟩
    · rw [formAt,form,iterate_succ_apply,step]
    intro j hj
    cases j with
    | zero => exact pointwise h₁ h₂ t
    | succ j => rw [iterate_succ_apply,←step]; exact smaller j (Nat.le_of_succ_le_succ hj)

private abbrev a0 : Chart := (397652417,4586471424)
private abbrev terminal : Chart := (78548626,905969664)

/-- Exact constant prefix on the selected kept node 87 subchart. -/
theorem checked_prefix (t : ℕ) :
    shortcutStep^[21] (397652417+4586471424*t) = 302308276+3486784401*t ∧
    ∀ j ≤ 21, 78548626+905969664*t ≤ shortcutStep^[j] (397652417+4586471424*t) := by
  have check : screened 21 a0 terminal = true := by decide +kernel
  have form : formAt 21 a0 = (302308276,3486784401) := by decide +kernel
  have verified := screened_sound 21 a0 terminal check t
  rw [form] at verified
  exact ⟨verified.1.symm,verified.2⟩

#print axioms checked_prefix
end CollatzConjecture.Row314OddDelayAffine

namespace CollatzConjecture.Row314OddDelay
open Function
private theorem residue_of_shift (t : ℕ) (shifted : (601719781+t)%4294967296=0) :
    t%4294967296=3693247515 := by
  rw [Nat.add_mod, show 601719781%4294967296=601719781 by decide] at shifted
  set r := t%4294967296 with hr
  have small : r<4294967296 := Nat.mod_lt _ (by decide)
  obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero shifted
  have exactQuotient : q=1 := by omega
  rw [exactQuotient,Nat.mul_one] at hq
  omega

/-- For each proposed upper-arm clock cutoff, a chart point in the fixed
residue class has no shortcut image below its terminal through that cutoff. -/
theorem example_unbounded (k lower : ℕ) :
    ∃ t ≥ lower, t%2^32=3693247515 ∧
      ∀ j ≤ k, (78548626+905969664*t) ≤ shortcutStep^[j] (397652417+4586471424*t) := by
  obtain ⟨t, ht, m, hm⟩ := progression_dvd 302308277 3486784401 lower (by decide) (max k 32)
  have residue : (2^32 : ℕ) ∣ 302308277+3486784401*t := by
    refine (pow_dvd_pow 2 (le_max_right k 32)).trans ?_
    exact ⟨m,hm⟩
  obtain ⟨v,hv⟩ := residue
  have hm0 : (302308277+3486784401*t) % 4294967296 = 0 := by
    rw [hv]
    exact Nat.mul_mod_right _ _
  have hmul : ((302308277+3486784401*t)*3396732273)%4294967296=0 := by
    rw [Nat.mul_mod,hm0,zero_mul,Nat.zero_mod]
  rw [show (302308277+3486784401*t)*3396732273 =
    (601719781+t)+(239084540+2757570032*t)*4294967296 by ring,
    Nat.add_mul_mod_self_right] at hmul
  have restr : t % 2^32 = 3693247515 := by
    rw [show (2:ℕ)^32 = 4294967296 by decide]
    exact residue_of_shift t hmul
  have pos : 0 < m := by
    by_contra hz
    have zero : m = 0 := by omega
    rw [zero,Nat.mul_zero] at hm
    omega
  refine ⟨t,ht,restr,?_⟩
  intro j hj
  by_cases early : j ≤ 21
  · exact (Row314OddDelayAffine.checked_prefix t).2 j early
  have add : j = (j-21)+21 := by omega
  have contact : 302308276+3486784401*t = 2^(max k 32)*m-1 := by
    rw [← hm, Nat.add_comm 302308277 _, Nat.add_sub_assoc (by decide : 1≤302308277),
      show (302308277:ℕ)-1=302308276 by decide, Nat.add_comm (3486784401*t)]
  have at21 := (Row314OddDelayAffine.checked_prefix t).1.trans contact
  rw [add,iterate_add_apply,at21]
  have prefixBound : 78548626+905969664*t ≤ 302308276+3486784401*t :=
    Nat.add_le_add (by decide) (Nat.mul_le_mul_right t (by decide))
  have bound := prefixBound.trans_eq contact
  refine bound.trans (odd_prefix _ _ pos ?_)
  exact (Nat.sub_le _ _).trans (hj.trans (le_max_left k 32))

/-- The whole node-87 chart already has the companion-five and exact Foot
addresses. The prolonged all-odd refinement is needed only for the clock. -/
theorem checked_addresses (t : ℕ) :
    82+288*(153415+1769472*t) = 44183602+509607936*t ∧
    (153415+1769472*t)%8=7 ∧
    (153415+1769472*t)%32768=22343 ∧
    (153415+1769472*t)%8192=5959 ∧
    (44183602+509607936*t)%18874368=6434866 := by
  refine ⟨by ring,?_,?_,?_,?_⟩ <;> omega

#print axioms checked_addresses
#print axioms example_unbounded
end CollatzConjecture.Row314OddDelay
