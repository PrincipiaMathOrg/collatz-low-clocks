import Collatz.Community.Ledger.WideTotal
import Collatz.Community.Ledger.ContactCore

/-!
# Stopping at the first strict gain crossing

The residual path starts just after the q-th inverse odd step. Its
initial gain is 2^(-a), where a counts the doubles already spent.
-/

namespace CollatzConjecture.WideStop
open RiseShadow CrossLog

noncomputable def gain (a : ℕ) (w : List Bool) : ℝ :=
  (3:ℝ)^w.count true / 2^(a+w.length)

private theorem step (a : ℕ) (w : List Bool) (b : Bool) :
    gain a (w ++ [b]) ≤ 3/2 * gain a w := by
  have eq : gain a (w ++ [b]) = (3:ℝ)^([b].count true) / 2 * gain a w := by
    simp only [gain, List.count_append, List.length_append, List.length_singleton,
      ← Nat.add_assoc, pow_add, pow_one]
    ring
  rw [eq]
  apply mul_le_mul_of_nonneg_right _ (by unfold gain; positivity)
  cases b <;> norm_num

private def Below (a : ℕ) (w : List Bool) (T : ℝ) : Prop :=
  ∀ j ≤ w.length, gain a (w.take j) ≤ T

private theorem extend {a : ℕ} {w : List Bool} {b : Bool} {T : ℝ}
    (prev : Below a w T) (last : gain a (w ++ [b]) ≤ T) :
    Below a (w ++ [b]) T := by
  intro j hj
  rcases eq_or_lt_of_le hj with rfl|lt
  · rwa [List.take_length]
  · simp only [List.length_append, List.length_singleton] at lt
    have le := Nat.le_of_lt_succ lt
    rw [List.take_append_of_le_length le]
    exact prev j le

private def Choice (a x : ℕ) (w : List Bool) (T : ℝ) : Prop :=
  Below a w T ∨ ∃ v z t, w = v ++ t ∧ Run x v z ∧ T < gain a v ∧ Below a v (3/2*T)

private theorem next {a x y : ℕ} {w : List Bool} {b : Bool} {T : ℝ}
    (ih : Choice a x w T) (path : Run x (w ++ [b]) y) : Choice a x (w ++ [b]) T := by
  rcases ih with prev | ⟨v,z,t,eq,ok⟩
  · rcases le_or_gt (gain a (w ++ [b])) T with le|lt
    · exact Or.inl (extend prev le)
    have last := prev w.length le_rfl
    rw [List.take_length] at last
    have larger : T ≤ 3/2*T :=
      le_mul_of_one_le_left ((show 0 ≤ gain a w by unfold gain; positivity).trans last)
        (by norm_num)
    exact Or.inr ⟨_,y,[],by simp,path,lt,
      extend (fun j hj => (prev j hj).trans larger)
        ((step a w b).trans (mul_le_mul_of_nonneg_left last (by norm_num)))⟩
  · exact Or.inr ⟨v,z,t ++ [b],by simp [eq],ok⟩

private theorem first {a x y : ℕ} {w : List Bool} {T : ℝ}
    (high : 1 ≤ T) (path : Run x w y) : Choice a x w T := by
  induction path with
  | nil =>
    left
    intro j _
    simp only [List.take_nil, gain, List.length_nil, List.count_nil, pow_zero, Nat.add_zero]
    exact (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)).trans high
  | double prior ih => exact next ih (.double prior)
  | inverseOdd prior edge ih => exact next ih (.inverseOdd prior edge)

/-- The threshold controls all doubles, including the ones before the split. -/
theorem budget {a : ℕ} {w : List Bool} {s : ℝ} (high : (2:ℝ)^s < gain a w) :
    ((a + w.count false : ℕ):ℝ) ≤ beta * w.count true - s := by
  rw [gain, lt_div_iff₀ (by positivity)] at high
  have h := Real.log_lt_log (by positivity) high
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
    Real.log_pow, Real.log_pow, ← List.count_false_add_count_true w, Nat.cast_add,
    Nat.cast_add] at h
  rw [Nat.cast_add, beta, lam, sub_mul, one_mul, div_mul_eq_mul_div, le_sub_iff_add_le,
    le_sub_iff_add_le, le_div_iff₀ (Real.log_pos (by norm_num))]
  linarith only [h]

/-- Use the first crossing if one exists. Otherwise keep the full paid path. -/
theorem stop {a M x y : ℕ} {w : List Bool} {ε : ℝ} (nonneg : 0 ≤ ε)
    (path : Run x w y) (more : M < w.count true) (paid : 1 < gain a w) :
    ∃ v z, Run x v z ∧ v.count true ≤ w.count true ∧ 1 < gain a v ∧
      (v.count true ≤ M → ((a+v.count false:ℕ):ℝ) ≤ beta * v.count true - ε*M) ∧
      (∀ j ≤ v.length, (3:ℝ)^((v.take j).count true) ≤
        2^(beta+ε*(M:ℝ))*2^(a+j)) := by
  have threshold : 1 ≤ (2:ℝ)^(ε*(M:ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
  have cap {v : List Bool} (h : Below a v (3/2 * 2^(ε*(M:ℝ)))) (j : ℕ) (hj : j ≤ v.length) :
      (3:ℝ)^((v.take j).count true) ≤ 2^(beta+ε*(M:ℝ))*2^(a+j) := by
    have le := h j hj
    rw [gain, List.length_take_of_le hj, div_le_iff₀ (by positivity)] at le
    rwa [Real.rpow_add (by norm_num : (0:ℝ)<2), WideRecords.beta_power]
  rcases first (a := a) threshold path with all | ⟨v,z,t,eq,run,high,bound⟩
  · refine ⟨w,y,path,le_rfl,paid,fun h => (more.not_ge h).elim,cap ?_⟩
    intro j hj
    exact (all j hj).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  · refine ⟨v,z,run,?_,threshold.trans_lt high,fun _ => budget high,cap bound⟩
    rw [eq, List.count_append]
    exact Nat.le_add_right _ _

#print axioms stop
end CollatzConjecture.WideStop

/-!
# Padding a paid inverse path with terminal doubles

The final gain permits padding up to the binary logarithm of 3^r.
The extra letters leave the odd count unchanged and increase only
the denominator of each new prefix gain.
-/

namespace CollatzConjecture.WidePad
open RiseShadow CrossLog

noncomputable def size (r : ℕ) : ℕ := Nat.log 2 (3^r)

theorem scale (r : ℕ) :
    (2:ℤ)^(size r) ≤ 3^r ∧ (3:ℤ)^r < 2^(size r + 1) := by
  have lo : (2:ℕ)^(size r) ≤ 3^r := Nat.pow_log_le_self 2 (by positivity)
  have hi : (3:ℕ)^r < 2^(size r + 1) := Nat.lt_pow_succ_log_self (by decide) _
  exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩

theorem small {M r : ℕ} (cap : (r:ℝ) ≤ 1.355*M) : size r ≤ 3*M := by
  have bound : 2*r ≤ 3*M := by
    have h : 2*(r:ℝ) ≤ 3*M := by linarith only [cap, Nat.cast_nonneg (α := ℝ) M]
    exact_mod_cast h
  apply le_trans _ bound
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    (2:ℕ)^(size r) ≤ 3^r := Nat.pow_log_le_self 2 (by positivity)
    _ ≤ (2^2)^r := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*r) := (pow_mul ..).symm

private theorem doubles {x y : ℕ} {w : List Bool} (path : Run x w y) (n : ℕ) :
    ∃ z, Run x (w ++ List.replicate n false) z := by
  induction n with
  | zero => exact ⟨y, by simpa using path⟩
  | succ n ih =>
    obtain ⟨z, prev⟩ := ih
    rw [List.replicate_succ', ← List.append_assoc]
    exact ⟨2*z, prev.double⟩

theorem pad {M a r x y : ℕ} {w : List Bool} {ε : ℝ}
    (path : Run x w y) (odds : w.count true = r)
    (paid : (2:ℝ)^(a+w.length) < 3^r)
    (cap : ∀ j ≤ w.length, (3:ℝ)^((w.take j).count true) ≤
      2^(beta+ε*(M:ℝ))*2^(a+j)) :
    ∃ v z, Run x v z ∧ v.count true = r ∧ a+v.length = size r ∧
      (∀ j ≤ v.length, (3:ℝ)^((v.take j).count true) ≤
        2^(beta+ε*(M:ℝ))*2^(a+j)) := by
  have space : a+w.length ≤ size r := by
    apply Nat.le_log_of_pow_le (by decide)
    exact_mod_cast paid.le
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le space
  obtain ⟨z, run⟩ := doubles path n
  refine ⟨_, z, run, ?_, ?_, ?_⟩
  · simp [List.count_replicate, odds]
  · rw [List.length_append, List.length_replicate, ← Nat.add_assoc, ← hn]
  · intro j _
    have count : ((w ++ List.replicate n false).take j).count true =
        (w.take j).count true := by simp [List.take_append, List.count_replicate]
    rw [count]
    rcases le_total j w.length with hj | hj
    · exact cap j hj
    · have last := cap w.length le_rfl
      rw [List.take_length] at last
      rw [List.take_of_length_le hj]
      exact last.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left hj a)) (by positivity))

#print axioms scale
#print axioms small
#print axioms pad
end CollatzConjecture.WidePad

/-!
# Encoding the displacement before a residual run

The first a digits store d in binary, including leading zeroes. Only the
remaining ordinary letters contribute to the power of three.
-/

namespace CollatzConjecture.WideEncode
open RiseShadow FitsWindowDeterminant

variable {H a d u u' x x' y y' : ℕ} {D w : List Bool}

theorem bits_exists (hd : d < 2^a) :
    ∃ D : List Bool, D.length = a ∧ WidePrefix.bits D = (d : ℤ) := by
  induction a generalizing d with
  | zero =>
    rw [pow_zero] at hd
    exact ⟨[], rfl, by simp [WidePrefix.bits, show d = 0 by omega]⟩
  | succ a ih =>
    rw [pow_succ] at hd
    by_cases small : d < 2^a
    · obtain ⟨D, len, val⟩ := ih small
      exact ⟨false :: D, by simp [len], by rw [WidePrefix.bits, val]⟩
    · obtain ⟨D, len, val⟩ := ih (d := d - 2^a) (by omega)
      refine ⟨true :: D, by simp [len], ?_⟩
      rw [WidePrefix.bits, len, val]
      exact_mod_cast (show 2^a + (d - 2^a) = d by omega)

theorem run_offset (run : Run x w y) :
    (2:ℤ)^w.length * x = offset w + 3^w.count true * y := by
  induction run with
  | nil => simp [offset]
  | @double w y _ ih =>
    simp [offset_append, offset, pow_succ]
    linear_combination 2 * ih
  | @inverseOdd w y z _ edge ih =>
    have step : 2*(y:ℤ)+2 = 3*((z:ℤ)+1) := by exact_mod_cast edge
    simp [offset_append, offset, pow_succ]
    linear_combination 2 * ih + 3^w.count true * step

/-- A fixed string of artificial digits can be used for every tail
starting from the same displacement equation. -/
theorem legal (run : Run x w y) (eq : x+1+d = 2^(H+a)*u)
    (len : D.length = a) (val : WidePrefix.bits D = (d:ℤ)) :
    (3:ℤ)^w.count true ∣ 2^(H+(a+w.length))*(u:ℤ) -
      (2^w.length + CrossWord.off a (D ++ w)) := by
  have e : (x:ℤ)+1+d = 2^(H+a)*(u:ℤ) := by exact_mod_cast eq
  have aug : CrossWord.off a (D ++ w) = 2^w.length * (d:ℤ) + offset w := by
    rw [CrossWord.off, ← len, List.take_left, List.drop_left, val,
      List.length_append, Nat.add_sub_cancel_left]
  refine ⟨(y:ℤ), ?_⟩
  rw [aug, ← Nat.add_assoc, pow_add]
  linear_combination run_offset run - 2^w.length * e

theorem encode (run : Run x w y) (eq : x+1+d = 2^(H+a)*u) (hd : d < 2^a) :
    ∃ D : List Bool, D.length = a ∧ WidePrefix.bits D = (d:ℤ) ∧
      (3:ℤ)^w.count true ∣ 2^(H+(a+w.length))*(u:ℤ) -
        (2^w.length + CrossWord.off a (D ++ w)) := by
  obtain ⟨D, len, val⟩ := bits_exists hd
  exact ⟨D, len, val, legal run eq len val⟩

/-- Fixing the displacement and residual word fixes one trit of the
lift per ordinary odd letter, independently of the two endpoints. -/
theorem lift_mod (run : Run x w y) (run' : Run x' w y')
    (eq : x+1+d = 2^(H+a)*u) (eq' : x'+1+d = 2^(H+a)*u') :
    u ≡ u' [MOD 3^w.count true] := by
  have h := ((RiseCode.tail_mod run run').add_right 1).add_right d
  rw [eq, eq'] at h
  exact Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left (w.count true)).pow_right (H+a)) h

#print axioms encode
#print axioms lift_mod

end CollatzConjecture.WideEncode

namespace CollatzConjecture.WideData
open CrossLog CrossWord RiseShadow Function

/-- The supported positive lifts from the all-height question. -/
def Supported (C : ℝ) (M u : ℕ) : Prop :=
  0 < u ∧ u < 3^M ∧ ∃ m mq q j y : ℕ, m+1 = 2^(4*M+82)*u ∧ q ≤ 4*M+82 ∧
    2^q*(mq+1)=3^q*(m+1) ∧ 5308443*y ≤ 4*m+2 ∧ shortcutStep^[j] y = mq ∧
    M < shortcutOddCount j y-q ∧ ((shortcutOddCount j y-q:ℕ):ℝ) ≤ C*M

def Early (ε : ℝ) (M r b a u : ℕ) : Prop :=
  u < 3^M ∧ r ≤ M ∧ a ≤ b ∧ (b:ℝ) ≤ beta*r-ε*M ∧
    ∃ (w : List Bool) (d x y : ℕ), w.count true = r ∧ w.count false = b-a ∧
      d < 2^a ∧ x+1+d = 2^(4*M+82+a)*u ∧ Run x w y

def Late (C ε : ℝ) (M h p a u : ℕ) : Prop :=
  0 < u ∧ u < 3^M ∧ 0 < h ∧ ((M+h:ℕ):ℝ) ≤ C*M ∧ a ≤ p ∧ M+p ≤ WidePad.size (M+h) ∧
    ∃ v : List Bool, v.length = WidePad.size (M+h) ∧ cnt a v = M+h ∧ cnt a (v.take (M+p)) = M ∧
      (3:ℤ)^(M+h) ∣ 2^(4*M+82+v.length)*(u:ℤ)-(2^(v.length-a)+off a v) ∧
      (∀ j ≤ (v.drop a).length, (3:ℝ)^((v.drop a).take j).count true ≤
        2^(beta+ε*(M:ℝ))*2^(a+j))

end CollatzConjecture.WideData

/-!
# Extract the stopped path from one genuine meeting

The meeting clock, endpoint, and height are discarded after obtaining
the lift congruence. No bound on the clock is used.
-/
namespace CollatzConjecture.WideData
open CrossLog RiseShadow WideStop

theorem prepare {C ε P ρ : ℝ} {M u : ℕ} (pl : CrossPlan.Plan C ε P ρ)
    (large : 100 ≤ M) (paid : Supported C M u) :
    ∃ (a d x y : ℕ) (w : List Bool),
      d < 2^a ∧ x+1+d=2^(4*M+82+a)*u ∧ Run x w y ∧
      (w.count true:ℝ) ≤ C*M ∧ 1 < gain a w ∧
      (w.count true ≤ M → ((a+w.count false:ℕ):ℝ) ≤ beta*w.count true-ε*M) ∧
      (∀ j ≤ w.length, (3:ℝ)^((w.take j).count true) ≤ 2^(beta+ε*(M:ℝ))*2^(a+j)) := by
  obtain ⟨hu,_,m,mq,q,j,y,height,_,rise,price,hit,lo,hi⟩ := paid
  obtain ⟨v,path,odds⟩ := RiseCount.reversePath j y
  rw [hit] at path
  rw [← odds] at lo hi
  have large' : 1 ≤ M := by omega
  have bound : 2*(v.count true-q) ≤ 3*M := by
    have b := hi.trans (mul_le_mul_of_nonneg_right pl.high (Nat.cast_nonneg M))
    exact_mod_cast (show 2*((v.count true-q:ℕ):ℝ) ≤ 3*M by
      linarith only [b,Nat.cast_nonneg (α := ℝ) M])
  have fee := (ReferencePrice.excessPrice (r:=v.count true-q)
    height hu rise path (by omega) bound large').mp price
  obtain ⟨q',mq',x,b,t,_,rise',head,cnt,front,tail,tc,dc⟩ :=
    ReferenceCancel.cancel rise path (by omega)
  have reach := (transfer_cleared (m:=m) head (by rw [cnt];exact rise')).mp front
  have eq : x+1+RiseShadow.dist b = 2^(4*M+82+b.count false)*u := by
    rw [reach.2,height,add_comm (4*M+82),pow_add 2 (b.count false),mul_assoc]
  have nice : 1 < gain (b.count false) t := by
    rw [gain,lt_div_iff₀ (by positivity),one_mul]
    have pow : (2:ℕ)^(b.count false+t.length) < 3^t.count true := by
      have len : b.count false+t.length = v.count true-q+v.count false := by
        have := List.count_true_add_count_false t
        omega
      rw [len,tc]
      have positive : 0 < (2:ℕ)^(v.count true-q+v.count false) := by positivity
      omega
    exact_mod_cast pow
  obtain ⟨w,z,run,le,f,early,cap⟩ := WideStop.stop pl.positive tail (by omega : M < t.count true) nice
  refine ⟨b.count false,_,x,z,w,reach.1.bound,eq,run,?_,f,early,cap⟩
  exact le_trans (by exact_mod_cast (le.trans_eq tc)) hi

theorem early_size {M a : ℕ} {w : List Bool} (low : w.count true ≤ M)
    (paid : 1 < gain a w) : a+w.count false ≤ 3*M := by
  have pay : (2:ℕ)^(a+w.length) < 3^w.count true := by
    rw [gain,lt_div_iff₀ (by positivity),one_mul] at paid
    exact_mod_cast paid
  have power : (3:ℕ)^w.count true ≤ 2^(2*M) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 3) low).trans (Nat.pow_le_pow_left (by decide) _)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (pay.trans_le power)
  have := List.count_true_add_count_false w
  omega

#print axioms prepare
end CollatzConjecture.WideData

namespace CollatzConjecture.WideData
open CrossWord

/-- Pad the paid run and mark the prefix through its M-th ordinary odd.
The prefix parameter p counts both the artificial digits and the doubles
in this ordinary prefix. -/
theorem make {C ε : ℝ} {M a u d x y : ℕ} {w : List Bool}
    (pos : 0 < u) (lt : u < 3^M) (hd : d < 2^a)
    (eq : x+1+d = 2^(4*M+82+a)*u) (run : RiseShadow.Run x w y)
    (more : M < w.count true) (bound : (w.count true:ℝ) ≤ C*M) (high : C ≤ 1.355)
    (paid : 1 < WideStop.gain a w)
    (cap : ∀ j ≤ w.length, (3:ℝ)^((w.take j).count true) ≤
      2^(CrossLog.beta+ε*(M:ℝ))*2^(a+j)) :
    ∃ h ≤ 3*M, ∃ p ≤ 3*M, a ≤ 3*M ∧ Late C ε M h p a u := by
  obtain ⟨h, hr⟩ := Nat.exists_eq_add_of_le more.le
  rw [hr] at bound
  have small := WidePad.small (bound.trans (mul_le_mul_of_nonneg_right high
    (Nat.cast_nonneg M)))
  rw [WideStop.gain, lt_div_iff₀ (by positivity), one_mul, hr] at paid
  obtain ⟨v, z, path, odds, size, limits⟩ := WidePad.pad run hr paid cap
  obtain ⟨D, len, _, legal⟩ := WideEncode.encode path eq hd
  obtain ⟨s, t, _, split, mark, _, _⟩ := RiseCount.split_run path
    (show M ≤ v.count true by omega)
  have digits : (D ++ v).drop a = v := by rw [← len, List.drop_left]
  have width : M + (a+s.count false) = (D ++ s).length := by
    rw [List.length_append, len, ← List.count_true_add_count_false s, mark]
    omega
  have fits : M + (a+s.count false) ≤ WidePad.size (M+h) := by
    rw [width, ← size, split, List.length_append, List.length_append, len]
    omega
  have total : v.count true ≤ v.length := List.count_le_length
  refine ⟨h, by omega, a+s.count false, by omega, by omega, pos, lt, by omega,
    bound, by omega, fits, D ++ v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, len, size]
  · rw [cnt, digits, odds]
  · rw [cnt, split, ← List.append_assoc, width, List.take_left,
      ← len, List.drop_left, mark]
  · rw [List.length_append, len, Nat.add_sub_cancel_left, ← odds]
    exact legal
  · rw [digits]
    exact limits

#print axioms make
end CollatzConjecture.WideData

/-!
# Counting the lifts with an early gain crossing

Choose one residual path for each lift. At fixed word and displacement,
the odd steps determine the remainder of the lift modulo 3^r. Its
quotient by 3^r then identifies the lift.
-/

namespace CollatzConjecture.WideData
open Finset

theorem small {C ε P ρ : ℝ} {M r b a : ℕ} {U : Finset ℕ}
    (pl : CrossPlan.Plan C ε P ρ) (all : ∀ u ∈ U, Early ε M r b a u) :
    (U.card:ℝ) ≤ (3:ℝ)^(ρ*(M:ℝ)) := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · rw [card_empty, Nat.cast_zero]
    positivity
  obtain ⟨_,hr,hab,gain,_⟩ := all i hi
  choose! w d x y hw using fun u hu => (all u hu).2.2.2.2
  apply WideEarlyCount.count (code := w) pl hr hab gain
  · intro u hu
    rw [← List.count_true_add_count_false (w u), (hw u hu).1, (hw u hu).2.1]
  · exact fun u hu => (hw u hu).2.1.le
  intro t _
  have size : (U.filter fun u => w u = t).card ≤
      (range (2^a) ×ˢ range (3^(M-r))).card := by
    apply card_le_card_of_injOn (fun u => (d u, u / 3^r))
    · intro u hu
      have h := (mem_filter.mp hu).1
      refine mem_product.mpr ⟨mem_range.mpr (hw u h).2.2.1, mem_range.mpr ?_⟩
      change u / 3^r < 3^(M-r)
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hr]
      exact (all u h).1
    · intro u hu v hv same
      obtain ⟨hu,wu⟩ := mem_filter.mp hu
      obtain ⟨hv,wv⟩ := mem_filter.mp hv
      have de : d u = d v := congrArg Prod.fst same
      have qe : u / 3^r = v / 3^r := congrArg Prod.snd same
      obtain ⟨odd,_,_,eu,ru⟩ := hw u hu
      obtain ⟨_,_,_,ev,rv⟩ := hw v hv
      rw [← de] at ev
      rw [wv, ← wu] at rv
      have rem := WideEncode.lift_mod ru rv eu ev
      rw [odd] at rem
      have eq := Nat.mod_add_div u (3^r)
      rw [show u % 3^r = v % 3^r from rem, qe, Nat.mod_add_div] at eq
      exact eq.symm
  simpa only [card_product, card_range] using size

#print axioms small
end CollatzConjecture.WideData

/-!
# Counting distinct late lifts for a fixed triple

Choose a single padded word for each lift. The prefix through the M-th
ordinary odd step identifies the lift, so passing to the chosen words
preserves cardinality in both cases of the count.
-/

namespace CollatzConjecture.WideData
open CrossLog CrossWord Finset

variable {C ε P ρ : ℝ} {M h p a : ℕ} {U : Finset ℕ}

/-- The h remaining odd steps require at least h positions after the prefix. -/
private theorem late_gap {v : List Bool} (hm : 100 ≤ M) (long : 0.6405*(M:ℝ) < p)
    (full : M+p ≤ WidePad.size (M+h)) (len : v.length = WidePad.size (M+h))
    (odds : cnt a v = M+h) (cut : cnt a (v.take (M+p)) = M) : 2 ≤ h := by
  have whole := cnt_append a (v.take (M+p)) (v.drop (M+p))
  rw [List.take_append_drop, odds, cut] at whole
  have suffix : cnt (a-(v.take (M+p)).length) (v.drop (M+p)) ≤
      (v.drop (M+p)).length := by
    unfold cnt
    exact List.count_le_length.trans (by rw [List.length_drop]; omega)
  rw [List.length_drop,len] at suffix
  have inside : M+h ≤ WidePad.size (M+h) := by omega
  have bound := CrossScale.doubles (C := 1) (M := M+h)
    (WidePad.scale (M+h)).1 inside (by rw [one_mul])
  rw [mul_one] at bound
  exact WidePlaces.gap hm long ((Nat.cast_le.mpr
    (show p ≤ WidePad.size (M+h) - (M+h) by omega)).trans bound)

theorem large (pl : CrossPlan.Plan C ε P ρ) (hm : 100 ≤ M)
    (all : ∀ u ∈ U, Late C ε M h p a u) :
    (U.card:ℝ) ≤ (1 + 27*(3*(M:ℝ)+1)^6 + 75*M*(3*M+1))*(3:ℝ)^(ρ*(M:ℝ)) := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨u₀,hu₀⟩
  · rw [card_empty,Nat.cast_zero]
    positivity
  obtain ⟨_,_,_,budget,ap,full,_⟩ := all u₀ hu₀
  choose! v spec using fun i hi => (all i hi).2.2.2.2.2.2
  have small (i : ℕ) (hi : i ∈ U) : 0 < (i:ℤ) ∧ (i:ℤ) < 3^M :=
    ⟨by exact_mod_cast (all i hi).1, by exact_mod_cast (all i hi).2.1⟩
  have space (i : ℕ) (hi : i ∈ U) : M+p ≤ (v i).length :=
    full.trans_eq (spec i hi).1.symm
  have pref : (U : Set ℕ).InjOn (fun i => (v i).take (M+p)) := by
    intro i hi j hj eq
    have l := spec i hi
    have r := spec j hj
    have same := CrossUnique.lift (l.1.trans r.1.symm) (space i hi)
      (small i hi).1 (small i hi).2 (small j hj).1 (small j hj).2
      l.2.2.2.1 r.2.2.2.1 l.2.2.1 eq
    exact_mod_cast same
  rw [add_assoc 1]
  rcases le_or_gt (p:ℝ) (0.6405*(M:ℝ)) with short | long
  · have false_le (i : ℕ) (hi : i ∈ U) : ((v i).take (M+p)).count false ≤ p := by
      have sum := List.count_true_add_count_false ((v i).take (M+p))
      rw [List.length_take_of_le (space i hi)] at sum
      have odds := congrArg (List.count true) (List.take_append_drop a ((v i).take (M+p)))
      rw [List.count_append] at odds
      have cut := (spec i hi).2.2.1
      unfold cnt at cut
      omega
    have est := CrossShort.short pref
      (fun i hi => List.length_take_of_le (space i hi)) false_le short
    refine est.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      (mul_le_mul_of_nonneg_right pl.minimum (Nat.cast_nonneg M))).trans ?_)
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  · have inj : (U : Set ℕ).InjOn v := by
      intro i hi j hj eq
      exact pref hi hj (congrArg (List.take (M+p)) eq)
    let back := fun w => Int.ofNat (Function.invFunOn v (U : Set ℕ) w)
    have recover (i : ℕ) (hi : i ∈ U) : back (v i) = (i:ℤ) :=
      congrArg (fun j : ℕ => (j:ℤ)) (inj.leftInvOn_invFunOn hi)
    obtain ⟨len,odds,cut,_⟩ := spec u₀ hu₀
    have gap := late_gap hm long full len odds cut
    have g : WideGroup.Group C ε (U.image v) (4*M+82) (WidePad.size (M+h)) a M h p back := by
      refine ⟨hm,pl.high,gap,budget,(WidePad.scale _).1,(WidePad.scale _).2,long,ap,full,
        ?_,?_,?_,?_,?_,?_,?_⟩
      · intro w hw
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
        exact (spec i hi).1
      · intro w hw
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
        exact (spec i hi).2.1
      · intro w hw
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
        exact (spec i hi).2.2.1
      · intro w hw
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
        rw [recover i hi]
        exact small i hi
      · intro w hw
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
        rw [recover i hi]
        exact (spec i hi).2.2.2.1
      · intro w hw
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
        exact (spec i hi).2.2.2.2
      · intro w hw z hz eq
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
        rw [recover i hi,recover j hj] at eq
        exact congrArg v (by exact_mod_cast eq : i = j)
    have est := WideTotal.long g pl
    rw [card_image_of_injOn inj] at est
    exact est.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))

#print axioms large

end CollatzConjecture.WideData

/-!
# Subcritical power saving for paid lifts at all heights

This is a count of distinct positive lifts. The cost of choosing a
height or a clock does not appear in the count. It is essential that the
excess odd count be above M and at most C M.
-/
namespace CollatzConjecture.WideAll
open WideData Finset CrossPlan

variable {C ε P ρ : ℝ} {M u : ℕ} {U : Finset ℕ}

private theorem classify (pl : Plan C ε P ρ) (hm : 100 ≤ M)
    (paid : Supported C M u) :
    (∃ r ≤ 3*M, ∃ b ≤ 3*M, ∃ a ≤ 3*M, Early ε M r b a u) ∨
    (∃ h ≤ 3*M, ∃ p ≤ 3*M, ∃ a ≤ 3*M, Late C ε M h p a u) := by
  obtain ⟨a,d,x,y,w,hd,eq,path,paid',high,early,cap⟩ := prepare pl hm paid
  rcases le_or_gt (w.count true) M with low|more
  · have b := early_size low high
    exact Or.inl ⟨_,by omega,_,b,a,by omega,paid.2.1,low,by omega,early low,w,d,x,y,
      rfl,by omega,hd,eq,path⟩
  · obtain ⟨h,hh,p,hp,ha,late⟩ := make paid.1 paid.2.1 hd eq path more paid' pl.high high cap
    exact Or.inr ⟨h,hh,p,hp,a,ha,late⟩

private theorem triple {B : ℝ} {T : Finset ℕ} (A : ℕ → ℕ → ℕ → ℕ → Prop)
    (hit : ∀ v ∈ T, ∃ r ≤ 3*M, ∃ b ≤ 3*M, ∃ a ≤ 3*M, A r b a v)
    (count : ∀ r b a, ∀ W : Finset ℕ, (∀ v ∈ W, A r b a v) → (W.card:ℝ) ≤ B) :
    (T.card:ℝ) ≤ (3*(M:ℝ)+1)^3 * B := by
  let I := range (3*M+1)
  let K := I ×ˢ I ×ˢ I
  let R := fun z : ℕ × ℕ × ℕ => A z.1 z.2.1 z.2.2
  have cover : ∀ v ∈ T, ∃ k ∈ K, R k v := by
    intro v hv
    obtain ⟨r,hr,b,hb,a,ha,mem⟩ := hit v hv
    exact ⟨(r,b,a),by simp only [K,I,mem_product,mem_range]; omega,mem⟩
  have size : (K.card:ℝ) = (3*(M:ℝ)+1)^3 := by
    simp only [K,I,card_product,card_range]
    push_cast
    ring
  rw [← size]
  exact WideTotal.cover R cover (fun k _ W _ hw => count k.1 k.2.1 k.2.2 W hw)

private theorem polynomial (m : ℝ) (hm : 0 ≤ m) :
    (3*m+1)^3 + (3*m+1)^3*(1+27*(3*m+1)^6+75*m*(3*m+1)) ≤
      100*(3*m+1)^9 := by
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem general (pl : Plan C ε P ρ) (all : ∀ u ∈ U, Supported C M u) :
    (U.card:ℝ) ≤ 100*(3*(M:ℝ)+1)^9*(3:ℝ)^(ρ*(M:ℝ)) := by
  classical
  by_cases hm : 100 ≤ M
  · let first := fun u => ∃ r ≤ 3*M, ∃ b ≤ 3*M, ∃ a ≤ 3*M, Early ε M r b a u
    have small_part := triple (M:=M) (T:=U.filter first) (B:=(3:ℝ)^(ρ*(M:ℝ)))
      (Early ε M) (fun _ hu => (mem_filter.mp hu).2)
      (fun _ _ _ _ h => WideData.small pl h)
    have big_part := triple (M:=M) (T:=U.filter fun x => ¬ first x)
      (B:=(1+27*(3*(M:ℝ)+1)^6+75*M*(3*M+1))*(3:ℝ)^(ρ*(M:ℝ))) (Late C ε M)
      (fun _ hu => (classify pl hm (all _ (mem_filter.mp hu).1)).resolve_left (mem_filter.mp hu).2)
      (fun _ _ _ _ h => WideData.large pl hm h)
    have both := add_le_add small_part big_part
    rw [← Nat.cast_add,card_filter_add_card_filter_not,← mul_assoc,← add_mul] at both
    exact both.trans (mul_le_mul_of_nonneg_right (polynomial _ (Nat.cast_nonneg M)) (by positivity))
  · have sub : U ⊆ range (3^M) := fun u hu => mem_range.mpr (all u hu).2.1
    have le := card_le_card sub
    rw [card_range] at le
    have m : (M:ℝ) ≤ 100 := by exact_mod_cast (show M ≤ 100 by omega)
    have exp : (M:ℝ) ≤ 1+ρ*M := by
      linarith only [m,mul_le_mul_of_nonneg_right pl.minimum (Nat.cast_nonneg M)]
    have pref : (3:ℝ) ≤ 100*(3*(M:ℝ)+1)^9 := by
      have := one_le_pow₀ (show (1:ℝ) ≤ 3*M+1 by simp) (n:=9)
      linarith
    have power := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) exp
    rw [Real.rpow_natCast,Real.rpow_add (by norm_num : (0:ℝ)<3),Real.rpow_one] at power
    exact (show (U.card:ℝ) ≤ (3:ℝ)^M by exact_mod_cast le).trans
      (power.trans (mul_le_mul_of_nonneg_right pref (by positivity)))

theorem uniform (lo : 1 < C) (hi : C < critical) (all : ∀ u ∈ U, Supported C M u) :
    (U.card:ℝ) ≤ 100*(3*(M:ℝ)+1)^9*(3:ℝ)^((1-(critical-C)^2/400)*(M:ℝ)) := by
  obtain ⟨_,_,plan⟩ := CrossUniform.uniform lo hi
  exact general plan all

theorem at_135 (all : ∀ u ∈ U, Supported 1.35 M u) :
    (U.card:ℝ) ≤ 100*(3*(M:ℝ)+1)^9*(3:ℝ)^(0.999996*(M:ℝ)) :=
  general CrossRow.row all

#print axioms general
#print axioms uniform
#print axioms at_135
end CollatzConjecture.WideAll
