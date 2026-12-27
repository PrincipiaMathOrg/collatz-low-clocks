import Collatz.Community.Ledger.ExactJoin

/-!
# Two disjoint checked ends of a shortcut word

For an inverse word A ++ U ++ B, remove the two checked runs.
Only the length, odd count and offset of the middle U remain.
-/

namespace CollatzConjecture.JoinMiddle
open ExactJoin

variable {m x z y q R k n p b : ℕ} {A U B : List Bool}

/-- The target N depends on the two states and the shape of the middle. -/
def target (x z n p : ℕ) : ℤ := 2^n * x - 3^p * z

/-- Equation (2) with the measured exponents. -/
theorem factor (initial : Run m A x) (terminal : Run z B y) (U : List Bool) :
    defect m y (A++U++B) = 2^B.length * 3^(A.count true) *
      (target x z U.length (U.count true) - offset U) := by
  rw [defect_append m z y (A++U) B,zero_iff_run.mpr terminal,
    defect_append m x z A U,zero_iff_run.mpr initial]
  unfold target defect
  ring

theorem factor_count (initial : Run m A x) (terminal : Run z B y)
    (start : A.count true = q+R) (finish : B.length = k)
    (length : U.length = n) (odds : U.count true = p) :
    defect m y (A++U++B) = 2^k * 3^(q+R) * (target x z n p - offset U) := by
  rw [factor initial terminal,start,finish,length,odds]

/-- A prescribed middle succeeds precisely when its offset is the target. -/
theorem exact_iff (initial : Run m A x) (terminal : Run z B y) (U : List Bool) :
    Run m (A++U++B) y ↔ target x z U.length (U.count true) = offset U := by
  rw [← zero_iff_run,factor initial terminal,mul_eq_zero,
    or_iff_right (by positivity),sub_eq_zero]

theorem middle_iff (initial : Run m A x) (terminal : Run z B y) (U : List Bool) :
    Run m (A++U++B) y ↔ Run x U z := by
  rw [exact_iff initial terminal,← zero_iff_run]
  unfold target defect
  constructor <;> intro h <;> linarith only [h]

theorem gain_append (q : ℕ) (A U : List Bool) :
    gain q (A++U) = gain q A * 3^(U.count true) / 2^U.length := by
  simp only [gain,List.count_append,List.length_append,pow_add]
  field_simp

/-- Equation (1) before dividing by the initial gain.
The absolute reference X and final gain G cancel. -/
theorem energy_eq {g h : ℝ} (X G : ℝ) (x y z : ℕ)
    (next : h = g * 3^p / 2^n) :
    (X-G*y) - (X-g*x) - (h*z-G*y) = g/2^n * (target x z n p:ℝ) := by
  rw [next,target]
  push_cast
  field_simp
  ring

private theorem integer_small {d : ℤ} : |(d:ℝ)| < 1 ↔ d = 0 := by
  constructor
  · intro h
    have small : |d| < 1 := by exact_mod_cast h
    rw [abs_lt] at small
    omega
  · rintro rfl
    norm_num

/-- Strict tolerance after removing the two checked energies and
the formal middle contribution. -/
theorem tolerance_iff (initial : Run m A x) (terminal : Run z B y)
    (U : List Bool) {g h : ℝ} (X G : ℝ) (pos : 0 < g)
    (next : h = g * 3^(U.count true) / 2^U.length) :
    Run m (A++U++B) y ↔
      |(X-G*y) - (X-g*x) - (h*z-G*y) - g*(offset U:ℝ)/2^U.length| <
        g/2^U.length := by
  have hp : 0 < g/2^U.length := by positivity
  rw [exact_iff initial terminal,energy_eq X G x y z next,
    mul_div_right_comm,← mul_sub,abs_mul,abs_of_pos hp,← Int.cast_sub]
  rw [← sub_eq_zero,← integer_small]
  exact (mul_lt_mul_iff_right₀ hp).symm.trans (by rw [mul_one])

/-- Extremal offsets over all words of a prescribed shape. -/
theorem bounds (U : List Bool) :
    3^(U.count true) - 2^(U.count true) ≤ offset U ∧
    offset U ≤ 2^(U.count false) * (3^(U.count true) - 2^(U.count true)) := by
  induction U with
  | nil => simp [offset]
  | cons a u ih =>
    have len : u.length = u.count true + u.count false :=
      (List.count_true_add_count_false u).symm
    have power := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2)
      (List.count_le_length (l:=u) (a:=true))
    have nonneg := mul_nonneg (by positivity : (0:ℤ) ≤ 2^(u.count false))
      (sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 2)
        (by norm_num : (2:ℤ) ≤ 3) (u.count true)))
    cases a with
    | false =>
      simp [offset,pow_succ]
      exact ⟨by linarith only [ih.1],by linarith only [ih.2,nonneg]⟩
    | true =>
      simp [offset,pow_succ]
      constructor
      · linarith only [ih.1,power]
      · rw [len,pow_add]
        linarith only [ih.2]

/-- Equation (3) for a successful join. -/
theorem necessary (initial : Run m A x) (terminal : Run z B y)
    (odds : U.count true = p) (doubles : U.count false = b)
    (joined : Run m (A++U++B) y) :
    3^p - 2^p ≤ target x z (p+b) p ∧
      target x z (p+b) p ≤ 2^b * (3^p - 2^p) := by
  rw [← odds,← doubles,List.count_true_add_count_false,
    (exact_iff initial terminal U).mp joined]
  exact bounds U

/-- Parity of the offset detects the last letter. -/
theorem last_letter (u : List Bool) (a : Bool) :
    (2:ℤ) ∣ offset (u++[a]) ↔ a = false := by
  have hp : Odd ((3:ℤ)^(u.count true)) := Odd.pow (by norm_num)
  obtain ⟨k,hk⟩ := hp
  rw [offset_append]
  cases a <;> simp [offset]
  omega

/-- At fixed length and odd count the offset determines the whole word. -/
theorem unique {u v : List Bool} (len : u.length = v.length)
    (odds : u.count true = v.count true) (same : offset u = offset v) : u = v := by
  induction u using List.reverseRecOn generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | append_singleton u a ih =>
    cases v using List.reverseRecOn with
    | nil => simp at len
    | append_singleton v c =>
      have ac : a = c := by
        have h : a = false ↔ c = false := by
          rw [← last_letter u,← last_letter v,same]
        cases a <;> cases c <;> simp at h ⊢
      subst c
      rw [List.count_append,List.count_append] at odds
      have cnt := Nat.add_right_cancel odds
      rw [offset_append,offset_append,cnt] at same
      simp only [List.length_singleton,pow_one] at same
      have tail := ih (v:=v) (by simpa using len) cnt (by omega)
      rw [tail]

/-- Two successful middles with the same length and odd count coincide. -/
theorem join_unique {V : List Bool} (initial : Run m A x) (terminal : Run z B y)
    (len : U.length = V.length) (odds : U.count true = V.count true)
    (first : Run m (A++U++B) y) (second : Run m (A++V++B) y) : U = V := by
  apply unique len odds
  rw [← (exact_iff initial terminal U).mp first,← (exact_iff initial terminal V).mp second,
    len,odds]

theorem doubles_offset (b : ℕ) : offset (List.replicate b false) = 0 := by
  induction b with
  | zero => simp [offset]
  | succ b ih => simp [List.replicate_succ,offset,ih]

theorem odds_offset (p : ℕ) : offset (List.replicate p true) = 3^p - 2^p := by
  induction p with
  | zero => simp [offset]
  | succ p ih =>
    simp [List.replicate_succ,offset,ih,pow_succ]
    ring

theorem minimum (p b : ℕ) :
    offset (List.replicate b false ++ List.replicate p true) = 3^p-2^p := by
  simp [offset_append,doubles_offset,odds_offset,List.count_replicate]

theorem maximum (p b : ℕ) :
    offset (List.replicate p true ++ List.replicate b false) = 2^b*(3^p-2^p) := by
  simp [offset_append,doubles_offset,odds_offset]

/-- Equality cases include p = 0 and b = 0. -/
theorem extremal (odds : U.count true = p) (doubles : U.count false = b) :
    (offset U = 3^p-2^p ↔ U = List.replicate b false ++ List.replicate p true) ∧
    (offset U = 2^b*(3^p-2^p) ↔ U = List.replicate p true ++ List.replicate b false) := by
  have length : U.length = p+b := by
    rw [← List.count_true_add_count_false U,odds,doubles]
  constructor
  · rw [← minimum p b]
    exact ⟨fun eq => unique (by simp [length,add_comm])
      (by simp [odds,List.count_replicate]) eq,congrArg offset⟩
  · rw [← maximum p b]
    exact ⟨fun eq => unique (by simp [length])
      (by simp [odds,List.count_replicate]) eq,congrArg offset⟩

theorem lower_iff (initial : Run m A x) (terminal : Run z B y)
    (p b : ℕ) :
    Run m (A ++ (List.replicate b false ++ List.replicate p true) ++ B) y ↔
      target x z (p+b) p = 3^p-2^p := by
  rw [exact_iff initial terminal,minimum]
  simp [List.count_replicate,add_comm]

theorem upper_iff (initial : Run m A x) (terminal : Run z B y)
    (p b : ℕ) :
    Run m (A ++ (List.replicate p true ++ List.replicate b false) ++ B) y ↔
      target x z (p+b) p = 2^b*(3^p-2^p) := by
  rw [exact_iff initial terminal,maximum]
  simp [List.count_replicate]

/-- Swapping adjacent DI to ID increases the offset by a known amount. -/
theorem interchange (u v : List Bool) :
    offset (u ++ [true,false] ++ v) =
      offset (u ++ [false,true] ++ v) + 3^(u.count true)*2^v.length := by
  simp [offset_append,offset,pow_add]
  ring

/-- Anything above the minimum is at least a full first gap higher. -/
theorem lower_gap (U : List Bool) :
    offset U = 3^(U.count true) - 2^(U.count true) ∨
    3^(U.count true) - 2^(U.count true) + 2^(U.count true-1) ≤ offset U := by
  induction U with
  | nil => simp [offset]
  | cons a u ih =>
    cases a with
    | false => simpa [offset] using ih
    | true =>
      have step : offset (true::u) = 2^u.length + 3*offset u := by simp [offset]
      rw [show (true::u).count true = u.count true + 1 by simp,
        Nat.add_sub_cancel,pow_succ,pow_succ,step]
      have len := List.count_true_add_count_false u
      obtain ⟨lo,hi⟩ := bounds u
      by_cases none : u.count false = 0
      · left
        rw [none,pow_zero] at hi
        rw [show u.length = u.count true by omega]
        linarith only [lo,hi]
      · right
        have large := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2)
          (by omega : u.count true + 1 ≤ u.length)
        rw [pow_succ] at large
        linarith only [lo,large]

/-- Anything below the maximum is at least a full last gap lower. -/
theorem upper_gap (U : List Bool) :
    offset U = 2^(U.count false) * (3^(U.count true) - 2^(U.count true)) ∨
    offset U + 2^(U.count false-1)*3^(U.count true-1) ≤
      2^(U.count false)*(3^(U.count true)-2^(U.count true)) := by
  induction U with
  | nil => simp [offset]
  | cons a u ih =>
    have len := List.count_true_add_count_false u
    obtain ⟨lo,hi⟩ := bounds u
    cases a with
    | false =>
      rw [show (false::u).count true = u.count true by simp,
        show (false::u).count false = u.count false+1 by simp,
        Nat.add_sub_cancel,pow_succ]
      have step : offset (false::u) = offset u := by simp [offset]
      rw [step]
      by_cases none : u.count true = 0
      · left
        rw [none] at hi lo ⊢
        norm_num at hi lo ⊢
        omega
      · right
        have gap : (3:ℤ)^(u.count true-1) ≤ 3^(u.count true)-2^(u.count true) := by
          obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero none
          rw [eq,Nat.succ_sub_one,pow_succ,pow_succ]
          linarith only [pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 2)
            (by norm_num : (2:ℤ) ≤ 3) j]
        linarith only [hi,mul_le_mul_of_nonneg_left gap
          (by positivity : (0:ℤ) ≤ 2^(u.count false))]
    | true =>
      rw [show (true::u).count true = u.count true+1 by simp,
        show (true::u).count false = u.count false by simp,
        Nat.add_sub_cancel,pow_succ,pow_succ]
      have step : offset (true::u) = 2^u.length + 3*offset u := by simp [offset]
      rw [step,← len,pow_add]
      rcases ih with eq | gap
      · left
        rw [eq]
        ring
      · by_cases none : u.count true = 0
        · rw [none] at lo hi gap
          norm_num at lo hi gap
          linarith only [lo,gap,show (0:ℤ) < 2^(u.count false-1) by positivity]
        · right
          have triple : (3:ℤ)^u.count true =
              3^(u.count true-1)*3 := by
            rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ u.count true)]
          linarith only [gap,congrArg ((2:ℤ)^(u.count false-1) * ·) triple]

/-- Explicit second-smallest word for p+1 odds and b+1 doubles. -/
theorem lower_second (p b : ℕ) :
    ∃ U : List Bool, U.count true = p+1 ∧ U.count false = b+1 ∧
      offset U = 3^(p+1)-2^(p+1) + 2^p := by
  refine ⟨List.replicate b false ++ [true,false] ++ List.replicate p true,?_,?_,?_⟩
  · simp [List.count_replicate]
  · simp [List.count_replicate]
  · simp [offset_append,offset,odds_offset,doubles_offset,List.count_replicate,pow_succ]
    ring

/-- Explicit second-largest word for p+1 odds and b+1 doubles. -/
theorem upper_second (p b : ℕ) :
    ∃ U : List Bool, U.count true = p+1 ∧ U.count false = b+1 ∧
      offset U = 2^(b+1)*(3^(p+1)-2^(p+1)) - 2^b*3^p := by
  refine ⟨List.replicate p true ++ [false,true] ++ List.replicate b false,?_,?_,?_⟩
  · simp [List.count_replicate]
  · simp [List.count_replicate]
  · simp [offset_append,offset,odds_offset,doubles_offset,pow_succ]
    ring

end CollatzConjecture.JoinMiddle

/-!
# Exact membership when one letter occurs just once

Both equivalences concern unrestricted words. For prescribed checked
ends the target is fixed. Any separate gain constraints still apply.
-/

namespace CollatzConjecture.JoinSingle
open ExactJoin JoinMiddle

private theorem constant_word {s : List Bool} {a : Bool} (ha : s.count a = 0) :
    s = List.replicate s.length (!a) := by
  refine List.eq_replicate_iff.mpr ⟨rfl,?_⟩
  intro b hb
  have h : b ≠ a := fun e => List.count_eq_zero.mp ha (e ▸ hb)
  cases b <;> cases a <;> simp_all

private theorem split {u : List Bool} {a : Bool} (one : u.count a = 1) :
    ∃ i j : ℕ, u = List.replicate i (!a) ++ [a] ++ List.replicate j (!a) := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (by omega : 0 < u.count a))
  simp only [List.count_append,List.count_cons_self] at one
  refine ⟨s.length,t.length,?_⟩
  rw [← constant_word (by omega : s.count a = 0),
    ← constant_word (by omega : t.count a = 0),List.append_assoc]
  rfl

def attainable (p b : ℕ) (N : ℤ) :=
  ∃ u : List Bool, u.count true = p ∧ u.count false = b ∧ offset u = N

theorem one_I (b : ℕ) (N : ℤ) :
    attainable 1 b N ↔ ∃ h ≤ b, N = 2^h := by
  have calcI (i j : ℕ) :
      offset (List.replicate i false ++ [true] ++ List.replicate j false) = 2^j := by
    simp [offset_append,offset,doubles_offset,List.count_replicate]
  constructor
  · rintro ⟨u,hu,hb,rfl⟩
    obtain ⟨i,j,rfl⟩ := split hu
    simp at hb
    exact ⟨j,by omega,calcI i j⟩
  · rintro ⟨j,hj,rfl⟩
    refine ⟨List.replicate (b-j) false ++ [true] ++ List.replicate j false,
      by simp [List.count_replicate],?_,calcI _ _⟩
    simp [Nat.sub_add_cancel hj]

theorem one_D (p : ℕ) (N : ℤ) :
    attainable p 1 N ↔ ∃ h ≤ p, N = 3^p-2^(p+1)+2^(p-h)*3^h := by
  have calcD (i j : ℕ) :
      offset (List.replicate i true ++ [false] ++ List.replicate j true) =
        3^(i+j)-2^(i+j+1)+2^j*3^i := by
    simp [offset_append,offset,odds_offset,pow_succ,pow_add]
    ring
  constructor
  · rintro ⟨u,hp,hu,rfl⟩
    obtain ⟨i,j,rfl⟩ := split hu
    simp at hp
    refine ⟨i,by omega,?_⟩
    rw [show p-i=j by omega,← hp]
    exact calcD i j
  · rintro ⟨i,hi,rfl⟩
    refine ⟨List.replicate i true ++ [false] ++ List.replicate (p-i) true,
      ?_,by simp [List.count_replicate],?_⟩
    · simp [Nat.add_sub_of_le hi]
    · rw [calcD,Nat.add_sub_of_le hi]

theorem exists_middle {A B : List Bool} {m x z y : ℕ}
    (initial : Run m A x) (terminal : Run z B y) (p b : ℕ) :
    (∃ U : List Bool, U.count true = p ∧ U.count false = b ∧ Run m (A++U++B) y) ↔
      attainable p b (target x z (p+b) p) := by
  simp only [attainable,exact_iff initial terminal]
  apply exists_congr
  intro U
  apply and_congr_right
  intro hp
  apply and_congr_right
  intro hb
  rw [← List.count_true_add_count_false U,hp,hb,eq_comm]

end CollatzConjecture.JoinSingle

/-!
# Reading an inverse word from the low bits of its offset

With equal odd counts the k lowest bits encode exactly the last k
letters. For a fixed shape the remaining first letter is forced, so
n-1 bits suffice. This is optimal for each shape having both letters.
-/

namespace CollatzConjecture.JoinCount
open ExactJoin JoinMiddle

variable {u v : List Bool} {a c : Bool} {k n p : ℕ}

/-- Remove a matched final letter and cancel one power of two. -/
theorem cancel_last (odds : u.count true = v.count true) (a : Bool) (k : ℕ) :
    offset (u++[a]) ≡ offset (v++[a]) [ZMOD (2:ℤ)^(k+1)] ↔
    offset u ≡ offset v [ZMOD (2:ℤ)^k] := by
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,offset_append,offset_append,odds,
    List.length_singleton,pow_one,add_sub_add_right_eq_sub,← mul_sub,pow_succ',
    mul_dvd_mul_iff_left (by norm_num : (2:ℤ) ≠ 0)]

/-- One low bit recovers the last letter without any count hypothesis. -/
theorem read_last (same : offset (u++[a]) ≡ offset (v++[c]) [ZMOD (2:ℤ)^(k+1)]) :
    a = c := by
  have first : offset (u++[a]) ≡ offset (v++[c]) [ZMOD 2] :=
    Int.ModEq.of_dvd (dvd_pow_self _ (by omega : k+1 ≠ 0)) same
  have h := first.dvd_iff
  rw [last_letter,last_letter] at h
  cases a <;> cases c <;> simp at h ⊢

/-- No equality of lengths is needed for the suffix equivalence. -/
theorem suffix_iff (odds : u.count true = v.count true)
    (ku : k ≤ u.length) (kv : k ≤ v.length) :
    offset u ≡ offset v [ZMOD (2:ℤ)^k] ↔
    u.drop (u.length-k) = v.drop (v.length-k) := by
  induction k generalizing u v with
  | zero => simp [Int.modEq_iff_dvd]
  | succ k ih =>
    cases u using List.reverseRecOn with
    | nil => simp at ku
    | append_singleton u a =>
      cases v using List.reverseRecOn with
      | nil => simp at kv
      | append_singleton v c =>
        simp only [List.length_append,List.length_singleton,Nat.succ_le_succ_iff] at ku kv
        simp only [List.length_append,List.length_singleton,Nat.succ_sub_succ,
          List.drop_append_of_le_length (Nat.sub_le _ _)]
        have step (eq : a = c) :
            offset (u++[a]) ≡ offset (v++[c]) [ZMOD (2:ℤ)^(k+1)] ↔
            u.drop (u.length-k) = v.drop (v.length-k) := by
          subst c
          rw [List.count_append,List.count_append] at odds
          have cnt := Nat.add_right_cancel odds
          exact (cancel_last cnt a k).trans (ih cnt ku kv)
        constructor
        · intro h
          have eq := read_last h
          rw [(step eq).mp h,eq]
        · intro h
          have lengths : (u.drop (u.length-k)).length = (v.drop (v.length-k)).length := by
            rw [List.length_drop,List.length_drop]
            omega
          obtain ⟨he,ht⟩ := List.append_inj h lengths
          exact (step (by simpa using ht)).mpr he

/-- All n low bits determine a word of length n and known odd count. -/
theorem full_iff (lu : u.length = n) (lv : v.length = n)
    (odds : u.count true = v.count true) :
    offset u ≡ offset v [ZMOD (2:ℤ)^n] ↔ u = v := by
  rw [suffix_iff odds lu.ge lv.ge,lu,lv,Nat.sub_self,List.drop_zero,List.drop_zero]

/-- The initial letter is forced by the remaining count. -/
theorem short_iff (lu : u.length = n) (lv : v.length = n)
    (odds : u.count true = v.count true) :
    offset u ≡ offset v [ZMOD (2:ℤ)^(n-1)] ↔ u = v := by
  rw [suffix_iff odds (by omega) (by omega)]
  constructor
  · intro h
    cases u with
    | nil =>
      have e : v = [] := List.length_eq_zero_iff.mp (lv.trans lu.symm)
      exact e.symm
    | cons a u =>
      cases v with
      | nil => simp at lu lv; omega
      | cons c v =>
        rw [lu,lv,show n-(n-1) = 1 by simp at lu; omega] at h
        change u = v at h
        subst v
        cases a <;> cases c <;> simp at odds ⊢
  · rintro rfl
    rfl

/-- The shorter modulus is optimal for all mixed shapes. Prefixes
ID and DI attain the very last possible coincidence of low bits. -/
theorem sharp (p b : ℕ) :
    ∃ u v : List Bool, u.length = p+b+2 ∧ v.length = p+b+2 ∧
      u.count true = p+1 ∧ v.count true = p+1 ∧ u ≠ v ∧
      offset u = offset v + 2^(p+b) ∧
      offset u ≡ offset v [ZMOD (2:ℤ)^(p+b)] := by
  let w := List.replicate p true ++ List.replicate b false
  have len : w.length = p+b := by simp [w]
  have cnt : w.count true = p := by simp [w,List.count_replicate]
  have eq : offset ([true,false]++w) = offset ([false,true]++w) + 2^(p+b) := by
    simpa [len] using interchange [] w
  refine ⟨[true,false]++w,[false,true]++w,?_,?_,?_,?_,by simp,eq,?_⟩
  · simp [len]
  · simp [len]
  · simp [cnt]
  · simp [cnt]
  · rw [Int.modEq_iff_dvd,eq]
    exact ⟨-1,by ring⟩

/-- All length-n inverse words with exactly p inverse odd steps. -/
def words : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _+1 => ∅
  | n+1, 0 => (words n 0).image (false :: ·)
  | n+1, p+1 => (words n p).image (true :: ·) ∪ (words n (p+1)).image (false :: ·)

theorem mem_words : u ∈ words n p ↔ u.length = n ∧ u.count true = p := by
  induction n generalizing p u with
  | zero => cases p <;> cases u <;> simp [words]
  | succ n ih =>
    cases u with
    | nil => cases p <;> simp [words]
    | cons a u => cases a <;> cases p <;> simp [words,ih]

private theorem head_injective (a : Bool) : Function.Injective (List.cons a) := by
  intro x y h
  simpa using h

theorem card_words (n p : ℕ) : (words n p).card = n.choose p := by
  induction n generalizing p with
  | zero => cases p <;> simp [words]
  | succ n ih =>
    cases p with
    | zero => rw [words,Finset.card_image_of_injective _ (head_injective false),ih]; simp
    | succ p =>
      have sep : Disjoint ((words n p).image (true :: ·))
          ((words n (p+1)).image (false :: ·)) := by
        rw [Finset.disjoint_left]
        intro w first second
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp first
        simp at second
      rw [words,Finset.card_union_of_disjoint sep,
        Finset.card_image_of_injective _ (head_injective true),
        Finset.card_image_of_injective _ (head_injective false),
        ih,ih,Nat.choose_succ_succ]

theorem card_residues (n p : ℕ) :
    ((words n p).image fun u => offset u % (2:ℤ)^(n-1)).card = n.choose p := by
  rw [← card_words,Finset.card_image_iff.mpr]
  intro u hu v hv eq
  obtain ⟨lu,cu⟩ := mem_words.mp hu
  obtain ⟨lv,cv⟩ := mem_words.mp hv
  exact (short_iff lu lv (cu.trans cv.symm)).mp eq

/-- All words in one inhabited class modulo 2^k arise by changing
only the first n-k letters, preserving their number of odds. -/
theorem fiber (lv : v.length = n) (cv : v.count true = p) (hk : k ≤ n) :
    (words n p).filter (fun u => offset u % (2:ℤ)^k = offset v % (2:ℤ)^k) =
      (words (n-k) ((v.take (n-k)).count true)).image (· ++ v.drop (n-k)) := by
  have total : (v.take (n-k)).count true + (v.drop (n-k)).count true = p := by
    rw [← List.count_append,List.take_append_drop,cv]
  ext u
  rw [Finset.mem_filter,mem_words,Finset.mem_image]
  constructor
  · rintro ⟨⟨lu,cu⟩,eq⟩
    have suffix := (suffix_iff (cu.trans cv.symm) (hk.trans lu.ge) (hk.trans lv.ge)).mp eq
    rw [lu,lv] at suffix
    refine ⟨u.take (n-k),mem_words.mpr ⟨?_,?_⟩,?_⟩
    · rw [List.length_take,lu,min_eq_left (Nat.sub_le _ _)]
    · apply Nat.add_right_cancel (m:=(v.drop (n-k)).count true)
      rw [total,← suffix,← List.count_append,List.take_append_drop,cu]
    · rw [← suffix,List.take_append_drop]
  · rintro ⟨s,h,rfl⟩
    obtain ⟨ls,cs⟩ := mem_words.mp h
    have len : (s ++ v.drop (n-k)).length = n := by
      rw [List.length_append,ls,List.length_drop,lv]
      omega
    have cnt : (s ++ v.drop (n-k)).count true = p := by
      rw [List.count_append,cs,total]
    refine ⟨⟨len,cnt⟩,?_⟩
    apply (suffix_iff (cnt.trans cv.symm) (hk.trans len.ge) (hk.trans lv.ge)).mpr
    rw [len,lv,← ls,List.drop_left]

theorem card_fiber (lv : v.length = n) (cv : v.count true = p) (hk : k ≤ n) :
    ((words n p).filter (fun u => offset u % (2:ℤ)^k = offset v % (2:ℤ)^k)).card =
      (n-k).choose ((v.take (n-k)).count true) := by
  rw [fiber lv cv hk,Finset.card_image_of_injective _ (by
    intro x y eq
    exact List.append_cancel_right eq), card_words]

end CollatzConjecture.JoinCount

/-!
# Fewer bits when the left state is known

The low b-1 bits distinguish words of a fixed shape (p,b) that are legal
at the same x. A candidate in the interval need not itself be attainable.
We give a separate sufficient test in that case.
-/

namespace CollatzConjecture.JoinMixed
open ExactJoin JoinMiddle JoinCount

variable {u v s : List Bool} {p b n k x y z : ℕ} {a c : ℤ}

private theorem narrow (modulus : ℤ) (eq : a ≡ c [ZMOD modulus])
    (lo : a - c < modulus) (hi : c - a < modulus) : a = c := by
  rcases lt_trichotomy a c with lt|same|gt
  · exact (hi.not_ge (Int.le_of_dvd (by omega) (Int.modEq_iff_dvd.mp eq))).elim
  · exact same
  · exact (lo.not_ge (Int.le_of_dvd (by omega) (Int.modEq_iff_dvd.mp eq.symm))).elim

private theorem factor_le (i : ℕ) : (2:ℤ)^(i+1) ≤ 3^i + 1 := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [pow_succ (2:ℤ) (i+1),pow_succ (3:ℤ)]
    linarith only [ih,one_le_pow₀ (by norm_num : (1:ℤ) ≤ 3) (n:=i)]

private theorem small (len : u.length = p+1) (cnt : u.count true = v.count true) :
    offset u - offset v < 3^p := by
  have lp := List.count_true_add_count_false u
  by_cases h : u.count false = 0
  · have l := (bounds v).1
    have r := (bounds u).2
    rw [← cnt] at l
    rw [h,pow_zero,one_mul] at r
    exact lt_of_le_of_lt (by omega : offset u-offset v ≤ 0) (by positivity)
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero h
  have eq : p = i + u.count true := by omega
  have l := (bounds v).1
  have r := (bounds u).2
  rw [← cnt] at l
  rw [hi] at r
  have lower := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 2)
    (by norm_num : (2:ℤ) ≤ 3) (u.count true)
  have hmul := mul_le_mul_of_nonneg_right (factor_le i) (sub_nonneg.mpr lower)
  rw [eq,pow_add]
  linarith only [l,r.trans hmul,show 0 < (3:ℤ)^i * 2^(u.count true) by positivity]

private theorem cancel_suffix (len : u.length = p+1) (lv : v.length = p+1)
    (cnt : u.count true = v.count true)
    (eq : offset (u++s) ≡ offset (v++s) [ZMOD (3:ℤ)^p]) : u = v := by
  rw [Int.modEq_iff_dvd,offset_append,offset_append,cnt,add_sub_add_right_eq_sub,
    ← mul_sub] at eq
  have co : IsCoprime (3:ℤ) 2 := ⟨1,-1,by norm_num⟩
  have e : offset u ≡ offset v [ZMOD (3:ℤ)^p] :=
    Int.modEq_iff_dvd.mpr (co.pow.dvd_of_dvd_mul_left eq)
  exact unique (len.trans lv.symm) cnt (narrow _ e (small len cnt) (small lv cnt.symm))

/-- With b+1 doubles, knowing the ternary residue saves p low bits. -/
theorem mixed (lu : u.length = p+1+b) (lv : v.length = p+1+b)
    (cu : u.count true = p) (cv : v.count true = p)
    (tri : offset u ≡ offset v [ZMOD (3:ℤ)^p])
    (bits : offset u ≡ offset v [ZMOD (2:ℤ)^b]) : u = v := by
  have h := (suffix_iff (cu.trans cv.symm) (by omega) (by omega)).mp bits
  rw [lu,lv,Nat.add_sub_cancel] at h
  have e := List.take_append_drop (p+1) u
  rw [h] at e
  have f := List.take_append_drop (p+1) v
  rw [← f,← e] at tri ⊢
  congr 1
  apply cancel_suffix _ _ _ tri
  · rw [List.length_take,lu,min_eq_left (by omega)]
  · rw [List.length_take,lv,min_eq_left (by omega)]
  · rw [← e,List.count_append] at cu
    rw [← f,List.count_append] at cv
    omega

theorem legal (lu : u.length = p+1+b) (lv : v.length = p+1+b)
    (cu : u.count true = p) (cv : v.count true = p)
    (first : Run x u y) (second : Run x v z)
    (bits : y ≡ z [MOD 2^b]) : u = v := by
  have e := zero_iff_run.mpr first
  have f := zero_iff_run.mpr second
  rw [defect,lu,cu] at e
  rw [defect,lv,cv] at f
  have diff : offset v - offset u = (3:ℤ)^p*((y:ℤ)-z) := by linarith only [e,f]
  apply mixed lu lv cu cv <;> rw [Int.modEq_iff_dvd,diff]
  · exact dvd_mul_right _ _
  · have h : (y:ℤ) ≡ z [ZMOD (2:ℤ)^b] := by exact_mod_cast bits
    exact dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp h.symm) _

/-- If only one offset is known to be attainable, compare the entire
interval with the joint modulus before certifying an exact return. -/
theorem interval (cu : u.count true = p) (du : u.count false = b)
    (lo : 3^p-2^p ≤ a) (hi : a ≤ 2^b*(3^p-2^p))
    (tri : offset u ≡ a [ZMOD (3:ℤ)^p]) (bits : offset u ≡ a [ZMOD (2:ℤ)^k])
    (gap : ((2:ℤ)^b-1)*(3^p-2^p) < 2^k * 3^p) : offset u = a := by
  have co : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩
  have both := co.pow.mul_dvd (Int.modEq_iff_dvd.mp bits) (Int.modEq_iff_dvd.mp tri)
  obtain ⟨l,h⟩ := bounds u
  rw [cu] at l h
  rw [du] at h
  exact narrow _ (Int.modEq_iff_dvd.mpr both) (by linarith only [h,lo,gap])
    (by linarith only [l,hi,gap])

end CollatzConjecture.JoinMixed
