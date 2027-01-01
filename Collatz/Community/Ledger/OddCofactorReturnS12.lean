/- Odd-cofactor return, s = 12 slice (note n-b575ed1a45, payload
   ocfp_s12.csv), formalized from triage classification n-0b16f3c3b0.

   T is the shortcut Collatz step.  For odd x write A = x - 1 and
   B = 3 * x - 1.  Exactly 1090 odd residues r mod 4096 satisfy
   T^12 (r - 1) = T^12 (3 * r - 1) together with the slope condition
   oddCount 12 (r - 1) = oddCount 12 (3 * r - 1) + 1, and the pair of
   conditions is uniform over the whole class x = r (mod 4096):
   the affine iterate lemma below shows both sides shift by the same
   amount 3 ^ oddCount * t when x moves by 4096 * t.  The value-only
   test (dropping the slope condition) accepts exactly one extra
   residue, r = 5.

   This is the s = 12 table only.  It does not by itself pay any
   buyer, discharge either callback, or prove Collatz; s >= 13
   remains blocked on the missing automaton semantics recorded in
   the part goal. -/
import Mathlib.Tactic.Ring

namespace OddCofactorReturnS12

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 2 + oddCount n (T x)

/-- One shortcut step on a shifted input: the parity is unchanged and
    the shift is halved, tripled first when the input is odd. -/
theorem T_add_pow_succ (k x t : Nat) :
    T (x + 2 ^ (k + 1) * t) =
      T x + 2 ^ k * (if x % 2 = 0 then t else 3 * t) := by
  have hpar : (x + 2 ^ (k + 1) * t) % 2 = x % 2 := by
    have : 2 ^ (k + 1) * t = 2 * (2 ^ k * t) := by
      rw [pow_succ]; ring
    omega
  unfold T
  rw [hpar]
  by_cases hx : x % 2 = 0 <;> simp only [hx, ite_true, ite_false] <;>
    · have h2 : 2 ^ (k + 1) * t = 2 * (2 ^ k * t) := by
        rw [pow_succ]; ring
      have h3 : 2 ^ k * (3 * t) = 3 * (2 ^ k * t) := by ring
      omega

/-- Affine form of the iterate: shifting the input by `2 ^ n * t`
    leaves the parity pattern (hence the odd count) unchanged and
    shifts the output by `3 ^ oddCount n x * t`. -/
theorem iter_add_pow (n x t : Nat) :
    iter n (x + 2 ^ n * t) = iter n x + 3 ^ oddCount n x * t ∧
    oddCount n (x + 2 ^ n * t) = oddCount n x := by
  induction n generalizing x t with
  | zero => exact ⟨by simp [iter, oddCount], rfl⟩
  | succ n ih =>
    have hstep := T_add_pow_succ n x t
    have hpar : (x + 2 ^ (n + 1) * t) % 2 = x % 2 := by
      have : 2 ^ (n + 1) * t = 2 * (2 ^ n * t) := by
        rw [pow_succ]; ring
      omega
    by_cases hx : x % 2 = 0
    · have h1 : T (x + 2 ^ (n + 1) * t) = T x + 2 ^ n * t := by
        rw [hstep]; simp [hx]
      obtain ⟨hiter, hoc⟩ := ih (x := T x) (t := t)
      constructor
      · show iter n (T (x + 2 ^ (n + 1) * t)) = iter n (T x) + 3 ^ oddCount (n + 1) x * t
        rw [h1, hiter]
        have : oddCount (n + 1) x = oddCount n (T x) := by
          show x % 2 + oddCount n (T x) = _; rw [hx]; simp
        rw [this]
      · show (x + 2 ^ (n + 1) * t) % 2 + oddCount n (T (x + 2 ^ (n + 1) * t)) = x % 2 + oddCount n (T x)
        rw [hpar, h1, hoc]
    · have hx1 : x % 2 = 1 := by omega
      have h1 : T (x + 2 ^ (n + 1) * t) = T x + 2 ^ n * (3 * t) := by
        rw [hstep]; simp [hx]
      obtain ⟨hiter, hoc⟩ := ih (x := T x) (t := 3 * t)
      constructor
      · show iter n (T (x + 2 ^ (n + 1) * t)) = iter n (T x) + 3 ^ oddCount (n + 1) x * t
        rw [h1, hiter]
        have hocx : oddCount (n + 1) x = oddCount n (T x) + 1 := by
          show x % 2 + oddCount n (T x) = _; rw [hx1]; omega
        rw [hocx, pow_succ]
        ring
      · show (x + 2 ^ (n + 1) * t) % 2 + oddCount n (T (x + 2 ^ (n + 1) * t)) = x % 2 + oddCount n (T x)
        rw [hpar, h1, hoc]

/-- The accepted-residue predicate at s = 12. -/
def Accepted (r : Nat) : Prop :=
  r < 4096 ∧ r % 2 = 1 ∧
  iter 12 (r - 1) = iter 12 (3 * r - 1) ∧
  oddCount 12 (r - 1) = oddCount 12 (3 * r - 1) + 1

instance (r : Nat) : Decidable (Accepted r) := by
  unfold Accepted; infer_instance

/-- Exactly 1090 accepted residues mod 4096. -/
theorem accepted_count :
    ((List.range 4096).filter (fun r => decide (Accepted r))).length = 1090 := by
  decide +kernel

/-- The value-only test accepts exactly 1091 residues. -/
theorem value_count :
    ((List.range 4096).filter
      (fun r => decide (r % 2 = 1 ∧ iter 12 (r - 1) = iter 12 (3 * r - 1)))).length
      = 1091 := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The single extra value-only residue is r = 5, where the slope
    condition fails. -/
theorem value_only_extra (r : Nat) (hr : r < 4096) (hodd : r % 2 = 1)
    (hval : iter 12 (r - 1) = iter 12 (3 * r - 1))
    (hslope : oddCount 12 (r - 1) ≠ oddCount 12 (3 * r - 1) + 1) :
    r = 5 := by
  have hcheck : ∀ r ∈ List.range 4096,
      r % 2 = 1 → iter 12 (r - 1) = iter 12 (3 * r - 1) →
      oddCount 12 (r - 1) ≠ oddCount 12 (3 * r - 1) + 1 → r = 5 := by
    decide +kernel
  exact hcheck r (List.mem_range.mpr hr) hodd hval hslope

/-- Uniformity over the whole class: for odd x, the s = 12 return
    pair (value equality plus slope condition) holds at x iff the
    residue x % 4096 is accepted.  The forward direction cancels the
    common shift `3 ^ oddCount * (x / 4096)`; the backward direction
    is the affine iterate lemma applied to both arms, whose shifts
    agree exactly because of the slope condition. -/
theorem uniform_iff (x : Nat) (hodd : x % 2 = 1) :
    (iter 12 (x - 1) = iter 12 (3 * x - 1) ∧
     oddCount 12 (x - 1) = oddCount 12 (3 * x - 1) + 1) ↔
    Accepted (x % 4096) := by
  set r := x % 4096 with hr
  set t := x / 4096 with ht
  have hx : x = r + 4096 * t := by omega
  have hrlt : r < 4096 := Nat.mod_lt _ (by norm_num)
  have hrodd : r % 2 = 1 := by omega
  have hA : x - 1 = (r - 1) + 2 ^ 12 * t := by
    have : 2 ^ 12 = 4096 := by norm_num
    omega
  have hB : 3 * x - 1 = (3 * r - 1) + 2 ^ 12 * (3 * t) := by
    have : 2 ^ 12 = 4096 := by norm_num
    omega
  obtain ⟨hiterA, hocA⟩ := iter_add_pow 12 (r - 1) t
  obtain ⟨hiterB, hocB⟩ := iter_add_pow 12 (3 * r - 1) (3 * t)
  rw [← hA] at hiterA hocA
  rw [← hB] at hiterB hocB
  constructor
  · rintro ⟨hval, hslope⟩
    rw [hocA, hocB] at hslope
    refine ⟨hrlt, hrodd, ?_, hslope⟩
    rw [hiterA, hiterB] at hval
    have hshift : 3 ^ oddCount 12 (r - 1) * t =
        3 ^ oddCount 12 (3 * r - 1) * (3 * t) := by
      rw [hslope, pow_succ]; ring
    omega
  · rintro ⟨-, -, hval, hslope⟩
    constructor
    · rw [hiterA, hiterB, hval]
      have hshift : 3 ^ oddCount 12 (r - 1) * t =
          3 ^ oddCount 12 (3 * r - 1) * (3 * t) := by
        rw [hslope, pow_succ]; ring
      omega
    · rw [hocA, hocB]; exact hslope

#print axioms accepted_count
#print axioms value_count
#print axioms value_only_extra
#print axioms uniform_iff

end OddCofactorReturnS12
