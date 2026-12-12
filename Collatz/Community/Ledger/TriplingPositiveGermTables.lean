import Collatz.Community.Ledger.TriplingIntervalGermTables
import Mathlib.Tactic.IntervalCases

/-! Signed-contact and slope checks for positive mixed upper-arm germs. -/

namespace CollatzConjecture.MixedFreeProfiles
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

/-- An orbit of -p can reach -1 after using at most e halvings. -/
inductive Hits : Nat → Nat → Prop
  | one (e) : Hits 1 e
  | odd {p e} : p % 2 = 1 → Hits ((3*p-1)/2) e → Hits p e
  | even {p e} : p % 2 = 0 → Hits (p/2) e → Hits p (e+1)

def reject : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f+1, p, e =>
    if p == 1 then false
    else if p % 2 == 1 then reject f ((3*p-1)/2) e
    else if e == 0 then true else reject f (p/2) (e-1)

theorem reject_sound {f p e} (ok : reject f p e = true) : ¬ Hits p e := by
  induction f generalizing p e with
  | zero => simp [reject] at ok
  | succ f ih =>
    intro h
    cases h with
    | one => simp [reject] at ok
    | odd parity tail =>
      have step := ih (p := (3*p-1)/2) (e := e)
      by_cases h : p = 1
      · simp [reject,h] at ok
      · exact step (by simpa [reject,h,parity] using ok) tail
    | @even p d parity tail =>
      have p1 : p ≠ 1 := by omega
      exact ih (by simpa [reject,p1,parity] using ok) tail

def cap (y : Nat) : Nat :=
  if y % 81 == 8 then 342 else if y % 9 == 1 then 38 else 1

/-- At the shadow cofactor, H=N+1 and parent is the original budget.
The slope of the parent relative to v is numerator/denominator. -/
structure Profile where
  height : Nat
  numerator : Nat
  denominator : Nat
  parent : Nat
  deriving Repr

def rate (p : Profile) := 38*p.denominator

def constantOK (p : Profile) (y : Nat) : Bool :=
  if y % 81 == 8 then y+1 < 9*p.parent else if y % 9 == 1 then y < p.parent else 38*y < p.parent

/-- For q=2^r and m=3^e, the following condition overapproximates
payability of all three contact types. -/
structure Possible (p : Profile) (y : Nat) (s : State) (q e m : Nat) : Prop where
  high : p.height*q ≤ s.z+1
  price : rate p*q*s.a*m ≤ p.numerator*cap y*s.b
  strict : rate p*q*s.a*m < p.numerator*cap y*s.b ∨ constantOK p y = true
  negative : s.z < p.height*q*m
  phase : Hits (p.height*q*m-s.z) e

def checkE (p : Profile) : Nat → Nat → State → Nat → Nat → Nat → Bool
  | 0, y, s, q, _, m => p.numerator*cap y*s.b < rate p*q*s.a*m
  | f+1, y, s, q, e, m =>
    if p.numerator*cap y*s.b < rate p*q*s.a*m then true
    else ((!(decide (rate p*q*s.a*m < p.numerator*cap y*s.b) || constantOK p y) ||
          decide (p.height*q*m ≤ s.z) || reject 20 (p.height*q*m-s.z) e)
      && checkE p f y s q (e+1) (3*m))

theorem checkE_sound {p : Profile} {f y s q e m} (ok : checkE p f y s q e m = true) (t : Nat) :
    ¬ Possible p y s q (e+t) (m*3^t) := by
  intro h
  have monot : rate p*q*s.a*m ≤ rate p*q*s.a*(m*3^t) := by
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
  induction f generalizing e m t with
  | zero => simp [checkE] at ok; have := h.price; omega
  | succ f ih =>
    unfold checkE at ok
    split at ok
    · have := h.price; omega
    · obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      cases t with
      | zero =>
        simp only [Nat.add_zero,pow_zero,Nat.mul_one] at h
        have en : (decide (rate p*q*s.a*m < p.numerator*cap y*s.b) || constantOK p y) = true := by
          rcases h.strict with a|a <;> simp [a]
        have ne := Nat.not_le.mpr h.negative
        exact reject_sound (by simpa [en,ne] using head) h.phase
      | succ t =>
        have eq : m * 3^(t+1) = 3*m*3^t := by rw [pow_succ]; ring
        apply ih (e := e+1) (m := 3*m) (t := t) tail
        · simpa [eq,Nat.add_assoc,Nat.add_comm, Nat.add_left_comm] using h
        · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))

def checkR (p : Profile) : Nat → Nat → State → Nat → Bool
  | 0, _, s, q => s.z+1 < p.height*q
  | f+1, y, s, q =>
    if s.z+1 < p.height*q then true
    else checkE p 5 y s q 0 1 && checkR p f y s (2*q)

theorem checkR_sound {p : Profile} {f y s q} (ok : checkR p f y s q = true) (r e : Nat) :
    ¬ Possible p y s (q*2^r) e (3^e) := by
  intro h
  have monot : p.height*q ≤ p.height*(q*2^r) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
  induction f generalizing q r with
  | zero => simp [checkR] at ok; have := h.high; omega
  | succ f ih =>
    unfold checkR at ok
    split at ok
    · have := h.high; omega
    · obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      cases r with
      | zero => exact checkE_sound head e (by simpa using h)
      | succ r =>
        have eq : q * 2^(r+1) = 2*q*2^r := by rw [pow_succ]; ring
        apply ih (q := 2*q) (r := r) tail
        · simpa [eq] using h
        · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))

def checkK (p : Profile) : Nat → Nat → State → Bool
  | 0, _, s => s.z ≤ 2
  | f+1, y, s => if s.z ≤ 2 then true else checkR p 10 y s 1 && checkK p f y (advance s)

theorem small_orbit (k : Nat) {s : State} (h : s.z ≤ 2) : (orbit k s).z ≤ 2 := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    apply ih
    rcases s with ⟨z,a,b⟩
    change z ≤ 2 at h
    interval_cases z <;> norm_num [advance]

theorem checkK_sound {p : Profile} (height : 3 < p.height) {f y s} (ok : checkK p f y s = true) (k r e : Nat) :
    ¬ Possible p y (orbit k s) (2^r) e (3^e) := by
  intro h
  have notSmall (sm : s.z ≤ 2) : False := by
    have a := small_orbit k sm
    have b := h.high
    have c := Nat.le_mul_of_pos_right p.height (by positivity : 0 < (2:Nat)^r)
    omega
  induction f generalizing s k with
  | zero => exact notSmall (by simpa [checkK] using ok)
  | succ f ih =>
    unfold checkK at ok
    split at ok
    · exact notSmall (by assumption)
    · obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      cases k with
      | zero => exact checkR_sound head r e (by simpa [orbit] using h)
      | succ k =>
        apply ih tail (k := k)
        · exact h
        · intro sm
          have a := small_orbit k sm
          have b := h.high
          change p.height*2^r ≤ (orbit k (advance s)).z+1 at b
          have c := Nat.le_mul_of_pos_right p.height (by positivity : 0 < (2:Nat)^r)
          omega

def checkY (p : Profile) (y : Nat) : Bool :=
  if rate p*y < p.height*p.numerator*cap y then checkK p 165 y ⟨y,1,1⟩ else true

/-- A set of mixed coordinates admits no affordable aligned endpoint,
including all depths, when its finite orbit table verifies. -/
theorem table_sound (p : Profile) (limit : Nat) (height : 3 < p.height)
    (limitBound : p.height*p.numerator*342 ≤ rate p*limit)
    (valid : (List.range limit).all (checkY p) = true)
    (y k r e : Nat) (small : rate p*y < p.height*p.numerator*cap y) :
    ¬ Possible p y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  have capLe : cap y ≤ 342 := by unfold cap; split <;> (try split) <;> decide
  have hy : y < limit := by
    by_contra! h
    have := Nat.mul_le_mul_left (rate p) h
    have := Nat.mul_le_mul_left (p.height*p.numerator) capLe
    omega
  have c := List.all_eq_true.mp valid y (List.mem_range.mpr hy)
  exact checkK_sound height (by simpa [checkY,small] using c) k r e

end CollatzConjecture.MixedFreeProfiles

namespace CollatzConjecture.MixedFreeProfiles.Extended
open CollatzConjecture.MixedFreeProfiles
set_option maxHeartbeats 16000000
def checkR (p : Profile) : Nat → Nat → State → Nat → Bool
  | 0, _, s, q => s.z+1 < p.height*q
  | f+1, y, s, q =>
    if s.z+1 < p.height*q then true
    else checkE p 6 y s q 0 1 && checkR p f y s (2*q)

theorem checkR_sound {p : Profile} {f y s q} (ok : checkR p f y s q = true) (r e : Nat) :
    ¬ Possible p y s (q*2^r) e (3^e) := by
  intro h
  have monot : p.height*q ≤ p.height*(q*2^r) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
  induction f generalizing q r with
  | zero => simp [checkR] at ok; have := h.high; omega
  | succ f ih =>
    unfold checkR at ok
    split at ok
    · have := h.high; omega
    · obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      cases r with
      | zero => exact checkE_sound head e (by simpa using h)
      | succ r =>
        have eq : q * 2^(r+1) = 2*q*2^r := by rw [pow_succ]; ring
        apply ih (q := 2*q) (r := r) tail
        · simpa [eq] using h
        · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))

def checkK (p : Profile) : Nat → Nat → State → Bool
  | 0, _, s => s.z ≤ 2
  | f+1, y, s => if s.z ≤ 2 then true else checkR p 10 y s 1 && checkK p f y (advance s)

theorem small_orbit (k : Nat) {s : State} (h : s.z ≤ 2) : (orbit k s).z ≤ 2 := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    apply ih
    rcases s with ⟨z,a,b⟩
    change z ≤ 2 at h
    interval_cases z <;> norm_num [advance]

theorem checkK_sound {p : Profile} (height : 3 < p.height) {f y s} (ok : checkK p f y s = true) (k r e : Nat) :
    ¬ Possible p y (orbit k s) (2^r) e (3^e) := by
  intro h
  have notSmall (sm : s.z ≤ 2) : False := by
    have a := small_orbit k sm
    have b := h.high
    have c := Nat.le_mul_of_pos_right p.height (by positivity : 0 < (2:Nat)^r)
    omega
  induction f generalizing s k with
  | zero => exact notSmall (by simpa [checkK] using ok)
  | succ f ih =>
    unfold checkK at ok
    split at ok
    · exact notSmall (by assumption)
    · obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      cases k with
      | zero => exact checkR_sound head r e (by simpa [orbit] using h)
      | succ k =>
        apply ih tail (k := k)
        · exact h
        · intro sm
          have a := small_orbit k sm
          have b := h.high
          change p.height*2^r ≤ (orbit k (advance s)).z+1 at b
          have c := Nat.le_mul_of_pos_right p.height (by positivity : 0 < (2:Nat)^r)
          omega

def checkY (p : Profile) (y : Nat) : Bool :=
  if rate p*y < p.height*p.numerator*cap y then checkK p 165 y ⟨y,1,1⟩ else true

/-- A set of mixed coordinates admits no affordable aligned endpoint,
including all depths, when its finite orbit table verifies. -/
theorem table_sound (p : Profile) (limit : Nat) (height : 3 < p.height)
    (limitBound : p.height*p.numerator*342 ≤ rate p*limit)
    (valid : (List.range limit).all (checkY p) = true)
    (y k r e : Nat) (small : rate p*y < p.height*p.numerator*cap y) :
    ¬ Possible p y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  have capLe : cap y ≤ 342 := by unfold cap; split <;> (try split) <;> decide
  have hy : y < limit := by
    by_contra! h
    have := Nat.mul_le_mul_left (rate p) h
    have := Nat.mul_le_mul_left (p.height*p.numerator) capLe
    omega
  have c := List.all_eq_true.mp valid y (List.mem_range.mpr hy)
  exact checkK_sound height (by simpa [checkY,small] using c) k r e

end CollatzConjecture.MixedFreeProfiles.Extended
