import Mathlib.Tactic.Ring

namespace CollatzConjecture.HeightOneDyadicRefinements

/-- Every prescribed binary prefix has a further progression on which all lifts satisfy f. -/
def DenseBuy (f : ℕ → Prop) : Prop :=
  ∀ a d : ℕ, ∃ r e : ℕ, ∀ j : ℕ, f (a + 2^d * (r + 2^e*j))

theorem inter {f g : ℕ → Prop} (hf : DenseBuy f) (hg : DenseBuy g) :
    DenseBuy (fun n => f n ∧ g n) := by
  intro a d
  obtain ⟨r,e,first⟩ := hf a d
  obtain ⟨s,h,second⟩ := hg (a+2^d*r) (d+e)
  refine ⟨r+2^e*s,e+h,?_⟩
  intro j
  constructor
  · have eq : a+2^d*(r+2^e*s+2^(e+h)*j) = a+2^d*(r+2^e*(s+2^h*j)) := by
      rw [pow_add]; ring
    rw [eq]
    exact first _
  · have eq : a+2^d*(r+2^e*s+2^(e+h)*j) = (a+2^d*r)+2^(d+e)*(s+2^h*j) := by
      simp only [pow_add]; ring
    rw [eq]
    exact second _

theorem finite {α : Type*} (rows : List α) (f : α → ℕ → Prop)
    (row : ∀ i ∈ rows, DenseBuy (f i)) : DenseBuy (fun n => ∀ i ∈ rows, f i n) := by
  induction rows with
  | nil =>
    intro a d
    exact ⟨0,0,by simp⟩
  | cons x xs ih =>
    have tail := ih (fun i hi => row i (List.mem_cons_of_mem x hi))
    have both := inter (row x (List.mem_cons_self)) tail
    intro a d
    obtain ⟨r,e,h⟩ := both a d
    refine ⟨r,e,?_⟩
    intro j i mem
    rcases List.mem_cons.mp mem with eq | rest
    · subst i
      exact (h j).1
    · exact (h j).2 i rest

private theorem odd_lift {b : ℕ} (odd : b%2=1) (e : ℕ) :
    ∃ t : ℕ, b^(2^e) = 1+2^(e+1)*t := by
  induction e with
  | zero =>
    refine ⟨b/2,?_⟩
    simp only [pow_zero,pow_one,Nat.zero_add]
    omega
  | succ e ih =>
    obtain ⟨t,old⟩ := ih
    refine ⟨t+2^e*t*t,?_⟩
    calc
      b^(2^(e+1)) = (b^(2^e))^2 := by rw [pow_succ, pow_mul]
      _ = (1 + 2^(e+1)*t)^2 := by rw [old]
      _ = 1 + 2^(e+1+1)*(t+2^e*t*t) := by simp only [pow_succ]; ring

/-- An odd stride permits any further dyadic selection inside the prescribed progression. -/
theorem odd_progression {f : ℕ → Prop} (dense : DenseBuy f) (base b : ℕ)
    (odd : b%2=1) : DenseBuy (fun n => f (base+b*n)) := by
  intro a d
  obtain ⟨r,e,good⟩ := dense (base+b*a) d
  obtain ⟨t,ht⟩ := odd_lift odd e
  let u := b^(2^e-1)
  have pos : 0 < 2^e := Nat.two_pow_pos e
  have prod : b*u = 1+2^e*(2*t) := by
    change b*b^(2^e-1) = _
    rw [← pow_succ', Nat.sub_add_cancel pos]
    simpa only [pow_succ, Nat.mul_assoc] using ht
  refine ⟨u*r,e,?_⟩
  intro j
  change f (base+b*(a+2^d*(u*r+2^e*j)))
  rw [show base+b*(a+2^d*(u*r+2^e*j)) =
    (base+b*a)+2^d*(r+2^e*(2*t*r+b*j)) from calc
      _ = (base+b*a)+2^d*((b*u)*r+2^e*(b*j)) := by ring
      _ = _ := by rw [prod]; ring]
  exact good _

/-- A failure that contains a whole binary progression contradicts dense purchases. -/
theorem all_of_failure_progression {f : ℕ → Prop} (dense : DenseBuy f)
    (persist : ∀ n, ¬f n → ∃ a d : ℕ, ∀ j, ¬f (a+2^d*j)) : ∀ n, f n := by
  classical
  intro n
  by_contra bad
  obtain ⟨a,d,holes⟩ := persist n bad
  obtain ⟨r,e,good⟩ := dense a d
  exact holes (r+2^e*0) (good 0)

theorem all_of_local_reading {f : ℕ → Prop} (dense : DenseBuy f)
    (reading : ∀ n, ∃ d : ℕ, ∀ j, f (n+2^d*j) ↔ f n) : ∀ n, f n :=
  all_of_failure_progression dense (by
    intro n bad
    obtain ⟨d,h⟩ := reading n
    exact ⟨n,d,fun j hp => bad ((h j).mp hp)⟩)

#print axioms inter
#print axioms finite
#print axioms odd_progression
#print axioms all_of_local_reading
end CollatzConjecture.HeightOneDyadicRefinements
