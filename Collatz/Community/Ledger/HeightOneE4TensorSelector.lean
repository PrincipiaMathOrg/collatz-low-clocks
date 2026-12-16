import Collatz.Community.Ledger.HeightOneE4TensorPort
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.HeightOneE4TensorSelector
open HeightOneE4TensorPort

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

structure Cell where
  degree : ℕ
  cutoff : ℕ

def Active (x : Cell) : Prop := 3^x.cutoff ∣ x.degree
def Disjoint (xs : List Cell) : Prop := xs.Pairwise (fun a b => ¬(Active a ∧ Active b))
noncomputable def state : List Cell → ℚ × ℚ
  | [] => (0,1)
  | x::xs => let s := state xs
             (s.1*delta x.degree+s.2*(3:ℚ)^(3*(x.cutoff+1))*coeff x.degree,s.2*delta x.degree)

def Observed (s : ℚ×ℚ) : Prop := 0<s.1 ∧ padicValRat 3 (s.1/s.2)≤0
private def yes (q : ℚ) : Prop := q≠0 ∧ padicValRat 3 q≤0

private theorem add_unique {q r : ℚ} (pq : 0≤q) (pr : 0≤r) (one : ¬(yes q ∧ yes r)) :
    yes (q+r) ↔ yes q ∨ yes r := by
  by_cases zq : q=0
  · simp [zq,yes]
  by_cases zr : r=0
  · simp [zr,yes]
  have both : q+r≠0 := (add_pos_of_pos_of_nonneg (lt_of_le_of_ne pq (Ne.symm zq)) pr).ne'
  simp only [yes,ne_eq,zq,zr,both,not_false_eq_true,true_and] at one ⊢
  have lower := padicValRat.min_le_padicValRat_add (p:=3) both
  constructor
  · omega
  · rintro (h|h)
    · have lt : padicValRat 3 q<padicValRat 3 r := by omega
      rw [padicValRat.add_eq_of_lt both zq zr lt]; exact h
    · have lt : padicValRat 3 r<padicValRat 3 q := by omega
      rw [add_comm,padicValRat.add_eq_of_lt (by simpa [add_comm] using both) zr zq lt]
      exact h

private theorem state_bounds (xs : List Cell) (p : ∀ x∈xs, 0<x.degree) :
    0≤(state xs).1 ∧ 0<(state xs).2 := by
  induction xs with
  | nil => norm_num [state]
  | cons x xs ih =>
    have ⟨a,b⟩ := ih (fun y hy => p y (List.mem_cons_of_mem _ hy))
    have ⟨c,d⟩ := positive (p x (by simp))
    simp only [state]
    constructor <;> positivity

private theorem ratio (x : Cell) (xs : List Cell) (p : ∀ a∈x::xs,0<a.degree) :
    (state (x::xs)).1/(state (x::xs)).2 =
      (state xs).1/(state xs).2 + charge x.degree x.cutoff := by
  have z := (state_bounds xs (fun y hy => p y (List.mem_cons_of_mem _ hy))).2.ne'
  have t := (positive (p x (by simp))).2.ne'
  simp only [state,charge]
  field_simp <;> ring

/-- One observed coefficient contraction detects exactly one of any finite
family of mutually disjoint original congruences, including nonuniform widths. -/
theorem observed_iff (xs : List Cell) (p : ∀ x∈xs, 0<x.degree) (dis : Disjoint xs) :
    Observed (state xs) ↔ ∃ x∈xs, Active x := by
  have observeRatio (ys : List Cell) (q : ∀ y∈ys,0<y.degree) :
      Observed (state ys) ↔ yes ((state ys).1/(state ys).2) := by
    have ⟨a,b⟩ := state_bounds ys q
    constructor
    · rintro ⟨h,k⟩
      exact ⟨div_ne_zero h.ne' b.ne',k⟩
    · rintro ⟨h,k⟩
      exact ⟨lt_of_le_of_ne a (Ne.symm (div_ne_zero_iff.mp h).1),k⟩
  rw [observeRatio _ p]
  induction xs with
  | nil => simp [state,yes]
  | cons x xs ih =>
    obtain ⟨sep,ds⟩ := List.pairwise_cons.mp dis
    have ps := fun y hy => p y (List.mem_cons_of_mem x hy)
    have tail := ih ps ds
    have xp := p x (by simp)
    have pos := charge_pos x.degree x.cutoff xp
    have head : yes (charge x.degree x.cutoff) ↔ Active x := by
      exact ⟨fun h => (charge_selects _ _ xp).mp h.2,
        fun h => ⟨pos.ne',(charge_selects _ _ xp).mpr h⟩⟩
    have sep' : ¬ (yes ((state xs).1/(state xs).2) ∧ yes (charge x.degree x.cutoff)) := by
      rintro ⟨t,h⟩
      obtain ⟨y,hy,ay⟩ := tail.mp t
      exact sep y hy ⟨head.mp h,ay⟩
    have ⟨a,b⟩ := state_bounds xs ps
    rw [ratio _ _ p]
    have add := add_unique (div_nonneg a b.le) pos.le sep'
    constructor
    · intro h
      rcases add.mp h with last|first
      · obtain ⟨y,hy,ay⟩ := tail.mp last
        exact ⟨y,List.mem_cons_of_mem _ hy,ay⟩
      · exact ⟨x,List.mem_cons_self,head.mp first⟩
    · rintro ⟨y,hy,ay⟩
      rcases List.mem_cons.mp hy with rfl|rest
      · exact add.mpr (Or.inr (head.mpr ay))
      · exact add.mpr (Or.inl (tail.mpr ⟨_,rest,ay⟩))

theorem denominator_positive (xs : List Cell) (p : ∀ x∈xs,0<x.degree) :
    0<(state xs).2 := (state_bounds xs p).2

/-- The degree shift preserves the physical raw cofactor for any stride 3^e*g. -/
theorem raw_address (base g e v r d c : ℕ) (cop : Nat.Coprime 3 g)
    (align : 3^(e+d) ∣ (base+3^e*g*r+c)) :
    (3^(e+d) ∣ (base+3^e*g*v+c)) ↔ v ≡ r [MOD 3^d] := by
  have raw (w : ℕ) : base+3^e*g*w+c=(base+c)+3^e*(g*w) := by ring
  rw [raw] at align ⊢
  rw [← Nat.modEq_zero_iff_dvd] at align ⊢
  constructor
  · intro h
    have H := Nat.ModEq.add_left_cancel' (base+c) (h.trans align.symm)
    rw [pow_add] at H
    exact Nat.ModEq.cancel_left_of_coprime (cop.pow_left d) (Nat.ModEq.mul_left_cancel' (by positivity) H)
  · intro h
    have H:=((h.mul_left g).mul_left' (3^e)).add_left (base+c)
    rw [←pow_add] at H
    exact H.trans align

theorem financed {T : Prop} (xs : List Cell) (p : ∀ x∈xs,0<x.degree)
    (dis : Disjoint xs) (paid : ∀ x∈xs, Active x → T) (obs : Observed (state xs)) : T := by
  obtain ⟨x,h,hit⟩ := (observed_iff xs p dis).mp obs
  exact paid x h hit

#print axioms observed_iff
#print axioms raw_address
end CollatzConjecture.HeightOneE4TensorSelector
