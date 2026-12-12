import Mathlib

/-! Projection of the path arithmetic and decoding proofs by @edwinhou from n-4cf304177c. -/
namespace CollatzConjecture.TriplingSparseExponentTower

def stride (d : ℕ) := 2*3^(2*d+33)

end CollatzConjecture.TriplingSparseExponentTower
namespace CollatzConjecture.TriplingSparseBranchingTower
open TriplingSparseExponentTower

def jump (d t : ℕ) := d+t*stride d

/-- A positive number of primitive strides, prime to three, inside the next
exponential economic gap. -/
def Choice (d t : ℕ) : Prop := 0<t ∧ ¬3∣t ∧ t*stride d≤2*3^(d+stride d)


def path (b : ℕ) (ticks : ℕ→ℕ) : ℕ→ℕ
  | 0 => b
  | i+1 => jump (path b ticks i) (ticks i)

def Admissible (b : ℕ) (ticks : ℕ→ℕ) := ∀ i, Choice (path b ticks i) (ticks i)


/-- Logarithm base three of the largest multiplier allowed by the gap condition. -/
def gapDegree (d : ℕ) := stride d-d-33

private theorem stride_beyond (d : ℕ) : d+33<stride d := by
  have p := Nat.lt_pow_self (n:=2*d+33) (by decide : 1<3)
  unfold stride;omega

theorem gapDegree_pos (d : ℕ) : 0<gapDegree d := by
  have := stride_beyond d
  unfold gapDegree;omega

theorem gapDegree_increases : Monotone gapDegree := by
  apply monotone_nat_of_le_succ
  intro d
  have step : stride (d+1)=9*stride d := by
    unfold stride
    rw [show 2*(d+1)+33=(2*d+33)+2 by omega,pow_add];ring
  have := stride_beyond d
  unfold gapDegree
  rw [step];omega

theorem choice_exact {d t : ℕ} : Choice d t ↔ 0<t ∧ ¬3∣t ∧ t ≤ 3^(gapDegree d) := by
  have big := stride_beyond d
  have add : gapDegree d+(2*d+33)=d+stride d := by unfold gapDegree;omega
  have cost : 2*3^(d+stride d)=3^(gapDegree d)*stride d := by
    rw [←add,pow_add];unfold stride;ring
  have pos : 0<stride d := by unfold stride;positivity
  unfold Choice
  rw [cost]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun bound => Nat.le_of_mul_le_mul_right bound pos,fun bound => Nat.mul_le_mul_right _ bound⟩

/-- A child of a smaller parent cannot equal the child of a larger one.
Congruence first forces the two parents at least one primitive stride apart;
then the economic bound at the earlier parent is already too short. -/
private theorem distinct_parents {d e t u : ℕ} (lt : d<e)
    (earlier : Choice d t) (later : 0<u) : jump d t≠jump e u := by
  intro same
  have divides : stride d∣stride e := Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 (by omega))
  have left : jump d t ≡ d [MOD stride d] := by
    simpa only [jump,Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (stride d) t)).add_left d
  have right : jump e u ≡ e [MOD stride d] := by
    simpa only [jump,Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right divides u)).add_left e
  rw [same] at left
  have space := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) ((Nat.modEq_iff_dvd' lt.le).mp (left.symm.trans right))
  have pow := Nat.pow_le_pow_right (by decide : 0<3) (show d+stride d ≤ 2*e+33 by omega)
  have front := earlier.2.2
  have back := Nat.mul_le_mul_right (stride e) later
  change 1*stride e ≤ u*stride e at back
  simp only [Nat.one_mul] at back
  have limit : t*stride d ≤ stride e := by change t*stride d ≤ 2*3^(2*e+33);omega
  unfold jump at same
  omega

/-- Exact unique decoding of a single child for every multiplier in Choice. -/
theorem decode_full_child {d e t u : ℕ} (ct : Choice d t) (cu : Choice e u)
    (eq : jump d t=jump e u) : d=e ∧ t=u := by
  have prev : d=e := by
    rcases lt_trichotomy d e with h|h|h
    · exact False.elim ((distinct_parents h ct cu.1) eq)
    · exact h
    · exact False.elim ((distinct_parents h cu ct.1) eq.symm)
  subst e
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (by unfold stride;positivity) (Nat.add_left_cancel eq : t*stride d=u*stride d)⟩

/-- Equal terminal exponents determine both starting point and every individual
multiplier, across arbitrary admissible paths of the same length. -/
theorem decode_full_path {b c n : ℕ} {f g : ℕ→ℕ} (fok : Admissible b f) (gok : Admissible c g)
    (same : path b f n=path c g n) : b=c ∧ ∀i<n,f i=g i := by
  induction n with
  | zero => exact ⟨same,by omega⟩
  | succ n ih =>
    obtain ⟨prev,digit⟩ := decode_full_child (fok n) (gok n) same
    obtain ⟨start,history⟩ := ih prev
    refine ⟨start,?_⟩
    intro i hi
    by_cases eq : i=n
    · simpa [eq] using digit
    · exact history i (by omega)


#print axioms choice_exact
#print axioms decode_full_child
#print axioms decode_full_path
end CollatzConjecture.TriplingSparseBranchingTower


/-! Passing from a finite admissible list of exponents to the globally defined
tick functions used in the physical realization theorem of n-4cf304177c. -/
namespace CollatzConjecture.TriplingSparseBranchingTower
open TriplingSparseExponentTower

private theorem path_congr_before {b n : ℕ} {f g : ℕ → ℕ}
    (same : ∀ i < n, f i = g i) : path b f n = path b g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg₂ jump (ih fun i hi => same i (by omega)) (same n (by omega))

/-- Any path admissible for its first n jumps extends by unit jumps. No
condition on the original tick function after index n is required. -/
theorem extend_finite_ticks {b n : ℕ} (f : ℕ → ℕ)
    (ok : ∀ i < n, Choice (path b f i) (f i)) :
    ∃ g, Admissible b g ∧ (∀ i ≤ n, path b g i = path b f i) ∧
      (∀ i < n, g i = f i) := by
  let g (i : ℕ) := if i < n then f i else 1
  have agrees (i : ℕ) (hi : i < n) : g i = f i := by simp [g, hi]
  have nodes (i : ℕ) (hi : i ≤ n) : path b g i = path b f i :=
    path_congr_before fun j hj => agrees j (by omega)
  refine ⟨g, ?_, nodes, agrees⟩
  intro i
  by_cases hi : i < n
  · simpa only [nodes i hi.le, agrees i hi] using ok i hi
  · have one : g i = 1 := by simp [g, hi]
    rw [one]
    refine ⟨by decide, by decide, ?_⟩
    let d := path b g i
    have bound : 2*d+33 ≤ d+stride d := by
      have large := Nat.lt_pow_self (n := 2*d+33) (by decide : 1 < 3)
      unfold stride
      omega
    simpa only [Nat.one_mul, stride] using
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 3) bound)

#print axioms extend_finite_ticks
end CollatzConjecture.TriplingSparseBranchingTower
