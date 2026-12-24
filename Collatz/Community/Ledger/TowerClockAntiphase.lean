import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy
namespace CollatzConjecture.TowerClockAntiphase
open Function

def Opposite (x y : ℕ) : Prop := (x=1 ∧ y=2) ∨ (x=2 ∧ y=1)

private theorem preserved {x y : ℕ} (h : Opposite x y) (k : ℕ) :
    Opposite (shortcutStep^[k] x) (shortcutStep^[k] y) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    rcases ih with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b];unfold Opposite;decide
    · rw [a,b];unfold Opposite;decide

private theorem unequal {x y : ℕ} (h : Opposite x y) : x ≠ y := by
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> omega

/-- A single observation of opposite terminal phases rules out equality at
every synchronized clock, both earlier and later. -/
theorem never {x y N : ℕ} (h : Opposite (shortcutStep^[N] x) (shortcutStep^[N] y)) (i : ℕ) :
    shortcutStep^[i] x ≠ shortcutStep^[i] y := by
  by_cases small : i ≤ N
  · obtain ⟨k,eq⟩:=Nat.exists_eq_add_of_le small
    intro hit
    have eq' : N=k+i := by omega
    rw [eq',iterate_add_apply,iterate_add_apply,hit] at h
    exact unequal h rfl
  obtain ⟨k,eq⟩:=Nat.exists_eq_add_of_le (show N ≤ i by omega)
  have eq' : i=k+N := by omega
  rw [eq',iterate_add_apply,iterate_add_apply]
  exact unequal (preserved h k)

def cofactor := 14904765121
def c := 3^(32+2)*cofactor

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

/-- At time 305 the two upper arms are at one and the lower arm at two. -/
theorem phases : shortcutStep^[305] (c-1)=2 ∧ shortcutStep^[305] (3*c-1)=1 ∧
    shortcutStep^[305] (9*c-1)=1 := by decide +kernel

theorem all_clocks (i : ℕ) : shortcutStep^[i] (c-1) ≠ shortcutStep^[i] (3*c-1) ∧
    shortcutStep^[i] (c-1) ≠ shortcutStep^[i] (9*c-1) :=
  ⟨never (Or.inr ⟨phases.1,phases.2.1⟩ : Opposite _ _) i,
   never (Or.inr ⟨phases.1,phases.2.2⟩ : Opposite _ _) i⟩

theorem independent : shortcutStep^[288] (c-1)=20 ∧ shortcutStep^[299] (3*c-1)=20 ∧
    shortcutStep^[299] (9*c-1)=20 := by decide +kernel

private def orbit : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,x => x :: orbit n (shortcutStep x)

private theorem orbit_mem (x n i : ℕ) (h : i<n) : shortcutStep^[i] x ∈ orbit n x := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact List.mem_cons_self
    | succ i =>
      rw [iterate_succ_apply]
      exact List.mem_cons_of_mem x (ih _ _ (by omega))

private def closed (xs : List ℕ) := xs.all fun x => xs.contains (shortcutStep x)
private def apart (xs ys : List ℕ) := xs.all fun x => !(ys.contains x)

private theorem full {xs : List ℕ} (valid : closed xs=true) {x : ℕ} (start : x∈xs) (i : ℕ) :
    shortcutStep^[i] x∈xs := by
  induction i with
  | zero => exact start
  | succ i ih =>
    rw [iterate_succ_apply']
    exact List.contains_iff_mem.mp (List.all_eq_true.mp valid _ ih)

private theorem separate {as bs : List ℕ} (h : apart as bs=true) {a b : ℕ}
    (ha : a∈as) (hb : b∈bs) : a ≠ b := by
  rintro rfl
  have off := List.all_eq_true.mp h a ha
  simp at off
  exact off hb

private theorem minimum {x y i j A B : ℕ} {xs ys : List ℕ}
    (cl : closed xs=true) (cr : closed ys=true) (xl : x∈xs) (yr : y∈ys)
    (pl : apart (orbit A x) ys=true) (pr : apart (orbit B y) xs=true)
    (meeting : shortcutStep^[A] x=shortcutStep^[B] y) (cap : i+j ≤ A+B) :
    shortcutStep^[i] x=shortcutStep^[j] y ↔ i=A ∧ j=B := by
  refine ⟨fun h => ?_,by rintro ⟨rfl,rfl⟩;exact meeting⟩
  have left : A ≤ i := by
    by_contra! early
    exact separate pl (orbit_mem x A i early) (full cr yr j) h
  have right : B ≤ j := by
    by_contra! early
    exact separate pr (orbit_mem y B j early) (full cl xl i) h.symm
  omega

private def low := orbit 307 (c-1)
private def mid := orbit 307 (3*c-1)
private def high := orbit 307 (9*c-1)

set_option maxHeartbeats 64000000 in
private theorem audit : closed low=true ∧ closed mid=true ∧ closed high=true ∧
    apart (orbit 288 (c-1)) mid=true ∧ apart (orbit 288 (c-1)) high=true ∧
    apart (orbit 299 (3*c-1)) low=true ∧ apart (orbit 299 (9*c-1)) low=true := by decide +kernel

/-- Among all pairs of independent ordinary clocks of total cost at most
587, the pair (288,299) is the unique meeting for both tower comparisons. -/
theorem minimum_clocks (i j : ℕ) (cap : i+j ≤ 587) :
    (shortcutStep^[i] (c-1)=shortcutStep^[j] (3*c-1) ↔ i=288 ∧ j=299) ∧
    (shortcutStep^[i] (c-1)=shortcutStep^[j] (9*c-1) ↔ i=288 ∧ j=299) := by
  obtain ⟨l,m,h,lm,lh,ml,hl⟩ := audit
  have left : c-1∈low := List.mem_cons_self
  have middle : 3*c-1∈mid := List.mem_cons_self
  have upper : 9*c-1∈high := List.mem_cons_self
  exact ⟨minimum l m left middle lm ml (independent.1.trans independent.2.1.symm) cap,
    minimum l h left upper lh hl (independent.1.trans independent.2.2.symm) cap⟩
#print axioms minimum_clocks

/-- A fixed pair of ordinary words works identically on a whole binary
neighbourhood of the specified positive tower. The two clocks are independent. -/
def WordAt (c : ℕ) : Prop := ∃ i j h : ℕ, i ≤ h ∧ j ≤ h ∧
  ∀ t : ℕ, shortcutStep^[i] (c-1+2^h*t) = shortcutStep^[j] (3*c-1+2^h*(3*t))

private theorem lift_at (x i h t : ℕ) (le : i ≤ h) :
    shortcutStep^[i] (x+2^h*t)=shortcutStep^[i] x+
      (2^(h-i)*shortcutSlope i x)*t := by
  have eq : 2^h*t=2^i*(2^(h-i)*t) := by
    rw [← Nat.mul_assoc,← pow_add, Nat.add_sub_of_le le]
  rw [eq,shortcutIterate_add_pow];ring

private theorem binary_exponent {a b x y : ℕ} (ox : Odd x) (oy : Odd y)
    (equal : 2^a*x=2^b*y) : a=b := by
  have ruled {p q u v : ℕ} (od : Odd u) (h : 2^p*u=2^q*v) (lt : p<q) : False := by
    obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le (show p+1 ≤ q by omega)
    rw [hk,pow_add,pow_succ] at h
    have m : 2^p*u=2^p*(2*(2^k*v)) := by convert h using 1;ring
    have even:=Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos p) m
    obtain ⟨l,odd⟩:=od
    omega
  rcases lt_trichotomy a b with l|e|l
  · exact False.elim (ruled ox equal l)
  · exact e
  · exact False.elim (ruled oy equal.symm l)

private theorem arith_word (c : ℕ) : WordAt c ↔
    ∃ j : ℕ, shortcutStep^[j] (c-1)=shortcutStep^[j] (3*c-1) ∧
      shortcutSlope j (c-1)=3*shortcutSlope j (3*c-1) := by
  constructor
  · rintro ⟨i,j,h,li,lj,all⟩
    have meet:=all 0
    simp only [Nat.mul_zero,Nat.add_zero] at meet
    have more:=all 1
    rw [lift_at _ _ _ _ li,lift_at _ _ _ _ lj,meet] at more
    simp only [Nat.mul_one,Nat.add_right_inj] at more
    have eq : 2^(h-i)*shortcutSlope i (c-1)=2^(h-j)*(3*shortcutSlope j (3*c-1)) := by
      rw [more];ring
    have odd (d x : ℕ) : Odd (shortcutSlope d x) := by
      rw [shortcutSlope_eq_three_pow];exact (by decide : Odd 3).pow
    have ex:=binary_exponent (odd ..) ((by decide : Odd 3).mul (odd ..)) eq
    have ij : i=j := by omega
    subst i
    exact ⟨j,meet,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) eq⟩
  · rintro ⟨j,meet,sl⟩
    refine ⟨j,j,j,le_rfl,le_rfl,fun t => ?_⟩
    rw [shortcutIterate_add_pow,shortcutIterate_add_pow,meet,sl];ring

/-- Once the two numerical orbits agree, all future prefixes have the same
continuation slope. A first synchronous point meeting extends to a uniform
word if and only if its two parameter slopes already agree there. -/
theorem word_iff_first {c J : ℕ} (hit : shortcutStep^[J] (c-1)=shortcutStep^[J] (3*c-1))
    (first : ∀ i<J, shortcutStep^[i] (c-1) ≠ shortcutStep^[i] (3*c-1)) :
    WordAt c ↔ shortcutSlope J (c-1)=3*shortcutSlope J (3*c-1) := by
  rw [arith_word]
  constructor
  · rintro ⟨i,meet,slope⟩
    have le : J ≤ i := by by_contra! lt;exact first i lt meet
    obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le le
    rw [shortcutSlope_add,shortcutSlope_add,hit,← Nat.mul_assoc] at slope
    have pos : 0<shortcutSlope a (shortcutStep^[J] (3*c-1)) := by
      rw [shortcutSlope_eq_three_pow];positivity
    exact Nat.eq_of_mul_eq_mul_right pos slope
  · exact fun h => ⟨J,hit,h⟩

/-- The first numerical contact between 80 and 242 is skew. They subsequently
meet at equal time 61 at 2, but no ordinary word on any neighbourhood realizes
a family meeting there or at any other pair of clocks. -/
theorem point_only :
    shortcutStep^[54] 242=80 ∧ shortcutStep^[61] 80=2 ∧ shortcutStep^[61] 242=2 ∧
    shortcutOddCount 61 80=28 ∧ shortcutOddCount 61 242=34 ∧ ¬WordAt 81 := by
  have all : ((List.range 61).all fun i => decide (shortcutStep^[i] 80 ≠ shortcutStep^[i] 242))=true := by decide +kernel
  have lo : shortcutStep^[61] 80=2 := by decide
  have hi : shortcutStep^[61] 242=2 := by decide
  have first (i : ℕ) (lt : i<61) : shortcutStep^[i] 80 ≠ shortcutStep^[i] 242 :=
    of_decide_eq_true (List.all_eq_true.mp all i (List.mem_range.mpr lt))
  refine ⟨by decide,lo,hi,by decide,by decide,fun h => ?_⟩
  have impossible:=(word_iff_first (c:=81) (lo.trans hi.symm) first).mp h
  exact (by decide : shortcutSlope 61 80 ≠ 3*shortcutSlope 61 242) impossible
#print axioms word_iff_first
#print axioms point_only

#print axioms never
#print axioms all_clocks
#print axioms independent
end CollatzConjecture.TowerClockAntiphase
