import Collatz.Ledger.PowerInteriorReturn

/-!
# An unbounded family at the strict reverse trit price

For each t choose D = 3 + an odd multiple of 3^(t+24). A word of
length t+26 wins a factor 6921 even when the original endpoint
exceeds its start by a factor of at least (3/2)^t.
-/
namespace CollatzConjecture.PowerInterior
set_option maxHeartbeats 4800000
set_option maxRecDepth 65000

variable {j t s a D h r N y : ℕ}

/-- Each cubing provides one more ternary digit. -/
theorem cube {A : ℕ} (p : 3^(j+1) ∣ A+1) : 3^(j+1+1) ∣ A^3+1 := by
  have d : 3 ∣ A+1 := dvd_trans (show 3 ∣ 3^(j+1) from dvd_pow_self _ (by omega)) p
  obtain ⟨v,w⟩:=d
  have e : A=3*(v-1)+2 := by omega
  have f : A^3+1=(A+1)*3*(3*(v-1)^2+3*(v-1)+1) := by rw [e]; ring
  rw [f,pow_succ]
  exact dvd_mul_of_dvd_left (mul_dvd_mul_right p 3) _

theorem lift (j s : ℕ) : 3^(j+1) ∣ 2^((2*s+1)*3^j)+1 := by
  induction j with
  | zero =>
    rw [pow_zero,mul_one,pow_succ 2,pow_mul]
    have u : ((2:ℕ)^2)^s ≡ 1 [MOD 3] := by
      simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow s
    exact Nat.modEq_zero_iff_dvd.mp
      (((u.mul_right 2).add_right 1).trans (show 1*2+1 ≡ 0 [MOD 3] by decide))
  | succ j ih =>
    rw [pow_succ 3 j,← mul_assoc _ _ 3,pow_mul _ _ 3]
    exact cube ih

def width (t s : ℕ) := (2*s+1)*3^(t+24)+3

theorem phase (t s : ℕ) : 3^(t+25) ∣ 2^(1+2)+1*2^width t s := by
  have e : 2^(1+2)+1*2^width t s=(2^((2*s+1)*3^(t+24))+1)*8 := by
    unfold width
    rw [pow_add 2 _ 3]
    ring
  rw [e]
  exact dvd_mul_of_dvd_left (lift (t+24) s) _

theorem wide (t s : ℕ) : 50 ≤ width t s := by
  have a := Nat.pow_le_pow_right (n:=3) (by decide) (show 4≤t+24 by omega)
  have b := Nat.le_mul_of_pos_left (3^(t+24)) (show 0<2*s+1 by omega)
  unfold width
  omega

/-- Pick the first crossing of the two slopes. -/
def Band (D a : ℕ) :=
  24≤a ∧ 2^(D+a)≤3^(a+1) ∧ 2*3^(a+1)≤3*2^(D+a)

theorem band (d : 50≤D) : ∃ a, Band D a := by
  have h : ∃ a, 2^(D+a)≤(3:ℕ)^(a+1) := by
    refine ⟨2*D,?_⟩
    calc
      _ = (2^3)^D := by rw [← pow_mul,show D+2*D=3*D by omega]
      _ ≤ (3^2)^D := Nat.pow_le_pow_left (by decide) _
      _ ≤ 3^(2*D+1) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  let a := Nat.find h
  have e : 2^(D+a)≤3^(a+1) := Nat.find_spec h
  have b : 24 ≤ a := by
    by_contra! u
    have v := Nat.pow_le_pow_right (n:=2) (by decide) (show 50≤D+a by omega)
    have w := Nat.pow_le_pow_right (n:=3) (by decide) (show a+1≤24 by omega)
    omega
  refine ⟨a,b,e,?_⟩
  have p : ¬ 2^(D+(a-1))≤3^(a-1+1) :=
    Nat.find_min h (show a-1<a by omega)
  rw [show a-1+1=a by omega] at p
  rw [show D+a=D+(a-1)+1 by omega,pow_succ 2, pow_succ 3]
  omega

theorem allowance (t : ℕ) (v : Band D a) : Budget 6921 (t+25) 1 (a+t) D := by
  have p := v.2.2
  have k : (6921:ℕ)*2^25*3 ≤ 3^25 := by decide
  unfold Budget
  calc
    _ = (6921*2^25)*(2*3^(a+1))*(2^t*3^t) := by
      rw [show a+t+1=a+1+t by omega,pow_add 3 (a+1) t,
        pow_add 2 (t+25) 1,pow_add 2 t 25]
      ring
    _ ≤ (6921*2^25)*(3*2^(D+a))*(2^t*3^t) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p)
    _ = (6921*2^25*3)*(2^(D+a)*(2^t*3^t)) := by ring
    _ ≤ 3^25*(2^(D+a)*(2^t*3^t)) := Nat.mul_le_mul_right _ k
    _ = _ := by rw [← add_assoc D a t,pow_add 2 (D+a) t,pow_add 3 t 25]; ring

theorem growth (v : Band D a) (g : Rise N (a+t) r D y) : 3^t*N ≤ 2^t*y := by
  have p : 2^D*(3^t*(N+1)) ≤ 2^t*(1+2^D*y) := by
    calc
      _ = (2^(D+a))*(2^t*3^t*r) := by
        rw [g.start,pow_add 2 a t,pow_add 2 D a]
        ring
      _ ≤ 3^(a+1)*(2^t*3^t*r) := Nat.mul_le_mul_right _ v.2.1
      _ = _ := by
        rw [← g.endpt,show a+t+1=a+1+t by omega,pow_add 3 (a+1) t]
        ring
  have w : 2^t ≤ 2^D*3^t := (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) t).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^D by positivity)
  rw [mul_add (3^t),mul_one,mul_add (2^D),mul_add (2^t),mul_one,
    mul_left_comm (2^t) (2^D)] at p
  omega

theorem paid (v : Band (width t s) a) (g : Rise N (a+t) r (width t s) y) :
    Test N 6921 (a+t) r (width t s) y (t+23) 2 1 1 := by
  have b:=v.1
  exact ⟨g,by decide,by omega,by decide,by unfold Offset; decide,by omega,phase t s,allowance t v⟩

#print axioms cube
#print axioms lift
#print axioms phase
#print axioms wide
#print axioms band
#print axioms allowance
#print axioms growth
#print axioms paid
end CollatzConjecture.PowerInterior
