import Collatz.Community.Ledger.PairedJointOrder

/-!
# Explicit ordinary meetings at the two signed centers

The witnesses come from the negative dynamics of -(2^63 r + 5).
We verify the positive affine identities directly in the kernel.
They pay the actual H and J prices without the uniform-price estimate.
-/
namespace CollatzConjecture.PairedDirect
open PairedOrbitCover PairedGapTransfer Function
local notation "T" => shortcutStep
set_option maxHeartbeats 8000000
set_option maxRecDepth 65000

private theorem affine {k a y c : ℕ} (h : T^[k] a=y)
    (s : shortcutSlope k a=c) (t : ℕ) :
    T^[k] (a+2^k*t)=y+c*t := by rw [shortcutIterate_add_pow,h,s]

private theorem first (u : ℕ) (p : 0<u) :
    T^[341] (B (2^278*u-1295)) = 3^201*u-1 := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  let a := 2^341-(2^63*1295+5)
  have h : T^[341] a=3^201-1 := by decide +kernel
  have s : shortcutSlope 341 a=3^201 := by decide +kernel
  rw [show B (2^278*(w+1)-1295)=a+2^341*w by unfold B a; omega,affine h s]
  omega

private theorem second (u : ℕ) (p : 0<u) :
    T^[360] (B (2^297*u-1)) = 3^190*u-17 := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  let a := 2^360-(2^63+5)
  have h : T^[360] a=3^190-17 := by decide +kernel
  have s : shortcutSlope 360 a=3^190 := by decide +kernel
  rw [show B (2^297*(w+1)-1)=a+2^360*w by unfold B a; omega,affine h s]
  omega

private theorem join (u : ℕ) :
    T^[117] (C (2^50*(u+1)-1))=T^[113] (B (2^50*(u+1)-1)) := by
  let a := 2^117-(2^67+17)
  let b := 2^113-(2^63+5)
  have h : T^[117] a=T^[113] b := by decide +kernel
  have s : shortcutSlope 117 a=shortcutSlope 113 b := by decide +kernel
  rw [show C (2^50*(u+1)-1)=a+2^117*u by unfold C a; omega,
    show B (2^50*(u+1)-1)=b+2^113*u by unfold B b; omega,
    shortcutIterate_add_pow,shortcutIterate_add_pow,h,s]

theorem H {n : ℕ} (trit : 3^201 ∣ n+1) :
    Hit n (n/2^40+1) := by
  obtain ⟨u,h⟩ := trit
  have p : 0<u := by omega
  refine Or.inr ⟨2^278*u-1295,by omega,?_,0,341,?_⟩
  · rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by decide)]
    omega
  rw [first _ p,iterate_zero_apply]; omega

theorem binary_J {n : ℕ} (dy : 2^50 ∣ n+1) :
    Hit (C n) (threshold n) := by
  obtain ⟨u,h⟩ := dy
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by omega)
  refine Or.inr ⟨n,by omega,wide _ (by omega),117,113,?_⟩
  rw [show n=2^50*(w+1)-1 by omega]
  exact join w

/-- The congruence of the paid index is explicit. The required number
    of additional signed turns is given by just one integer comparison. -/
theorem signed_J {m u : ℕ} (o : 0<u)
    (price : 2^(364+11*m) ≤ 1184256*3^(190+7*m)) :
    let v := 3^(190+7*m)*u
    let p := 2^(364+11*m)*u-1
    0<p ∧ p<threshold v ∧ T^[360+11*m] (B p) = C v := by
  dsimp only
  have paid := Nat.mul_le_mul_right u price
  have lo := Nat.mul_le_mul_right (3^(190+7*m)*u)
    (Nat.mul_le_mul_left 4608 (band (3^(190+7*m)*u)).1)
  rw [Nat.mul_assoc] at paid
  have pub : 2^(364+11*m)*u=2^297*(2^(11*m)*(2^67*u)) := by
    rw [←Nat.mul_assoc (2^(11*m)),←pow_add,←Nat.mul_assoc,←pow_add]
    congr 2
    omega
  have p : 0<2^(11*m)*(2^67*u) :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (Nat.two_pow_pos _) o)
  have big : 1<2^(364+11*m)*u := by rw [pub]; omega
  refine ⟨by omega,?_,?_⟩
  · unfold threshold
    omega
  rw [pub,Nat.add_comm 360,iterate_add_apply,second _ p,
    Nat.mul_left_comm,PairedSignedLift.laps _ _ (Nat.mul_pos (Nat.pow_pos (by decide))
      (Nat.mul_pos (Nat.two_pow_pos _) o))]
  unfold C
  rw [pow_add 3 190,pow_mul 3 7,show 3^7=2187 by decide]
  congr 1
  ring

set_option exponentiation.threshold 6000 in
/-- All cofactors, including the minimum tariff. -/
theorem trit_J {v : ℕ} (o : 0<v) (dv : 3^3347 ∣ v) :
    Hit (C v) (threshold v) := by
  obtain ⟨u,rfl⟩ := dv
  have c := signed_J (m:=451) (Nat.pos_of_mul_pos_left o) (by decide +kernel)
  exact Or.inr ⟨_,c.1,c.2.1,0,360+11*451,c.2.2.symm⟩

theorem joint {n : ℕ} (dy : 2^50 ∣ n+1) (trit : 3^201 ∣ n+1) :
    Hit n (n/2^40+1) ∧ Hit (C n) (threshold n) :=
  ⟨H trit,binary_J dy⟩

theorem tail {j : ℕ} (o : 201≤j) :
    Hit (6^j-1) ((6^j-1)/2^40+1) ∧ Hit (C (6^j-1)) (threshold (6^j-1)) := by
  have z : 6^j-1+1=2^j*3^j := by
    rw [←mul_pow,show (2:ℕ)*3=6 by decide]
    have := Nat.pow_pos (a:=6) (n:=j) (by decide)
    omega
  apply joint
  · rw [z]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  rw [z]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ o) _

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

private def step (n : ℕ) : ℕ :=
  bif n%2 == 0 then n/2 else (3*n+1)/2

private def reaches (n : ℕ) : ℕ → Bool
  | 0 => n==1
  | k+1 => n==1 || reaches (step n) k

private theorem sound (x k : ℕ) (h : reaches x k = true) : Same x 1 := by
  induction k generalizing x with
  | zero =>
    simp [reaches] at h
    exact ⟨0,0,h⟩
  | succ k ih =>
    rw [reaches,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨0,0,eq_of_beq h⟩
    obtain ⟨i,j,e⟩ := ih _ h
    have s : shortcutStep x = step x := by
      rw [shortcutStep_eq_ite_mod]
      by_cases a : x%2 = 0 <;> simp [step,a]
    exact ⟨i+1,j,by rw [Function.iterate_succ_apply,s,e]⟩

private def check (f : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => reaches (f (k+1)) 3500 && check f k

private theorem checked {f : ℕ → ℕ} {j k : ℕ} (h : check f k)
    (o : 0<j) (u : j ≤ k) : Same (f j) 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [check,Bool.and_eq_true] at h
    rcases u.eq_or_lt with rfl | lt
    · exact sound _ _ h.1
    exact ih h.2 (by omega)


/-- Split the finite checks into bounded batches for kernel reduction. -/
private def slice (f : ℕ → ℕ) (a b : ℕ) := ∀ j, a<j → j ≤ b → Same (f j) 1

private theorem checked_slice {f : ℕ → ℕ} {a b : ℕ}
    (h : check (fun j => f (a+j)) (b-a)) : slice f a b := by
  intro j o u
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le o.le
  exact checked (j:=k) h (by omega) (by omega)

private theorem glue {f : ℕ → ℕ} {a b c : ℕ}
    (x : slice f a b) (y : slice f b c) : slice f a c := by
  intro j o u
  by_cases l : j ≤ b
  · exact x j o l
  exact y j (by omega) u

private def base (j : ℕ) := 6^j-1
private def right (j : ℕ) := C (6^j-1)

private theorem base_52 : slice base 0 52 := by
  apply checked_slice
  decide +kernel

private theorem base_75 : slice base 52 75 := by
  apply checked_slice
  decide +kernel

private theorem base_94 : slice base 75 94 := by
  apply checked_slice
  decide +kernel

private theorem base_108 : slice base 94 108 := by
  apply checked_slice
  decide +kernel

private theorem base_121 : slice base 108 121 := by
  apply checked_slice
  decide +kernel

private theorem base_134 : slice base 121 134 := by
  apply checked_slice
  decide +kernel

private theorem base_145 : slice base 134 145 := by
  apply checked_slice
  decide +kernel

private theorem base_154 : slice base 145 154 := by
  apply checked_slice
  decide +kernel

private theorem base_162 : slice base 154 162 := by
  apply checked_slice
  decide +kernel

private theorem base_170 : slice base 162 170 := by
  apply checked_slice
  decide +kernel

private theorem base_178 : slice base 170 178 := by
  apply checked_slice
  decide +kernel

private theorem base_186 : slice base 178 186 := by
  apply checked_slice
  decide +kernel

private theorem base_194 : slice base 186 194 := by
  apply checked_slice
  decide +kernel

private theorem base_200 : slice base 194 200 := by
  apply checked_slice
  decide +kernel

theorem small {j : ℕ} (o : 0<j) (h : j<201) : Same (6^j-1) 1 := by
  have all : slice base 0 200 :=
    glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (base_52) base_75) base_94) base_108) base_121) base_134) base_145) base_154) base_162) base_170) base_178) base_186) base_194) base_200
  exact all j o (by omega)

private theorem right_36 : slice right 0 36 := by
  apply checked_slice
  decide +kernel

private theorem right_49 : slice right 36 49 := by
  apply checked_slice
  decide +kernel

theorem smallC {j : ℕ} (o : 0<j) (h : j<50) : Same (C (6^j-1)) 1 := by
  have all : slice right 0 49 :=
    glue (right_36) right_49
  exact all j o (by omega)


/-- No initial exponents are omitted. Both prices are the original prices. -/
theorem six {j : ℕ} (o : 0<j) :
    Hit (6^j-1) ((6^j-1)/2^40+1) ∧ Hit (C (6^j-1)) (threshold (6^j-1)) := by
  by_cases l : 201≤j
  · exact tail l
  refine ⟨Or.inl (small o (by omega)),?_⟩
  by_cases hi : 50≤j
  · apply binary_J
    have z : 6^j-1+1=2^j*3^j := by
      rw [←mul_pow,show (2:ℕ)*3=6 by decide]
      have := Nat.pow_pos (a:=6) (n:=j) (by decide)
      omega
    rw [z]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _
  exact Or.inl (smallC o (by omega))

#print axioms six
#print axioms H
#print axioms binary_J
#print axioms signed_J
#print axioms trit_J
#print axioms joint
#print axioms tail
end CollatzConjecture.PairedDirect
