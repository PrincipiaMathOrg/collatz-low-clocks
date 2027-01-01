import Collatz.Community.Ledger.OriginalNarrowBandArithmeticNow

namespace CollatzConjecture.OriginalNarrowTwoScaleMeshNow
set_option maxHeartbeats 6000000

private theorem first_cross (X Y u v cap : ℕ)
    (start : 128*X<67*Y)
    (finish : 67*(Y*3^(v*cap))≤128*(X*2^(u*cap))) :
    ∃ j : ℕ, 0<j ∧ j≤cap ∧
      67*(Y*3^(v*j))≤128*(X*2^(u*j)) ∧
      128*(X*2^(u*(j-1)))<67*(Y*3^(v*(j-1))) := by
  let ex : ∃ j : ℕ, 67*(Y*3^(v*j))≤128*(X*2^(u*j)) := ⟨cap,finish⟩
  let j := Nat.find ex
  have hj := Nat.find_spec ex
  have jcap := Nat.find_min' ex finish
  have jp : 0<j := by
    by_contra! bad
    have he : j=0 := by omega
    change 67*(Y*3^(v*j))≤128*(X*2^(u*j)) at hj
    rw [he] at hj
    simp at hj
    omega
  have last : 128*(X*2^(u*(j-1)))<67*(Y*3^(v*(j-1))) := by
    by_contra! bad
    exact (Nat.find_min ex (show j-1<Nat.find ex by change j-1<j;omega)) bad
  exact ⟨j,jp,jcap,hj,last⟩

/-- A coarse step (10 odd and six legal even pads), followed by
one of at most ten of the existing 41/24 fine adjustments.
This reduces the additive ternary depth by 1190 and donor-clock
overhead by 1886 compared with forty repeated fine adjustments. -/
theorem tune_mesh (X Y : ℕ) (hX : 0<X) (hY : 0<Y)
    (hlo : Y<3*X) (hhi : 2*X≤Y) :
    ∃ i j : ℕ, i≤4 ∧ j≤10 ∧
      67*(Y*3^(10*i)*3^(41*j))≤128*(X*2^(16*i)*2^(65*j)) ∧
      32*(X*2^(16*i)*2^(65*j))<17*(Y*3^(10*i)*3^(41*j)) := by
  have start : 128*X<67*Y := by omega
  have coarseCap : 67*(Y*3^(10*5))≤128*(X*2^(16*5)) := by
    have c : 201*(3:ℕ)^(10*5)<128*(2:ℕ)^(16*5) := by decide +kernel
    calc
      _ = (67*3^(10*5))*Y := by ring
      _ ≤ (67*3^(10*5))*(3*X) := Nat.mul_le_mul_left _ hlo.le
      _ = (201*3^(10*5))*X := by ring
      _ ≤ (128*2^(16*5))*X := Nat.mul_le_mul_right _ c.le
      _ = _ := by ring
  obtain ⟨c,cp,cc,hit,miss⟩ := first_cross X Y 16 10 5 start coarseCap
  let i := c-1
  let A := X*2^(16*i)
  let Z := Y*3^(10*i)
  have ic : i≤4 := by dsimp [i];omega
  have hmiss : 128*A<67*Z := miss
  have hit' : 67*(Z*3^10)≤128*(A*2^16) := by
    rw [show 10*c=10*i+10 by dsimp [i];omega,
      show 16*c=16*i+16 by dsimp [i];omega,pow_add,pow_add] at hit
    simpa only [A,Z,mul_assoc] using hit
  have fineCap : 67*(Z*3^(41*10))≤128*(A*2^(65*10)) := by
    have cert : (2:ℕ)^16*3^(41*10)≤3^10*2^(65*10) := by decide +kernel
    have hh : 3^10*(67*(Z*3^(41*10)))≤3^10*(128*(A*2^(65*10))) := calc
      _ = 3^(41*10)*(67*(Z*3^10)) := by ring
      _ ≤ 3^(41*10)*(128*(A*2^16)) := Nat.mul_le_mul_left _ hit'
      _ = (2^16*3^(41*10))*(128*A) := by ring
      _ ≤ (3^10*2^(65*10))*(128*A) := Nat.mul_le_mul_right _ cert
      _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hh (by positivity)
  obtain ⟨j,jp,jc,jgood,jlast⟩ := first_cross A Z 65 41 10 hmiss fineCap
  let a := A*2^(65*(j-1))
  let z := Z*3^(41*(j-1))
  have ae : A*2^(65*j)=a*2^65 := by
    dsimp [a]
    rw [show 65*j=65*(j-1)+65 by omega,pow_add]
    ring
  have ze : Z*3^(41*j)=z*3^41 := by
    dsimp [z]
    rw [show 41*j=41*(j-1)+41 by omega,pow_add]
    ring
  have constant : 32*67*(2:ℕ)^65<17*128*(3:ℕ)^41 := by decide +kernel
  have last : 128*a<67*z := jlast
  have less : 128*(32*(A*2^(65*j)))<128*(17*(Z*3^(41*j))) := calc
    _ = (32*2^65)*(128*a) := by rw [ae];ring
    _ < (32*2^65)*(67*z) := Nat.mul_lt_mul_of_pos_left last (by positivity)
    _ = (32*67*2^65)*z := by ring
    _ ≤ (17*128*3^41)*z := Nat.mul_le_mul_right _ constant.le
    _ = _ := by rw [ze];ring
  exact ⟨i,j,ic,jc,jgood,Nat.lt_of_mul_lt_mul_left less⟩

#print axioms tune_mesh
end CollatzConjecture.OriginalNarrowTwoScaleMeshNow
