import Collatz.Community.Ledger.OneFamilyCofinalRetainedSource

/-! Arbitrarily large live members of the new parent progression. We
use a short modular power certificate and the existing odd-run lemma. -/
namespace CollatzConjecture.Row314ZeroCofinal
open private binaryPower binaryPower_spec affine_run Prefix prefix_ge odd_run survives from
  Collatz.Community.Ledger.OneFamilyCofinalRetainedSource
open TriplingOneFamilySparseRequests (RequestRay parent source sparse_of_request sparse)
open OneFamilyRetainedSource (live)

set_option maxHeartbeats 16000000
set_option maxRecDepth 80000

abbrev start (t : ℕ) := 25959+7739670528*t
abbrev top (t : ℕ) := 105259+31381059609*t
private abbrev D := 31381059609
private abbrev H := 20920706406

theorem prefix_ok : Prefix 17 25959 7739670528 := by
  unfold Prefix
  decide +kernel

theorem top_eq (t : ℕ) : shortcutStep^[17] (start t)=top t := by
  unfold start top
  rw [affine_run 17 25959 7739670528 t (by decide),
    show shortcutStep^[17] 25959=105259 by decide +kernel,
    show shortcutSlope 17 25959*(7739670528/2^17)=31381059609 by decide +kernel]

private theorem period (m : ℕ) : 2^(H*m) ≡ 1 [MOD D] := by
  have cert := binaryPower_spec D 35 H (by decide)
  rw [show binaryPower D 35 H=1 by decide +kernel] at cert
  rw [pow_mul]
  simpa only [one_pow] using cert.symm.pow m

theorem parameters (M : ℕ) : ∃ t h, M<t ∧ top t+1=105260*2^h := by
  let m := D*(M+1)+1
  let h := H*m
  have congr := period m
  change 2^h%D=1%D at congr
  rw [show 1%D=1 by decide] at congr
  have eq := Nat.mod_add_div (2^h) D
  rw [congr] at eq
  have pow : h < 2^h := Nat.lt_two_pow_self
  have gt : m < 2^h := lt_of_le_of_lt (Nat.le_mul_of_pos_left m (by decide : 0<H)) pow
  refine ⟨105260*(2^h/D),h,?_,?_⟩
  · dsimp only [m,D] at gt
    dsimp only [D] at eq ⊢
    omega
  · unfold top
    dsimp only [D] at eq ⊢
    omega

theorem survives_shape {t h : ℕ} (shape : top t+1=105260*2^h) : live (start t) := by
  have early (i : ℕ) (le : i≤17) : start t ≤ shortcutStep^[i] (start t) :=
    prefix_ge prefix_ok t i le
  have low := early 17 le_rfl
  rw [top_eq] at low
  have horizon : Nat.size (start t) ≤ h+17 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    change start t < 2^h*131072
    omega
  apply survives
  intro i hi
  by_cases small : i≤17
  · exact early i small
  let z := i-17
  have hz : z≤h := by dsimp [z]; omega
  have clock : i=z+17 := by dsimp [z]; omega
  let v := 105260*2^(h-z)
  have vp : 0<v := by unfold v; positivity
  have form : 2^z*v=105260*2^h := by
    unfold v
    rw [←Nat.mul_assoc,Nat.mul_comm (2^z) 105260,Nat.mul_assoc,←pow_add,
      Nat.add_sub_of_le hz]
  have eq : top t=2^z*v-1 := by omega
  rw [clock,Function.iterate_add_apply,top_eq,eq,odd_run z _ vp]
  have ge := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 2≤3) z)
  omega

private def q0 : RequestRay := ⟨615,576,154,144⟩

theorem issued {t : ℕ} (yes : live (start t)) :
    TriplingMersenneSupport.S (6490+1934917632*t) := by
  have mem : q0∈TriplingMersenneSupport.paperRequests := by
    apply List.mem_append_left
    decide +kernel
  let k := 44+13436928*t
  have pe : parent q0 k=6490+1934917632*t := by
    change 154+144*(44+13436928*t)=6490+1934917632*t
    omega
  have se : source q0 k=start t := by
    change 615+576*(44+13436928*t)=25959+7739670528*t
    omega
  rw [←pe]
  exact sparse_of_request mem (by decide) (by rw [pe]; omega) (by rw [se]; exact yes)

theorem cofinal (M : ℕ) : ∃ t, M<t ∧ TriplingMersenneSupport.S (6490+1934917632*t) := by
  obtain ⟨t,h,lt,shape⟩ := parameters M
  exact ⟨t,lt,issued (survives_shape shape)⟩

#print axioms prefix_ok
#print axioms top_eq
#print axioms parameters
#print axioms survives_shape
#print axioms issued
#print axioms cofinal
end CollatzConjecture.Row314ZeroCofinal
