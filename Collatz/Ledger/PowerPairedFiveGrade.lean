import Collatz.Ledger.PowerPairedFiveOrder

/-!
# An independent price at every rejected value plus five

The grade 2i+3j stays constant when three binary factors become
two ternary ones. For a tie in the stripped cofactor, the first
possible unpaid grade at panel height n is 3n+4.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse Pinned)
open PowerCofactorJoins (A B left)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early minfail)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line zero_line)
open PowerSixShort (turn)
open PowerPairedSlide (half)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z n e X M : ℕ}

theorem FirstFive.pay (g : FirstFive s r n) (d : U s) (o : v%2=1)
    (small : v < r ∨ (v=r ∧ 2*i+3*j < 3*n+4)) (high : 5 < 2^i*3^j*v) :
    s.P (2^i*3^j*v-5) := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    by_cases large : 3 ≤ i
    · obtain ⟨a,rfl⟩ : ∃ a, i=a+3 := ⟨i-3,by omega⟩
      have v₀ : 0<v := by omega
      have p : 0<2^a*3^j*v := by positivity
      have e := shortcut_signedFive_periods_of_positive (by decide : 0<1) p
      rw [show 2^(a+3)*3^j*v=2^(3*1)*(2^a*3^j*v) by ring,
        iterate d.frame.inv (3*1) _,e,
        show 3^(2*1)*(2^a*3^j*v)=2^a*3^(j+2)*v by ring]
      apply ih a (by omega) (by omega)
      rw [show 2^a*3^(j+2)*v=9*(2^a*3^j*v) by ring]
      omega
    have il : i ≤ 2 := by omega
    have floor := g.small
    by_cases jl : j ≤ 2
    · have e := Nat.mul_le_mul_right v (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide : 0<2) il)
        (Nat.pow_le_pow_right (by decide : 0<3) jl))
      exact d.frame.first.earlier _ (by omega) (by omega)
    obtain ⟨a,rfl⟩ : ∃ a, j=a+3 := ⟨j-3,by omega⟩
    have pay : ∀ l, 1 ≤ l → l ≤ a+i+1 → FivePanel s.P (3^l*v) := by
      intro l p b
      rcases small with lt|⟨rfl,eq⟩
      · exact g.lower _ _ o lt p
      exact g.before _ p (by omega)
    have sz (l : ℕ) (p : 1 ≤ l) : 3≤3^l*v :=
      (show 3≤3^l by simpa using Nat.pow_le_pow_right (by decide : 0<3) p).trans
        (Nat.le_mul_of_pos_right _ (by omega))
    interval_cases i
    · rw [show 2^0*3^(a+3)*v=9*(3^(a+1)*v) by ring]
      exact (pay (a+1) (by omega) (by omega)).2.2
    · rw [show 2^1*3^(a+3)*v=6*(3^(a+2)*v) by ring]
      exact (seven_clock d.frame.inv (sz _ (by omega))).mpr (pay (a+2) (by omega) (by omega)).2.1
    rw [show 2^2*3^(a+3)*v=4*(3^(a+3)*v) by ring]
    exact (ten_clock d.frame.inv (sz _ (by omega))).mpr (pay (a+3) (by omega) (by omega)).1

theorem FirstFive.price (g : FirstFive s r n) (d : U s)
    (p : 0<y) (no : ¬s.P y) (e : y+5=2^i*3^j*v) :
    r≤v ∧ (r=v → 3*n+4 ≤ 2*i+3*j) := by
  have pv : v≠0 := by intro a;rw [a,mul_zero] at e;omega
  obtain ⟨k,u,o,eq⟩:=Nat.exists_eq_two_pow_mul_odd pv
  have h : y+5=2^(i+k)*3^j*u := by rw [e,eq,pow_add];ring
  have b : r≤u ∧ (r=u → 3*n+4 ≤ 2*(i+k)+3*j) := by
    by_contra c
    have t := g.pay d (Nat.odd_iff.mp o) (i:=i+k) (j:=j) (by omega) (by omega)
    rw [←h,Nat.add_sub_cancel] at t
    exact no t
  have l : u≤v := by rw [eq];exact Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨b.1.trans l,?_⟩
  intro rv
  have a : r=u := by omega
  have ko : k=0 := by
    by_contra! nz
    have g₀:=Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : 1≤k))
    have u₀ := Nat.odd_iff.mp o
    omega
  simpa only [ko,Nat.add_zero] using b.2 a

theorem FirstFive.attained (g : FirstFive s r n) (d : U s) :
    ∃ y i, 0<y ∧ ¬s.P y ∧ y+5=2^i*3^(n+(2-i))*r ∧ i≤2 := by
  have p := g.odd
  have l := g.floor
  let X := 3^n*r
  have lo : 3≤X := (show 3≤3^n by
    simpa using Nat.pow_le_pow_right (by decide : 0<3) (by omega : 1≤n)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have bad : ¬FivePanel s.P X := g.bad
  by_cases a : s.P (4*X-5)
  · by_cases b : s.P (6*X-5)
    · refine ⟨9*X-5,0,by omega,fun c => bad
        ⟨(ten_clock d.frame.inv lo).mp a,(seven_clock d.frame.inv lo).mp b,c⟩,?_,by omega⟩
      rw [show 9*X-5+5=9*X by omega]
      unfold X
      norm_num
      ring
    refine ⟨6*X-5,1,by omega,b,?_,by omega⟩
    rw [show 6*X-5+5=6*X by omega]
    unfold X
    norm_num
    ring
  refine ⟨4*X-5,2,by omega,a,?_,by omega⟩
  rw [show 4*X-5+5=4*X by omega]
  unfold X
  norm_num [mul_assoc]

#print axioms FirstFive.pay
#print axioms FirstFive.price
#print axioms FirstFive.attained
end CollatzConjecture.PowerPairedPropagation
