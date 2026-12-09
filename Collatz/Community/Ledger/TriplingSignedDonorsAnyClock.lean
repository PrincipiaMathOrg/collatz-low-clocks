import Collatz.Ledger.TriplingClockTwentyFiveMinusFiveRemainderTwoPaidWindow
import Collatz.Ledger.GapTwoDyadicAdaptive

namespace CollatzConjecture.TriplingSignedDonorsAnyClock
open Function

private theorem iterate_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y t : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Evaluate this integer inequality per physical row. It suffices for the
source of the J-step donor to lie in the available initial interval. -/
theorem source_price {C d D g u v H a J : ℕ}
    (shape : 3^D*u=1+2^g*v) (fac : v+5=2^H*a) (discount : J+3≤H)
    (row : C*3^D ≤ 2^(d+g+(H-J))) : C*(2^J*a-1)<2^d*u := by
  by_cases zero : C=0
  · subst C; simp only [zero_mul]; have hu : 0<u := by by_contra! h; rw [show u=0 by omega,mul_zero] at shape; omega
    positivity
  let scale := 2^(H-J)
  let n := 2^J*a
  have z : v+5=scale*n := by
    change v+5=2^(H-J)*(2^J*a)
    rw [←mul_assoc,←pow_add, Nat.sub_add_cancel (by omega : J≤H),←fac]
  have large : 8 ≤ scale := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤H-J by omega)
  have npos : 0<n := by by_contra! he; rw [show n=0 by omega, mul_zero] at z; omega
  have paidScale : scale*(n-1)≤v := by
    rw [Nat.mul_sub,Nat.mul_one]; omega
  have raw : 2^(d+g)*v < 3^D*(2^d*u) := by
    rw [pow_add, mul_assoc, show 3^D*(2^d*u)=2^d*(3^D*u) by ring, shape]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have row' : C*3^D≤2^(d+g)*scale := by simpa only [scale,pow_add (2:ℕ) (d+g) (H-J)] using row
  have strict : (2^(d+g)*scale)*(C*(n-1)) < (2^(d+g)*scale)*(2^d*u) := by
    calc
      _ = (C*2^(d+g))*(scale*(n-1)) := by ring
      _ ≤ (C*2^(d+g))*v := Nat.mul_le_mul_left _ paidScale
      _ = C*(2^(d+g)*v) := by ring
      _ < C*(3^D*(2^d*u)) := by
        exact Nat.mul_lt_mul_of_pos_left raw (Nat.pos_of_ne_zero zero)
      _ = (C*3^D)*(2^d*u) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ row'
  exact Nat.lt_of_mul_lt_mul_left strict

/-- The input interval may be instantiated with 64, 869, or any verified
factor. The signed comparison and the price are independent of the clock. -/
theorem parent_of_signed_donor {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {C d D g u v k r a J : ℕ} (hg : 2≤g) (hu : 0<u) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+2^g*v) (hk : 0<k) (ha : 0<a) (fac : v+5=2^(3*k+r)*a)
    (base : C<2^d) (hj : 0<J) (discount : J+3≤3*k+r)
    (row : C*3^D ≤ 2^(d+g+(3*k+r-J)))
    (initial : ∀ n, 0<n → C*n<2^d*u → (P n ↔ P 1))
    (ordinary : P (2^r*(3^(2*k)*a)-5) ↔ P (3^J*a-1)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have pos : 2≤2^J*a :=
    (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤J by omega)).trans (Nat.le_mul_of_pos_right _ ha)
  have pay := initial (2^J*a-1) (by omega) (source_price shape fac discount row)
  have donor := (iterate_label hp (adaptive_odd_shift J a ha)).symm.trans pay
  have signed : v=2^(3*k)*(2^r*a)-5 := by rw [pow_add,mul_assoc] at fac; omega
  have exit : P v ↔ P (2^r*(3^(2*k)*a)-5) := by
    rw [signed]
    have h := shortcut_signedFive_periods_of_positive hk (show 0<2^r*a by positivity)
    rw [show 3^(2*k)*(2^r*a)=2^r*(3^(2*k)*a) by ring] at h
    exact iterate_label hp h
  have lower := (iterate_label hp (shortcutFork_halvings d u)).trans
    (initial u hu (Nat.mul_lt_mul_of_pos_right base hu))
  have upper := triplingUpperHalving_upperLabel hp hu hg phase shape
  exact lower.trans (upper.trans (exit.trans (ordinary.trans donor))).symm

private theorem signed_exit_two_295 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {N : ℕ} (h : N%512=295) : P (2^2*N-5) ↔ P (N-1) := by
  let j := N/512
  have rep : N=295+512*j := by dsimp [j]; omega
  have eqn : shortcutStep^[11] (2^2*N-5)=shortcutStep^[9] (N-1) := by
    rw [show 2^2*N-5=1175+2^11*j by omega,show N-1=294+2^9*j by omega,
      shortcutIterate_add_pow,shortcutIterate_add_pow,
      show shortcutStep^[11] 1175=shortcutStep^[9] 294 by decide,
      show shortcutSlope 11 1175=shortcutSlope 9 294 by decide]
  exact (iterate_label hp eqn).trans ((iterate_label hp (rfl : shortcutStep^[9] (N-1)=_)).symm)


/-- The ordinary exit at phases zero and one, and a residue modulo 512 at
phase two, can be applied on every row satisfying the indicated price. -/
theorem parent_of_ordinary_exit {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {C d D g u v k r a : ℕ} (hg : 2 ≤ g) (hu : 0 < u) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+2^g*v) (hk : 0 < k) (ha : 0 < a) (fac : v+5=2^(3*k+r)*a)
    (base : C < 2^d) (margin : 3 ≤ k+r) (row : C*3^D ≤ 2^(d+g+(k+r)))
    (initial : ∀ n, 0 < n → C*n < 2^d*u → (P n ↔ P 1))
    (exit : ((r=0 ∨ r=1) ∧ TriplingClockTwentyFiveMinusFiveOrdinaryExit (3^(2*k)*a)) ∨
        (r=2 ∧ (3^(2*k)*a)%512=295)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  apply parent_of_signed_donor (J:=2*k) hp hg hu phase shape hk ha fac base
    (by omega) (by omega) (by simpa only [show 3*k+r-2*k=k+r by omega] using row) initial
  rcases exit with ⟨hr, hN⟩ | ⟨rfl, hN⟩
  · exact triplingClockTwentyFiveMinusFive_ordinaryExit hp hr hN
  · exact signed_exit_two_295 hp hN

/-- A generator can also use the folded exit on a different clock by checking
its terminal price directly at that row's original parent. -/
theorem parent_of_paid_fold {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {C d D g u v k a N j A s t : ℕ} (hg : 2 ≤ g) (hu : 0 < u)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v)
    (hk : 2 ≤ k) (ha : 0 < a) (fac : v+5=9*(2^(3*k+2)*a))
    (base : C < 2^d) (row : C*3^D ≤ 2^(d+g+(k+1)))
    (initial : ∀ n, 0 < n → C*n < 2^d*u → (P n ↔ P 1))
    (hN : N=3^(2*k+2)*a) (digits : N%256=5)
    (fold : 4+243*(N/256)=1+4^j*(2*A)) (hj : 14 ≤ j)
    (terminal : 3^j*A+1=2*(2^s*t))
    (route : ((3^s*t)%4=3 ∧ 214*(2*(2^s*t)) ≤ 2^d*u) ∨
       (8 ≤ s ∧ 2917*(2*(2^s*t)) ≤ 2^d*u))
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have hA : 0 < A := by
    by_contra! h
    simp only [show A=0 by omega, Nat.mul_zero, Nat.add_zero] at fold
    omega
  have ht : 0 < t := by
    by_contra! h
    simp only [show t=0 by omega, Nat.mul_zero] at terminal
    omega
  have ternary := triplingClockTwentyFiveMinusFive_ternaryOneOfPaidFold hj terminal
  have pair : P (4*(2^s*t)-1) ↔ P (4*(2^s*t)) := by
    rcases route with ⟨contact, price⟩ | ⟨window, price⟩
    · exact triplingAdjacentOdd_of_ternaryOnePaidFold hp hw ht rfl contact ternary price below
    · exact triplingAdjacentOdd_of_ternaryOnePaidWindow hp hw ht rfl window ternary price below
  have link := triplingClockTwentyFiveMinusFive_remainderTwoDonorOfFoldedPair hp digits hA fold terminal pair
  have hscale : 3^(2*k)*(9*a)=N := by rw [hN,pow_add]; ring
  have hdonor : 3^(2*k+1)*(9*a)=3*N := by rw [←hscale,pow_succ]; ring
  apply parent_of_signed_donor (k:=k) (r:=2) (a:=9*a) (J:=2*k+1) hp hg hu phase shape
    (by omega) (by positivity) (by rw [fac]; ring) base (by omega) (by omega)
    (by simpa only [show 3*k+2-(2*k+1)=k+1 by omega] using row) initial
  simpa only [show (2:ℕ)^2=4 by decide,hscale,hdonor] using link

#print axioms parent_of_ordinary_exit
#print axioms parent_of_paid_fold

#print axioms source_price
#print axioms parent_of_signed_donor
end CollatzConjecture.TriplingSignedDonorsAnyClock
