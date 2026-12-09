import Collatz.Community.Ledger.TriplingJointClock26Width150
import Collatz.Ledger.TriplingClockTwentyFiveMinusFiveRemainderTwoPaidWindow
import Collatz.Ledger.TriplingClockTwentyNineAffine

namespace CollatzConjecture.TriplingPrunedClockBands
open Function

private theorem label_iter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n m k : ℕ} (h : shortcutStep^[k] n = m) : P n ↔ P m := by
  subst m
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A smaller positive source funds the minus-one exit at every depth.
The ordinary target uses the variable remainder r before its signed exit. -/
private theorem discountedSignedExit {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v k r a J : ℕ} (hd : 10≤d) (cap : d≤39) (phase : D=d+2 ∨ D=d+3)
    (hu : 0<u) (shape : 3^D*u=1+2^25*v) (hk : 0<k) (ha : 0<a)
    (fac : v+5=2^(3*k+r)*a) (below : TriplingAgreementBelowWith W P (2^d*u))
    (hJ : 0<J) (discount : J+13≤3*k+r)
    (ordinary : P (2^r*(3^(2*k)*a)-5) ↔ P (3^J*a-1)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  let B := 2^d*u
  let n := 2^J*a
  have vb : v≤6*B := by
    simpa only [B,one_mul] using triplingUpperCofactor_budget_of_topProfile
      (A:=1) (B:=6) (by omega : D≤42) phase shape (by decide)
  have ratio : v+5=2^(3*k+r-J)*n := by
    rw [fac]; dsimp [n]; rw [←mul_assoc, ←pow_add, Nat.sub_add_cancel (by omega : J≤3*k+r)]
  have large : 8192 ≤ 2^(3*k+r-J) := Nat.pow_le_pow_right (by decide : 0<2) (show 13≤3*k+r-J by omega)
  have size := Nat.mul_le_mul_right n large
  have nz : 2≤n := by
    have p : 2^1≤(2:ℕ)^J := Nat.pow_le_pow_right (by decide) (by omega)
    exact p.trans (Nat.le_mul_of_pos_right _ ha)
  have Rn := TriplingDescentWords.initial_interval hp hw below
    (show 0<n-1 by omega) (lt_of_lt_of_le (show 869*(n-1)<B by omega)
      ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have paid : P (3^J*a-1) ↔ P 1 := (label_iter hp (adaptive_odd_shift J a ha)).symm.trans Rn
  have sg : v=2^(3*k)*(2^r*a)-5 := by
    rw [pow_add,mul_assoc] at fac; omega
  have exit : P v ↔ P (2^r*(3^(2*k)*a)-5) := by
    rw [sg]
    have eqn := shortcut_signedFive_periods_of_positive (show 0<k by omega) (show 0<2^r*a by positivity)
    rw [show 3^(2*k)*(2^r*a)=2^r*(3^(2*k)*a) by ring] at eqn
    exact label_iter hp eqn
  have lo := (label_iter hp (shortcutFork_halvings d u)).trans
    (TriplingDescentWords.initial_interval hp hw below hu
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
        ((show 869<2^10 by decide).trans_le (Nat.pow_le_pow_right (by decide) hd)) hu)
        ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  have upper := triplingUpperHalving_upperLabel hp hu (by decide : 2≤25) phase shape
  exact lo.trans (upper.trans (exit.trans (ordinary.trans paid))).symm

private theorem fold_power_extend (p b j t w : ℕ)
    (base : 384*243*p*3^(2*b+2+j)≤63*512*9*4^j*2^(3*b+2)) :
    384*243*p*3^(2*(b+2*t)+2+(j+t+w)) ≤
      63*512*9*4^(j+t+w)*2^(3*(b+2*t)+2) := by
  have eqL : 3^(2*(b+2*t)+2+(j+t+w))=3^(2*b+2+j)*243^t*3^w := by
    rw [show 2*(b+2*t)+2+(j+t+w)=(2*b+2+j)+5*t+w by omega,pow_add,pow_add,pow_mul]
    rfl
  have eqR : 4^(j+t+w)*2^(3*(b+2*t)+2)=(4^j*2^(3*b+2))*256^t*4^w := by
    rw [show 3*(b+2*t)+2=(3*b+2)+6*t by omega, pow_add (2:ℕ) (3*b+2) (6*t), pow_mul (2:ℕ) 6 t, pow_add (4:ℕ) (j+t) w, pow_add (4:ℕ) j t]
    rw [show (256:ℕ)=4*2^6 by decide,mul_pow]; ring
  have mul := Nat.mul_le_mul (Nat.mul_le_mul base
    (Nat.pow_le_pow_left (by decide : 243≤256) t))
    (Nat.pow_le_pow_left (by decide : 3≤4) w)
  rw [eqL,show 63*512*9*4^(j+t+w)*2^(3*(b+2*t)+2)=63*512*9*(4^(j+t+w)*2^(3*(b+2*t)+2)) by ring,eqR]
  simpa only [Nat.mul_assoc] using mul

private theorem discounted_fold_power {price k j : ℕ} (hk : 13≤k)
    (row : (price=214 ∧ k/2+17≤j) ∨ (price=2917 ∧ k/2+26≤j)) :
    384*243*price*3^(2*k+2+j)≤63*512*9*4^j*2^(3*k+2) := by
  have lift (cut : ℕ) (bound : k/2+cut≤j)
      (oddBase : 384*243*price*3^(2*13+2+(6+cut))≤63*512*9*4^(6+cut)*2^(3*13+2))
      (evenBase : 384*243*price*3^(2*14+2+(7+cut))≤63*512*9*4^(7+cut)*2^(3*14+2)) :
      384*243*price*3^(2*k+2+j)≤63*512*9*4^j*2^(3*k+2) := by
    let w := j-(k/2+cut)
    by_cases parity : k%2=1
    · let t := (k-13)/2
      have a : k=13+2*t := by dsimp [t]; omega
      have b : j=(6+cut)+t+w := by dsimp [t,w]; omega
      rw [a,b]
      exact fold_power_extend _ _ _ _ _ oddBase
    · let t := (k-14)/2
      have a : k=14+2*t := by dsimp [t]; omega
      have b : j=(7+cut)+t+w := by dsimp [t,w]; omega
      rw [a,b]
      exact fold_power_extend _ _ _ _ _ evenBase
  rcases row with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact lift 17 h (by decide) (by decide)
  · exact lift 26 h (by decide) (by decide)

/-- Exact cost of Shakov's folded comparison on all admitted clock-25 depths.
The two extra folds in the previous bound disappear at both terminal prices. -/
theorem signed_discounted_fold_price {N B v k a j A C price : ℕ}
    (hN : N=3^(2*k+2)*a) (digits : N%256=5) (hk : 13≤k) (ha : 0<a)
    (fac : v+5=9*(2^(3*k+2)*a)) (budget : v≤6*B)
    (row : (price=214 ∧ k/2+17≤j) ∨ (price=2917 ∧ k/2+26≤j))
    (fold : 4+243*(N/256)=1+4^j*(2*A)) (terminal : 3^j*A+1=2*C) :
    price*(2*C)≤B := by
  let scale := 512*4^j
  let u := 2^(3*k+2)*a
  have quota : scale*A≤243*N := by
    have par := Nat.mod_add_div N 256
    rw [digits] at par
    rw [show 4^j*(2*A)=2*(4^j*A) by ring] at fold
    dsimp [scale]; rw [Nat.mul_assoc]; omega
  have estimate : scale*(price*(2*C)) ≤ price*3^j*(243*N)+scale*price := by
    calc
      _ = (price*3^j)*(scale*A)+scale*price := by rw [←terminal]; ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ quota) _
  have power : 384*(price*3^j*(243*N)) ≤ scale*(63*(9*u)) := by
    have mult := Nat.mul_le_mul_right a (discounted_fold_power hk row)
    rw [pow_add (3:ℕ) (2*k+2) j] at mult
    rw [hN]; dsimp [scale,u]; convert mult using 1 <;> ring
  have maxPrice : price≤2917 := by rcases row with h|h <;> omega
  have large : 2^20≤(2:ℕ)^(3*k+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have huge : 2^20≤u := large.trans (Nat.le_mul_of_pos_right _ ha)
  change v+5=9*u at fac
  have margin : 63*(9*u)+384*price≤384*B := by omega
  have total : (384*scale)*(price*(2*C))≤(384*scale)*B := by
    calc
      _ = 384*(scale*(price*(2*C))) := by ring
      _ ≤ 384*(price*3^j*(243*N)+scale*price) := Nat.mul_le_mul_left _ estimate
      _ = 384*(price*3^j*(243*N))+scale*(384*price) := by ring
      _ ≤ scale*(63*(9*u))+scale*(384*price) := Nat.add_le_add_right power _
      _ = scale*(63*(9*u)+384*price) := by ring
      _ ≤ scale*(384*B) := Nat.mul_le_mul_left _ margin
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left total (by dsimp [scale]; positivity)

#print axioms signed_discounted_fold_price


/-- At the physical parent price, the earlier minus-one donor pays the
remainder-two exit of Shakov's folded-pair comparison. Both parities of the
signed-period count are covered. -/
theorem clock25_parent_of_paid_fold {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v k a N j A s t : ℕ} (hd : 10≤d) (cap : d≤39)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^25*v)
    (hk : 13≤k) (ha : 0<a) (fac : v+5=9*(2^(3*k+2)*a))
    (hN : N=3^(2*k+2)*a) (digits : N%256=5)
    (fold : 4+243*(N/256)=1+4^j*(2*A)) (terminal : 3^j*A+1=2*(2^s*t))
    (route : (k/2+17≤j ∧ (3^s*t)%4=3) ∨ (k/2+26≤j ∧ 8 ≤ s))
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have hu : 0<u := by
    by_contra! hz
    have : u=0 := by omega
    simp only [this,Nat.mul_zero] at shape
    omega
  have budget : v≤6*(2^d*u) := by
    simpa only [one_mul] using
      triplingUpperCofactor_budget_of_topProfile (A:=1) (B:=6) (by omega : D≤42)
        phase shape (by decide)
  have hA : 0<A := by
    by_contra! h
    simp only [show A=0 by omega,Nat.mul_zero,Nat.add_zero] at fold
    omega
  have ht : 0<t := by
    by_contra! h
    simp only [show t=0 by omega,Nat.mul_zero] at terminal
    omega
  have ternary : (2*(2^s*t))%4782969=1 := triplingClockTwentyFiveMinusFive_ternaryOneOfPaidFold
    (by rcases route with h|h <;> omega : 14≤j) terminal
  have pair : P (4*(2^s*t)-1) ↔ P (4*(2^s*t)) := by
    rcases route with ⟨clock,contact⟩|⟨clock,window⟩
    · exact triplingAdjacentOdd_of_ternaryOnePaidFold hp hw ht rfl contact ternary
        (signed_discounted_fold_price hN digits hk ha fac budget (.inl ⟨rfl,clock⟩) fold terminal) below
    · exact triplingAdjacentOdd_of_ternaryOnePaidWindow hp hw ht rfl window ternary
        (signed_discounted_fold_price hN digits hk ha fac budget (.inr ⟨rfl,clock⟩) fold terminal) below
  have link := triplingClockTwentyFiveMinusFive_remainderTwoDonorOfFoldedPair hp digits hA fold terminal pair
  have hscale : 3^(2*k)*(9*a)=N := by rw [hN,pow_add]; ring
  have hdonor : 3^(2*k+1)*(9*a)=3*N := by rw [←hscale,pow_succ]; ring
  apply discountedSignedExit (k:=k) (r:=2) (a:=9*a) (J:=2*k+1)
    hp hw hd cap phase hu shape (by omega) (by positivity)
    (by rw [fac]; ring) below (by omega) (by omega)
  simpa only [show (2:ℕ)^2=4 by decide,hscale,hdonor] using link

#print axioms clock25_parent_of_paid_fold

/-- At one fold below either uniform price threshold, an admitted deepest parent
can exceed its induction budget. The last residue distinguishes the two terminals. -/
theorem discounted_fold_price_threshold_witnesses {price j residue : ℕ}
    (row : (price = 214 ∧ j = 22 ∧ residue = 3) ∨ (price = 2917 ∧ j = 31 ∧ residue = 1)) :
    ∃ a : ℕ, let v := 9 * 2^41 * a - 5
             let u := (1 + 2^25 * v) / 3^42
             let B := 2^39 * u
             let N := 3^28 * a
             let A := (243 * N - 447) / (512 * 4^j)
             let t := (3^j * A + 1) / 512
             a % 2 = 1 ∧ 3^42 * u = 1 + 2^25 * v ∧ B % 9 = 1 ∧ v ≤ 6 * B ∧
             N % 256 = 5 ∧ 0 < A ∧ A % 2 = 1 ∧ 4 + 243 * (N/256) = 1 + 4^j * (2*A) ∧
             0 < t ∧ 3^j * A + 1 = 512 * t ∧ (3^8*t) % 4 = residue ∧ B < price * (512*t) := by
  rcases row with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨458181674848441505192258358054732750869, by decide +kernel⟩
  · exact ⟨85186575432085087235296591612482872778481685, by decide +kernel⟩


#print axioms signed_discounted_fold_price
#print axioms discounted_fold_price_threshold_witnesses
end CollatzConjecture.TriplingPrunedClockBands
