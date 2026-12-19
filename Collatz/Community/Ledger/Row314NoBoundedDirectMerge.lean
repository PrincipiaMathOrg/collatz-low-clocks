import Collatz.Community.Ledger.Row314OffRaySelectiveBridge

namespace CollatzConjecture.Row314NoBoundedDirectMerge
open Row314OffRayTwoGate (step odds iterate_shift buyer upper)

set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1000000

private def PrefixOrder (i : Fin 30) : Prop :=
  let low := (step^[i.val]) 82
  let high := (step^[i.val]) 737
  let a := 9*3^(odds i.val 82)
  let b := 81*3^(odds i.val 737)
  (low < high ∧ a ≤ b) ∨ (high < low ∧ b ≤ a)

private instance (i : Fin 30) : Decidable (PrefixOrder i) := by
  unfold PrefixOrder
  infer_instance

private theorem prefix_order : ∀ i : Fin 30, PrefixOrder i := by decide +kernel

theorem prefix_affine (t i : ℕ) (clock : i ≤ 29) :
    (step^[i]) (buyer t) = (step^[i]) 82+3^(odds i 82)*(9*2^(29-i)*t) ∧
    (step^[i]) (upper (buyer t)) = (step^[i]) 737+3^(odds i 737)*(81*2^(29-i)*t) := by
  have power : (2:ℕ)^i*2^(29-i)=2^29 := by rw [← pow_add,Nat.add_sub_of_le clock]
  have low : buyer t=82+2^i*(9*2^(29-i)*t) := by
    unfold buyer
    rw [show (576:ℕ)*2^23=2^29*9 by decide, ←power]
    ring
  have high : upper (buyer t)=737+2^i*(81*2^(29-i)*t) := by
    unfold upper
    rw [low,Nat.mul_add,show 9*(2^i*(9*2^(29-i)*t))=2^i*(81*2^(29-i)*t) by ring]
    omega
  rw [high,low,iterate_shift,iterate_shift]
  exact ⟨rfl,rfl⟩

theorem no_merge_prefix (t i : ℕ) (clock : i ≤ 29) :
    (step^[i]) (buyer t) ≠ (step^[i]) (upper (buyer t)) := by
  obtain ⟨lo,hi⟩ := prefix_affine t i clock
  rw [lo,hi]
  have order := prefix_order ⟨i,Nat.lt_succ_of_le clock⟩
  change ((step^[i]) 82 < (step^[i]) 737 ∧ 9*3^(odds i 82) ≤ 81*3^(odds i 737)) ∨
    ((step^[i]) 737 < (step^[i]) 82 ∧ 81*3^(odds i 737) ≤ 9*3^(odds i 82)) at order
  rcases order with ⟨base,rate⟩ | ⟨base,rate⟩
  · apply ne_of_lt
    apply Nat.add_lt_add_of_lt_of_le base
    rw [show 3^(odds i 82)*(9*2^(29-i)*t)=9*3^(odds i 82)*(2^(29-i)*t) by ring,
      show 3^(odds i 737)*(81*2^(29-i)*t)=81*3^(odds i 737)*(2^(29-i)*t) by ring]
    exact Nat.mul_le_mul_right _ rate
  · apply ne_of_gt
    apply Nat.add_lt_add_of_lt_of_le base
    rw [show 3^(odds i 82)*(9*2^(29-i)*t)=9*3^(odds i 82)*(2^(29-i)*t) by ring,
      show 3^(odds i 737)*(81*2^(29-i)*t)=81*3^(odds i 737)*(2^(29-i)*t) by ring]
    exact Nat.mul_le_mul_right _ rate

theorem checkpoint (t : ℕ) :
    (step^[29]) (buyer t)=566+9*3^20*t ∧
      (step^[29]) (upper (buyer t))=182+81*3^17*t := by
  obtain ⟨lo,hi⟩ := prefix_affine t 29 le_rfl
  have base : (step^[29]) 82=566 ∧ (step^[29]) 737=182 ∧
    odds 29 82=20 ∧ odds 29 737=17 := by decide +kernel
  rw [base.1,base.2.2.1] at lo
  rw [base.2.1,base.2.2.2] at hi
  constructor
  · rw [lo,Nat.sub_self,pow_zero,Nat.mul_one]
    ring
  · rw [hi,Nat.sub_self,pow_zero,Nat.mul_one]
    ring

private theorem floor (j x : ℕ) : x ≤ 2^j*((step^[j]) x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have one : x ≤ 2*step x := by unfold step; split <;> omega
    rw [Function.iterate_succ_apply,pow_succ]
    exact one.trans ((Nat.mul_le_mul_left 2 (ih (step x))).trans_eq (by ring))

private theorem halve (j x : ℕ) : (step^[j]) (2^j*x)=x := by
  have zero (n : ℕ) : (step^[n]) 0=0 ∧ odds n 0=0 := by
    induction n with
    | zero => simp [odds]
    | succ n ih => simpa [odds, step,Function.iterate_succ_apply] using ih
  simpa only [Nat.zero_add,(zero j).1,(zero j).2,pow_zero,Nat.one_mul]
    using iterate_shift j 0 x

theorem no_merge_through (K t : ℕ) (even : (2:ℕ)^K ∣ 182+81*3^17*t) :
    ∀ i, i ≤ 29+K → (step^[i]) (buyer t) ≠ (step^[i]) (upper (buyer t)) := by
  intro i bounded
  by_cases early : i ≤ 29
  · exact no_merge_prefix t i early
  let j := i-29
  have clock : i=j+29 := by dsimp [j]; omega
  have room : j ≤ K := by dsimp [j]; omega
  obtain ⟨extra,eq⟩ := even
  have greater : (step^[29]) (upper (buyer t)) < (step^[29]) (buyer t) := by
    rw [(checkpoint t).1,(checkpoint t).2]
    exact Nat.add_lt_add_of_lt_of_le (by decide) (Nat.mul_le_mul_right t (by decide))
  let u := (step^[29]) (upper (buyer t))
  let b := (step^[29]) (buyer t)
  have uEq : u=2^K*extra := (checkpoint t).2.trans eq
  have splitPow : (2:ℕ)^j*2^(K-j)=2^K := by rw [← pow_add,Nat.add_sub_of_le room]
  have exactHalf : 2^j*((step^[j]) u)=u := by
    rw [uEq,← splitPow,Nat.mul_assoc,halve]
  rw [clock,Function.iterate_add_apply,Function.iterate_add_apply]
  change (step^[j]) b ≠ (step^[j]) u
  intro same
  have impossible : u < 2^j*((step^[j]) b) := greater.trans_le (floor j b)
  rw [← exactHalf, ← same] at impossible
  exact (Nat.lt_irrefl _ impossible)


private theorem same_power_of_two {u v a b : ℕ} (oddU : u%2=1) (oddV : v%2=1)
    (eq : 2^a*u=2^b*v) : a=b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b =>
      have even : (2^(b+1)*v)%2=0 := by rw [pow_succ',Nat.mul_assoc,Nat.mul_mod_right]
      simp only [pow_zero,one_mul] at eq
      rw [← eq,oddU] at even
      omega
  | succ a ih =>
    cases b with
    | zero =>
      have even : (2^(a+1)*u)%2=0 := by rw [pow_succ',Nat.mul_assoc,Nat.mul_mod_right]
      simp only [pow_zero,one_mul] at eq
      rw [eq,oddV] at even
      omega
    | succ b =>
      simp only [pow_succ',Nat.mul_assoc] at eq
      exact congrArg Nat.succ (ih (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) eq))

private theorem iterate_ceiling (i x : ℕ) : (step^[i]) x ≤ 2^i*x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    have bound : step x ≤ 2*x := by unfold step; split <;> omega
    rw [Function.iterate_succ_apply,pow_succ]
    exact (ih (step x)).trans ((Nat.mul_le_mul_left _ bound).trans_eq (by ring))

private theorem affine_ne {x y A B z : ℕ} (xSmall : x < z) (ySmall : y < z)
    (rates : A ≠ B) : x+A*z ≠ y+B*z := by
  rcases lt_or_gt_of_ne rates with h | h
  · have bound := Nat.mul_le_mul_right z (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at bound
    omega
  · have bound := Nat.mul_le_mul_right z (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at bound
    omega

theorem no_different_clock (r L d z i j : ℕ) (oddD : Odd d) (leftClock : i ≤ L)
    (rightClock : j ≤ L) (different : i ≠ j) (large : 2^L*upper (buyer r) < z) :
    let t := r+2^L*d*z
    (step^[i]) (buyer t) ≠ (step^[j]) (upper (buyer t)) := by
  let t := r+2^L*d*z
  change (step^[i]) (buyer t) ≠ (step^[j]) (upper (buyer t))
  have low (k : ℕ) (kClock : k ≤ L) :
      buyer t=buyer r+2^k*(9*2^(29+L-k)*d*z) := by
    have dyadic : (2:ℕ)^k * 2^(29+L-k)=2^(29+L) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : k ≤ 29+L)]
    calc
      buyer t = buyer r+2^(29+L)*(9*d*z) := by
        dsimp [t,buyer]
        rw [pow_add]
        ring
      _ = buyer r+2^k*(9*2^(29+L-k)*d*z) := by rw [←dyadic]; ring
  have high : upper (buyer t)=upper (buyer r)+2^j*(81*2^(29+L-j)*d*z) := by
    have pos : 1 ≤ 9*buyer r := by unfold buyer; omega
    unfold upper
    rw [low j rightClock,Nat.mul_add,
      show 9*(2^j*(9*2^(29+L-j)*d*z))=2^j*(81*2^(29+L-j)*d*z) by ring,
      Nat.sub_add_comm pos]
  rw [high, low i leftClock, iterate_shift, iterate_shift]
  let A := 9*(3:ℕ)^(odds i (buyer r))*d
  let B := 81*(3:ℕ)^(odds j (upper (buyer r)))*d
  rw [show 3^(odds i (buyer r))*(9*2^(29+L-i)*d*z)=2^(29+L-i)*A*z by dsimp [A]; ring,
    show 3^(odds j (upper (buyer r)))*(81*2^(29+L-j)*d*z)=2^(29+L-j)*B*z by
      dsimp [B]
      ring]
  have odd3 : Odd (3:ℕ) := ⟨1,by decide⟩
  have aOdd : Odd A := ((show Odd (9:ℕ) from ⟨4,by decide⟩).mul odd3.pow).mul oddD
  have bOdd : Odd B := ((show Odd (81:ℕ) from ⟨40,by decide⟩).mul odd3.pow).mul oddD
  have rateNe : 2^(29+L-i)*A ≠ 2^(29+L-j)*B := by
    intro e
    have powers := same_power_of_two (Nat.odd_iff.mp aOdd) (Nat.odd_iff.mp bOdd) e
    exact different (by omega)
  have smaller : buyer r ≤ upper (buyer r) := by unfold upper buyer; omega
  have leftBound := (iterate_ceiling i (buyer r)).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) leftClock) smaller)
  have rightBound := (iterate_ceiling j (upper (buyer r))).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) rightClock))
  exact affine_ne (leftBound.trans_lt large) (rightBound.trans_lt large) rateNe

theorem no_bounded_meet (r L d z : ℕ) (oddD : Odd d) (large : 2^L*upper (buyer r) < z)
    (even : (2:ℕ)^L ∣ 182+81*3^17*(r+2^L*d*z)) :
    ∀ i j, i ≤ L → j ≤ L →
      (step^[i]) (buyer (r+2^L*d*z)) ≠ (step^[j]) (upper (buyer (r+2^L*d*z))) := by
  intro i j li ri
  by_cases equal : i=j
  · subst j
    exact no_merge_through L _ even i (by omega)
  · exact no_different_clock r L d z i j oddD li ri equal large


private theorem binary_linear_solution (K a b : ℕ) (oddA : a%2=1) :
    ∃ z, (2:ℕ)^K ∣ b+a*z := by
  induction K with
  | zero => exact ⟨0,one_dvd _⟩
  | succ K ih =>
    obtain ⟨z,n,eq⟩ := ih
    have even : (n+a*(n%2))%2=0 := by
      by_cases h : n%2=0
      · simp [h]
      · have h1 : n%2=1 := by omega
        rw [h1,Nat.mul_one,Nat.add_mod,h1,oddA]
    obtain ⟨w,hw⟩ := Nat.dvd_of_mod_eq_zero even
    refine ⟨z+2^K*(n%2),w,?_⟩
    calc
      b+a*(z+2^K*(n%2))=(b+a*z)+2^K*(a*(n%2)) := by ring
      _ = 2^(K+1)*w := by rw [eq,←Nat.mul_add,hw,pow_succ]; ring

theorem cofinal_no_bounded_meeting (L : ℕ) :
    ∃ r stride : ℕ, 0 < stride ∧ ∀ z, let t := r+stride*z
      (3:ℕ)^302 ∣ 16141*buyer t-1930 ∧
        ∀ i j, i ≤ L → j ≤ L →
          (step^[i]) (buyer t) ≠ (step^[j]) (upper (buyer t)) := by
  let t0 : ℕ := 83508752122091952785103291632674247977633427632620164197261073905955214891567895799646117513660407594359216995308714982056498679051096602188798
  let d : ℕ := 3^302
  let c : ℕ := 81*3^17
  have chosen : d ∣ 16141*buyer t0-1930 := by decide +kernel
  have oddD : Odd d := (show Odd (3:ℕ) from ⟨1,by decide⟩).pow
  have oddA : Odd (c*d) :=
    ((show Odd (81:ℕ) from ⟨40,by decide⟩).mul
      (show Odd (3:ℕ) from ⟨1,by decide⟩).pow).mul oddD
  have preserved (w : ℕ) : d ∣ 16141*buyer (t0+d*w)-1930 := by
    have enough : 1930 ≤ 16141*buyer t0 := by unfold buyer; omega
    have shifted : 16141*buyer (t0+d*w)=16141*buyer t0+d*(16141*(576*2^23)*w) := by
      unfold buyer
      ring
    rw [shifted, Nat.sub_add_comm enough]
    exact dvd_add chosen (dvd_mul_right _ _)
  obtain ⟨w,faceEven⟩ := binary_linear_solution L (c*d) (182+c*t0) (Nat.odd_iff.mp oddA)
  let r := t0+d*w
  let stride := 2^L*d
  let start := 2^L*upper (buyer r)+1
  have rEven : (2:ℕ)^L ∣ 182+c*r := by
    simpa only [r,mul_add,mul_assoc,←add_assoc] using faceEven
  refine ⟨r+stride*start,stride,Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),?_⟩
  intro z
  dsimp only
  have tEq : r+stride*start+stride*z=r+stride*(start+z) := by ring
  rw [tEq]
  refine ⟨?_,?_⟩
  · have same : r+stride*(start+z)=t0+d*(w+2^L*(start+z)) := by dsimp [r,stride]; ring
    rw [same]
    exact preserved _
  · have big : 2^L*upper (buyer r) < start+z := by dsimp [start]; omega
    have everEven : (2:ℕ)^L ∣ 182+c*(r+stride*(start+z)) := by
      rw [Nat.mul_add,←Nat.add_assoc]
      refine dvd_add rEven ⟨c*d*(start+z),?_⟩
      dsimp [stride]
      ring
    exact no_bounded_meet r L d (start+z) oddD big everEven

theorem cofinal_no_bounded_shortcut_meeting (L : ℕ) :
    ∃ r stride : ℕ, 0 < stride ∧ ∀ z, let t := r+stride*z
      (3:ℕ)^302 ∣ 16141*buyer t-1930 ∧
        ∀ i j, i ≤ L → j ≤ L →
          (shortcutStep^[i]) (buyer t) ≠ (shortcutStep^[j]) (upper (buyer t)) := by
  have same : step = shortcutStep := by
    funext n
    exact TriplingProfile214.stepN_eq n
  simpa only [same] using cofinal_no_bounded_meeting L

#print axioms cofinal_no_bounded_shortcut_meeting
#print axioms prefix_affine
#print axioms no_merge_prefix
#print axioms checkpoint
#print axioms no_merge_through
#print axioms no_different_clock
#print axioms no_bounded_meet
#print axioms cofinal_no_bounded_meeting
end CollatzConjecture.Row314NoBoundedDirectMerge
