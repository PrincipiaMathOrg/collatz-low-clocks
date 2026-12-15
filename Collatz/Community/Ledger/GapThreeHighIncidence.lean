import Collatz.Community.Ledger.Profile214GapThreeTower
import Collatz.Community.Ledger.TriplingSignedEvenBudget
import Collatz.Community.Ledger.TriplingSparseFirstContact

namespace CollatzConjecture.GapThreeHighIncidence
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport TriplingSparseSignedPrefix

private theorem scale {h k w : ℕ} (phase : 4+27*k=2^(h+9)*w) :
    512*(2^h*w)=4+27*k ∧ 0<2^h*w ∧ 3*(10+144*k)+34=8192*(2^h*w) := by
  rw [pow_add] at phase
  have eq : 2^h*2^9*w=512*(2^h*w) := by ring
  rw [eq] at phase
  omega

private theorem graded {h w g e d p s C a : ℕ}
    (liftEq : C+a=2^d*3^p*w) (grade : d+p+s=h+g+e) :
    2^g*(2^e*(2^h*w)) ≤ 2^s*(C+a) := by
  have cost : 2^(d+p)*w ≤ C+a := by
    rw [liftEq,pow_add]
    exact Nat.mul_le_mul_right w (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) p))
  calc
    _ = 2^(h+g+e)*w := by rw [pow_add,pow_add]; ring
    _ = 2^s*(2^(d+p)*w) := by rw [←grade,pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ cost

private theorem paid_sparse {Y B C : ℕ} (bal : 3*B+34=8192*Y) (_pos : 0<Y)
    (floor : Y ≤ C) (price : OneFamilyChainEndToEnd.V C < B) :
    S C ∧ C < B ∧ C%144=10 := by
  by_cases sp : S C
  · have rv : OneFamilyChainEndToEnd.V C=C := by
      change (if sparse Nat.size paperRequests C=true then C else 9*196609*C)=C
      exact ite_eq_left_iff.mpr (fun miss => False.elim (miss sp))
    exact ⟨sp,rv ▸ price,sparse_profile sp⟩
  · change (if sparse Nat.size paperRequests C=true then C else 9*196609*C)<B at price
    unfold S at sp
    rw [ite_eq_right sp] at price
    omega

private theorem pow_dvd {b r d p w C a : ℕ} (hd : r≤d) (eq : C+a=b^d*3^p*w) :
    b^r ∣ C+a := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hd
  refine ⟨b^u*3^p*w,?_⟩; rw [eq,pow_add]; ring

private theorem ternary_dvd {r d p w C a : ℕ} (hp : r≤p) (eq : C+a=2^d*3^p*w) :
    3^r ∣ C+a := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hp
  refine ⟨2^d*3^u*w,?_⟩; rw [eq,pow_add]; ring

private theorem lower_arithmetic {h k w g e d p a C : ℕ}
    (phase : 4+27*k=2^(h+9)*w) (lo : 5≤g) (lifetime : e≤d)
    (liftEq : C+a=2^d*3^p*w) (grade : d+p+0=h+g+e)
    (price : OneFamilyChainEndToEnd.V C<10+144*k) (budget : a≤2^e)
    (small : e≤6 → (a=6 → e=3) ∧ (a=22 → e=5) ∧ a≠38 ∧ a≠54) :
    a=6 ∧ p=0 ∧ d=h+11 ∧ g=8 := by
  obtain ⟨modulus,yp,bal⟩ := scale phase
  let Y := 2^h*w
  change 512*Y=_ at modulus
  change 0<Y at yp
  change _=8192*Y at bal
  have gradeLe := graded liftEq grade
  change 2^g*(2^e*Y) ≤ 1*(C+a) at gradeLe
  have gh : 32 ≤ (2:ℕ)^g := Nat.pow_le_pow_right (by decide : 0<2) lo
  have gm := (Nat.mul_le_mul_right (2^e*Y) gh).trans gradeLe
  have u : 2^e ≤ 2^e*Y := Nat.le_mul_of_pos_right _ yp
  have v : Y ≤ 2^e*Y := Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0<(2:ℕ)) _)
  obtain ⟨_,lt,profile⟩ := paid_sparse bal yp (show Y≤C by omega) price
  have eb : e≤6 := by
    by_contra! h
    have ep : 128 ≤ (2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<2) h
    have big := Nat.mul_le_mul_right Y ep
    omega
  have ab : a≤64 := budget.trans (Nat.pow_le_pow_right (by decide : 0<2) eb)
  have d4 : 4≤d := by
    by_contra! ds
    have aa : a≤8 := budget.trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : e≤3))
    have div := ternary_dvd (show 2≤p by omega) liftEq
    change 9 ∣ C+a at div
    have a8 : a=8 := by omega
    have e3 : 3≤e := by
      by_contra! bad
      have ep : (2:ℕ)^e≤4 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : e≤2)
      omega
    have dv := pow_dvd (show 3≤d by omega) liftEq
    change 8 ∣ C+a at dv
    omega
  have dv := pow_dvd d4 liftEq
  change 16 ∣ C+a at dv
  obtain ⟨six,twentytwo,n38,n54⟩ := small eb
  have casesA : a=6 ∨ a=22 := by omega
  have p0 : p=0 := by
    by_contra! bad
    have dv3 := ternary_dvd (show 1≤p by omega) liftEq
    change 3 ∣ C+a at dv3
    rcases casesA with aa|aa <;> omega
  subst p
  have eq : C+a=2^(g+e)*Y := by
    rw [show d=h+(g+e) by omega,pow_add] at liftEq
    dsimp [Y]; simpa only [pow_zero,mul_one] using (liftEq.trans (by ring))
  rcases casesA with aa|aa
  · have ee := six aa
    subst a; subst e
    have cap : g≤8 := by
      by_contra! bad
      have pp : 4096 ≤ (2:ℕ)^(g+3) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 12≤g+3)
      have := Nat.mul_le_mul_right Y pp
      omega
    interval_cases g <;> norm_num at eq ⊢ <;> omega
  · have ee := twentytwo aa
    subst a; subst e
    have cap : g≤6 := by
      by_contra! bad
      have pp : 4096 ≤ (2:ℕ)^(g+5) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 12≤g+5)
      have := Nat.mul_le_mul_right Y pp
      omega
    interval_cases g <;> norm_num at eq ⊢ <;> omega

private theorem upper_arithmetic {h k w g e d p a C : ℕ}
    (phase : 4+27*k=2^(h+9)*w) (lo : 5≤g) (lifetime : e≤d)
    (liftEq : C+a=2^d*3^p*w) (grade : d+p+2=h+g+e)
    (price : OneFamilyChainEndToEnd.V C<10+144*k) (budget : 9*a+1≤2^e)
    (small : e≤8 → a≠6 ∧ a≠22) : False := by
  obtain ⟨_,yp,bal⟩ := scale phase
  let Y := 2^h*w
  change 0<Y at yp
  change _=8192*Y at bal
  have gradeLe := graded liftEq grade
  change 2^g*(2^e*Y) ≤ 4*(C+a) at gradeLe
  have gh : 32 ≤ (2:ℕ)^g := Nat.pow_le_pow_right (by decide : 0<2) lo
  have gm := (Nat.mul_le_mul_right (2^e*Y) gh).trans gradeLe
  have u : 2^e ≤ 2^e*Y := Nat.le_mul_of_pos_right _ yp
  have v : Y ≤ 2^e*Y := Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0<(2:ℕ)) _)
  obtain ⟨_,lt,profile⟩ := paid_sparse bal yp (show Y≤C by omega) price
  have eb : e≤8 := by
    by_contra! bad
    have ep : 512 ≤ (2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<2) bad
    have := Nat.mul_le_mul_right Y ep
    omega
  obtain ⟨n6,n22⟩ := small eb
  have cap : 9*a+1≤256 := budget.trans (Nat.pow_le_pow_right (by decide : 0<2) eb)
  by_cases strong : 4≤d
  · have dv := pow_dvd strong liftEq
    change 16 ∣ C+a at dv
    omega
  · have u8 : (2:ℕ)^e≤8 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : e≤3)
    have az : a=0 := by omega
    have dd : d≤1 := by
      by_contra! bad
      have dv := pow_dvd (show 2≤d by omega) liftEq
      change 4 ∣ C+a at dv
      omega
    have div := ternary_dvd (show 2≤p by omega) liftEq
    change 9 ∣ C+a at div
    omega


private theorem persist {l d : ℕ} {r : ℤ} (le : l≤d) (hit : step^[l] r = -1) :
    step^[d] r = -1 := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm,iterate_add_apply,hit]
  exact Function.iterate_fixed (by decide : step (-1) = -1) z

private theorem grade_of_landing {A w d b target : ℕ} {r : ℤ} (positive : 0<w)
    (startEq : (A:ℤ)=r+2^d*((3^b*w:ℕ):ℤ)) (hit : step^[d] r = -1)
    (landing : shortcutStep^[d] A=3^target*w-1) :
    oddCount d r+b=target := by
  have shiftEq := shift d r ((3^b*w:ℕ):ℤ)
  rw [←startEq,cast_iter,landing,hit] at shiftEq
  have pos : 0<3^target*w := Nat.mul_pos (by positivity) positive
  rw [Nat.cast_sub (by omega)] at shiftEq
  push_cast at shiftEq
  have eq : (3:ℤ)^(oddCount d r+b)*(w:ℤ)=3^target*w := by
    rw [pow_add]
    linear_combination -shiftEq
  have wp : (w:ℤ) ≠ 0 := by exact_mod_cast positive.ne'
  exact (pow_right_strictMono₀ (by decide : (1:ℤ)<3)).injective
    (mul_right_cancel₀ wp eq)


private theorem odds_le (d : ℕ) (r : ℤ) : oddCount d r ≤ d := by
  induction d generalizing r with
  | zero => rfl
  | succ d ih =>
    rw [oddCount]
    have := ih (step r)
    split <;> omega



private theorem mag_step (a : ℕ) :
    step (-(a:ℤ)) = -(ThreeXMinusOneFiniteCheck.C a : ℤ) := by
  change (if (-(a:ℤ))%2=0 then (-(a:ℤ))/2 else (3*(-(a:ℤ))+1)/2)=
    -((if a%2=0 then a/2 else (3*a-1)/2 : ℕ):ℤ)
  split_ifs <;> omega

private theorem mag_run (d a : ℕ) :
    step^[d] (-(a:ℤ)) = -(ThreeXMinusOneFiniteCheck.C^[d] a : ℤ) ∧
    oddCount d (-(a:ℤ))+TriplingSignedEvenBudget.evens d a=d := by
  induction d generalizing a with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    obtain ⟨run,cnt⟩ := ih (ThreeXMinusOneFiniteCheck.C a)
    constructor
    · rw [iterate_succ_apply,iterate_succ_apply,mag_step,run]
    · rw [oddCount,TriplingSignedEvenBudget.evens,mag_step]
      split_ifs <;> omega

private theorem mag_data {a d : ℕ} (hit : step^[d] (-(a:ℤ)) = -1) :
    ThreeXMinusOneFiniteCheck.C^[d] a = 1 ∧
    TriplingSignedEvenBudget.evens d a = d-oddCount d (-(a:ℤ)) ∧
    a ≤ 2^(d-oddCount d (-(a:ℤ))) := by
  obtain ⟨run,count⟩ := mag_run d a
  rw [hit] at run
  have endpt : ThreeXMinusOneFiniteCheck.C^[d] a = 1 := by omega
  have ee : TriplingSignedEvenBudget.evens d a = d-oddCount d (-(a:ℤ)) := by omega
  have bound := TriplingSignedEvenBudget.dyadic_bound d a
  exact ⟨endpt,ee,by simpa only [endpt,mul_one,ee] using bound⟩

private theorem lower_budget_data (a d : ℕ) (hit : step^[d] (-(a:ℤ)) = -1) :
    let e := d-oddCount d (-(a:ℤ)); a≤2^e ∧ (e≤6 → (a=6 → e=3) ∧ (a=22 → e=5) ∧ a≠38 ∧ a≠54) := by
  obtain ⟨endpt,ee,bound⟩ := mag_data hit
  refine ⟨bound,?_⟩
  intro small
  have check (pa : 0<a) := TriplingSignedEvenBudget.landing_complete (fuel:=70) pa endpt
    (show TriplingSignedEvenBudget.evens d a≤6 by omega) (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    have exactCount := check (by decide)
    rw [show TriplingSignedEvenBudget.landing 70 6 6=some 3 by decide +kernel] at exactCount
    have := Option.some.inj exactCount
    omega
  · rintro rfl
    have exactCount := check (by decide)
    rw [show TriplingSignedEvenBudget.landing 70 6 22=some 5 by decide +kernel] at exactCount
    have := Option.some.inj exactCount
    omega
  · rintro rfl
    have impossible := check (by decide)
    rw [show TriplingSignedEvenBudget.landing 70 6 38=none by decide +kernel] at impossible
    contradiction
  · rintro rfl
    have impossible := check (by decide)
    rw [show TriplingSignedEvenBudget.landing 70 6 54=none by decide +kernel] at impossible
    contradiction

private theorem upper_budget_data (a d : ℕ) (hit : step^[d] (-(9*(a:ℤ)+1)) = -1) :
    let e := d-oddCount d (-(9*(a:ℤ)+1)); 9*a+1≤2^e ∧ (e≤8 → a≠6 ∧ a≠22) := by
  obtain ⟨endpt,ee,bound⟩ := mag_data (a:=9*a+1) hit
  refine ⟨bound,?_⟩
  intro small
  change d-oddCount d (-((9*a+1:ℕ):ℤ)) ≤ 8 at small
  have check := TriplingSignedEvenBudget.landing_complete (fuel:=264) (by omega : 0<9*a+1)
    endpt (show TriplingSignedEvenBudget.evens d (9*a+1)≤8 by omega) (by omega)
  constructor
  · rintro rfl
    rw [show TriplingSignedEvenBudget.landing 264 8 (9*6+1)=none by decide +kernel] at check
    contradiction
  · rintro rfl
    rw [show TriplingSignedEvenBudget.landing 264 8 (9*22+1)=none by decide +kernel] at check
    contradiction

/-- At the original sparse tariff, a lower-arm contact followed by all
remaining lifted odd steps can only reach grade h+8 via offset six. -/
theorem lower_only {h k w g a d p C l : ℕ}
    (phase : 4+27*k=2^(h+9)*w) (lo : 5≤g) (_physical : 0<C)
    (liftEq : C+a=2^d*3^p*w)
    (price : OneFamilyChainEndToEnd.V C<10+144*k)
    (clock : l≤d) (hit : step^[l] (-(a:ℤ)) = -1)
    (arrival : shortcutStep^[d] C=3^(h+g)*w-1) :
    a=6 ∧ p=0 ∧ d=h+11 ∧ g=8 ∧ 4*C=3*(10+144*k)+10 := by
  have wp : 0<w := by by_contra! hz; simp [show w=0 by omega] at phase
  have endRef := persist clock hit
  have startEq : (C:ℤ)= -(a:ℤ)+2^d*((3^p*w:ℕ):ℤ) := by
    have eq := congrArg (fun n : ℕ => (n:ℤ)) liftEq
    push_cast at eq ⊢
    linarith
  have count := grade_of_landing wp startEq endRef arrival
  let e := d-oddCount d (-(a:ℤ))
  have bound := odds_le d (-(a:ℤ))
  have money := lower_budget_data a d endRef
  obtain ⟨aa,pp,dd,gg⟩ := lower_arithmetic phase lo (show e≤d by dsimp [e]; omega)
    liftEq (show d+p+0=h+g+e by dsimp [e]; omega) price money.1 money.2
  obtain ⟨modulus,_,bal⟩ := scale phase
  have value : C+6=2048*(2^h*w) := by
    rw [aa,pp,dd,pow_add] at liftEq
    simpa only [pow_zero,mul_one] using (liftEq.trans (by ring))
  exact ⟨aa,pp,dd,gg,by omega⟩

/-- No upper-arm contact of this kind reaches grade h+5 or higher. -/
theorem upper_impossible {h k w g a d p C l : ℕ}
    (phase : 4+27*k=2^(h+9)*w) (lo : 5≤g) (physical : 0<C)
    (liftEq : C+a=2^d*3^p*w)
    (price : OneFamilyChainEndToEnd.V C<10+144*k)
    (clock : l≤d) (hit : step^[l] (-(9*(a:ℤ)+1)) = -1) :
    shortcutStep^[d] (9*C-1) ≠ 3^(h+g)*w-1 := by
  intro arrival
  have wp : 0<w := by by_contra! hz; simp [show w=0 by omega] at phase
  have endRef := persist clock hit
  have startEq : ((9*C-1:ℕ):ℤ)= -(9*(a:ℤ)+1)+2^d*((3^(p+2)*w:ℕ):ℤ) := by
    have eq := congrArg (fun n : ℕ => (n:ℤ)) liftEq
    rw [Nat.cast_sub (by omega)]
    push_cast at eq ⊢
    rw [pow_add]
    linear_combination 9*eq
  have count := grade_of_landing wp startEq endRef arrival
  let e := d-oddCount d (-(9*(a:ℤ)+1))
  have bound := odds_le d (-(9*(a:ℤ)+1))
  have money := upper_budget_data a d endRef
  exact upper_arithmetic phase lo (show e≤d by dsimp [e]; omega) liftEq
    (show d+p+2=h+g+e by dsimp [e]; omega) price money.1 money.2

end CollatzConjecture.GapThreeHighIncidence
