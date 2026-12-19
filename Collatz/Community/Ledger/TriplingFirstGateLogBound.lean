import Collatz.Community.Ledger.TriplingSparseFixedMenuObstruction

/-!
An explicit original-price cutoff for a forward walk followed by an
ordinary inverse walk. The mixed first-gate classification is unchanged.
-/
namespace CollatzConjecture.TriplingFirstGateLogBound

open Function TriplingMixedIntegerCheckpoint TriplingAllForwardGate
open TriplingFixedGateTransfer TriplingPostEvenRigidity TriplingGateBounded

private theorem forward_lattice (f : List Bool) :
    ∃ n : ℕ, ∀ x y : ℚ, forwardRun f x-forwardRun f y =
      (n:ℚ)/6^f.length*(x-y) := by
  induction f with
  | nil => exact ⟨1,by intro x y; simp [forwardRun]⟩
  | cons branch f ih =>
    obtain ⟨n,eq⟩ := ih
    cases branch
    · refine ⟨3*n,?_⟩
      intro x y
      simp only [forwardRun,List.length_cons,eq,applyBranch,Bool.false_eq_true,if_false,
        Nat.cast_mul,Nat.cast_ofNat,pow_succ]
      ring
    · refine ⟨9*n,?_⟩
      intro x y
      simp only [forwardRun,List.length_cons,eq,applyBranch,if_true,
        Nat.cast_mul,Nat.cast_ofNat,pow_succ]
      ring

private theorem inverse_lattice (b : List Letter) :
    ∃ n : ℕ, TriplingMixedIntegerCheckpoint.slope b=(n:ℚ)/6^b.length := by
  induction b with
  | nil => exact ⟨1,by simp [TriplingMixedIntegerCheckpoint.slope]⟩
  | cons x b ih =>
    obtain ⟨n,eq⟩ := ih
    cases x
    · refine ⟨12*n,?_⟩
      simp only [TriplingMixedIntegerCheckpoint.slope,eq,List.length_cons,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
      ring
    · refine ⟨4*n,?_⟩
      simp only [TriplingMixedIntegerCheckpoint.slope,eq,List.length_cons,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
      ring

private theorem slope_lattice (f : List Bool) (b : List Letter) :
    ∃ n : ℕ, pathSlope f b=(n:ℚ)/6^(f.length+b.length) := by
  obtain ⟨a,fa⟩ := forward_lattice f
  obtain ⟨c,cb⟩ := inverse_lattice b
  refine ⟨c*a,?_⟩
  unfold pathSlope
  rw [cb,fa,pow_add,Nat.cast_mul]
  ring

private theorem forward_floor (f : List Bool) {x M : ℚ} (Mpos : 1≤M) (hx : -M≤x) :
    -(2^f.length*M)≤forwardRun f x := by
  induction f generalizing x M with
  | nil => simpa [forwardRun] using hx
  | cons p f ih =>
    have step : -(2*M)≤applyBranch p x := by cases p <;> simp [applyBranch] <;> linarith
    have rest := ih (by linarith : 1≤2*M) step
    simpa only [forwardRun,List.length_cons,pow_succ,mul_assoc] using rest

private theorem inverse_floor (b : List Letter) {x M : ℚ} (Mpos : 1≤M) (hx : -M≤x) :
    -(2^b.length*M)≤run b x := by
  induction b generalizing x M with
  | nil => simpa [run] using hx
  | cons l b ih =>
    have pos : (1:ℚ)≤2*M := by linarith
    cases l
    · have rest := ih pos (show -(2*M)≤2*x by linarith)
      simpa only [run,List.length_cons,pow_succ,mul_assoc] using rest
    · have rest := ih pos (show -(2*M)≤(2*x-1)/3 by linarith)
      simpa only [run,List.length_cons,pow_succ,mul_assoc] using rest

private theorem intercept_floor (f : List Bool) (b : List Letter) :
    -(2^(f.length+b.length):ℚ)≤pathValue f b 0 := by
  have hf : -(2^f.length:ℚ)≤forwardRun f 0 := by
    simpa using forward_floor f (show (1:ℚ)≤1 by norm_num) (show -(1:ℚ)≤0 by norm_num)
  have hp : (1:ℚ)≤2^f.length := one_le_pow₀ (by norm_num)
  have hb := inverse_floor b hp hf
  simpa only [pathValue,pow_add,mul_comm (2^f.length:ℚ)] using hb

private theorem finite_price (f : List Bool) (b : List Letter) {r k c : ℕ}
    (rge : 40≤r) (window : f.length+b.length≤r) (cpos : 0<c) (cmax : c≤196609)
    (size : (2:ℚ)^(8*r)≤familyUpper k)
    (pay : pathValue f b (familyUpper k)≤familyUpper k/c+1) :
    pathSlope f b≤1/(c:ℚ) := by
  by_contra! exceeds
  obtain ⟨n,eq⟩ := slope_lattice f b
  let l := f.length+b.length
  let D : ℕ := 6^l
  have Dpos : 0<(D:ℚ) := by dsimp [D]; positivity
  have cp : (0:ℚ)<c := by exact_mod_cast cpos
  have factor : 0<(c:ℚ)*D := by positivity
  have hEq : pathSlope f b=(n:ℚ)/D := by simpa [D,l] using eq
  have nz : (D:ℚ)<c*n := by
    have e := exceeds
    rw [hEq] at e
    have z := (div_lt_div_iff₀ cp Dpos).mp e
    simpa only [one_mul,mul_comm (n:ℚ)] using z
  have gapN : (1:ℚ)+D≤c*n := by
    have z : D<c*n := by exact_mod_cast nz
    exact_mod_cast (show 1+D≤c*n by omega)
  let s := pathSlope f b-1/(c:ℚ)
  have sp : 0<s := sub_pos.mpr exceeds
  have gap : (1:ℚ) ≤ s * (c*D) := by
    have identity : s*(c*D)=c*n-D := by dsimp [s]; rw [hEq]; field_simp <;> ring
    rw [identity]
    linarith
  have dSmall : (D:ℚ)≤2^(3*r) := by
    change ((6^l:ℕ):ℚ)≤2^(3*r)
    push_cast
    calc
      (6:ℚ)^l ≤ 8^l := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ 8^r := pow_le_pow_right₀ (by norm_num) window
      _ = 2^(3*r) := by rw [pow_mul]; norm_num
  have cSmall : (c:ℚ)≤2^18 := by norm_num; exact_mod_cast (cmax.trans (by decide : 196609≤262144))
  have off : (2:ℚ)^l+1≤2^(r+1) := by
    have powers : (2:ℚ)^l≤2^r := pow_le_pow_right₀ (by norm_num) window
    have hr : (1:ℚ)≤2^r := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith
  have room : ((2:ℚ)^l+1)*(c*D)<familyUpper k := calc
    _ ≤ 2^(r+1)*(2^18*2^(3*r)) := by gcongr
    _ = (2:ℚ)^(r+1+18+3*r) := by simp only [pow_add]; ring
    _ < (2:ℚ)^(8*r) := pow_lt_pow_right₀ (by norm_num) (by omega)
    _ ≤ familyUpper k := size
  have force : (2:ℚ)^l+1 < s * familyUpper k := calc
    _ ≤ ((2:ℚ)^l+1)*(s*(c*D)) := by
      have h := mul_le_mul_of_nonneg_left gap (by positivity : 0≤(2:ℚ)^l+1)
      simpa only [mul_one] using h
    _ = (((2:ℚ)^l+1)*(c*D))*s := by ring
    _ < familyUpper k*s := mul_lt_mul_of_pos_right room sp
    _ = s*familyUpper k := mul_comm _ _
  have a := intercept_floor f b
  change -(2^l:ℚ)≤pathValue f b 0 at a
  rw [path_affine] at pay
  dsimp [s] at force
  rw [sub_mul] at force
  simp only [div_eq_mul_inv,one_mul] at pay force
  linarith

/-- No affordable first endpoint can be reached by any inverse suffix and
ordinary forward prefix of total length at most `r-5` on the specified
physical CRT profile. `GatePurchase` uses the canonical relaxed cash and
foreign tariff and the strict original same-family price. -/
theorem no_purchase {r k : ℕ} (rge : 40≤r)
    (dyadic : 2^(8*r)∣17+243*k) (ternary : 3^r∣243*k)
    (lower : 2^(8*r)≤17+243*k)
    (f : List Bool) (b : List Letter) (clock : f.length+b.length≤r-5) :
    ¬ PurchasesAt f b k := by
  intro purchase
  have large : (2:ℚ)^(8*r)≤familyUpper k := by
    have l : 2^(8*r)≤89+1296*k := lower.trans (by omega)
    unfold familyUpper familyParent
    have q : (2:ℚ)^(8*r)≤89+1296*k := by exact_mod_cast l
    linarith
  have ter : 3^b.length∣k := by
    have e : b.length+5≤r := by omega
    have d := (Nat.pow_dvd_pow 3 e).trans ternary
    rw [pow_add,show (3:ℕ)^5=243 by decide] at d
    obtain ⟨z,hz⟩ := d
    refine ⟨z,?_⟩
    have h : 243*k=243*(3^b.length*z) := by rw [hz]; ring
    omega
  have dy : 2^(f.length+4)∣3^(r+2)*(17+243*k)+2^r := by
    have small : f.length+4≤r := by omega
    have t : 2^(f.length+4)∣17+243*k :=
      (Nat.pow_dvd_pow 2 (show f.length+4≤8*r by omega)).trans dyadic
    exact Nat.dvd_add (dvd_mul_of_dvd_right t _) (Nat.pow_dvd_pow 2 small)
  obtain ⟨fw,y,m,ey,bw,buy⟩ := purchase
  have fm : run b (forwardRun f (familyUpper k)) = (m:ℚ) := by rw [ey,back_eval bw]
  have out : pathValue f b (familyUpper k) = (m:ℚ) := fm
  have uf : familyUpper k=(89+1296*(k:ℚ)) := by unfold familyUpper familyParent; ring
  have tm := ternary_transfer f b k ter
  rw [←uf] at tm
  have legit : Legal b (forwardRun f 89) := tm.1 (ey ▸ back_implies_legal bw)
  obtain ⟨center,bin⟩ := TriplingGateBinaryTransfer.physical_binary_transfer r k f b (familyUpper k) rfl dy fw
  have mixed : MixedGate (forwardRun f (heightUpper r)) (forwardRun f 89)
      (forwardRun f 1-forwardRun f 0) b := by
    rcases purchase_data buy with pc | ⟨pc,bc,tc⟩ | ⟨pc,bc,tc⟩
    · apply MixedGate.cheap
      change pathSlope f b ≤ 1/(196609:ℚ)
      apply finite_price f b rge (by omega) (by decide) (by decide) large
      rw [out]
      have val : 196609*(m:ℚ)≤9*(10+144*(k:ℚ)) := by exact_mod_cast pc
      unfold familyUpper familyParent
      linarith
    · apply MixedGate.lower
      · change pathSlope f b ≤ 1/(9:ℚ)
        apply finite_price f b rge (by omega) (by decide) (by decide) large
        rw [out]
        have val : (m:ℚ)≤10+144*(k:ℚ) := by exact_mod_cast pc
        unfold familyUpper familyParent
        linarith
      · exact bin _ (fm ▸ bc)
      · apply tm.2 1 2 (by decide)
        simpa only [fm,show (3:ℚ)^2=9 by norm_num] using tc
    · apply MixedGate.upper
      · change pathSlope f b ≤ 1
        suffices h : pathSlope f b ≤ 1/(1:ℚ) by simpa using h
        apply finite_price f b rge (by omega) (by decide) (by decide) large
        rw [out]
        have aux : 1≤9*(10+144*k) := by omega
        have h' := (show (m:ℚ)≤((9*(10+144*k)-1:ℕ):ℚ) by exact_mod_cast pc)
        rw [Nat.cast_sub aux] at h'
        push_cast at h'
        unfold familyUpper familyParent
        linarith
      · exact bin _ (fm ▸ bc)
      · apply tm.2 8 4 (by decide)
        simpa only [fm,show (3:ℚ)^4=81 by norm_num] using tc
  have fixed := (fixed_height_all_first_gate r f b center legit mixed).2.2.1 (familyUpper k)
  rw [fm] at fixed
  have nm : m=9*(10+144*k)-1 := by
    have eq : (m:ℚ)=9*((10:ℚ)+144*k)-1 := fixed
    exact_mod_cast (show (m:ℚ)=((9*(10+144*k)-1:ℕ):ℚ) by
      rw [Nat.cast_sub (by omega : 1≤9*(10+144*k))]; push_cast; exact eq)
  exact upper_not_purchased k (nm ▸ buy)

/-- The same cutoff for the actual natural clock and inverse walk. -/
theorem no_natural_purchase {r k : ℕ} (rge : 40≤r)
    (dyadic : 2^(8*r)∣17+243*k) (ternary : 3^r∣243*k)
    (lower : 2^(8*r)≤17+243*k)
    {j m : ℕ} {b : List Letter} (clock : j+b.length≤r-5)
    (walk : Back (shortcutStep^[j] (9*(10+144*k)-1)) b m) :
    ¬GatePurchase (10+144*k) m := by
  intro pay
  obtain ⟨f,len,legal,val⟩ := natural_trace j (9*(10+144*k)-1)
  have e : ((9*(10+144*k)-1:ℕ):ℚ)=familyUpper k := by
    rw [Nat.cast_sub (by omega : 1≤9*(10+144*k))]
    simp [familyUpper,familyParent]
  rw [e] at legal val
  exact (no_purchase rge dyadic ternary lower f b (len ▸ clock)) ⟨legal,_,m,val,walk,pay⟩

#print axioms no_purchase
#print axioms no_natural_purchase

end CollatzConjecture.TriplingFirstGateLogBound
