import Collatz.Ledger.MixedResiduesMore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp

namespace CollatzConjecture.TriplingMixedIntegerCheckpoint

open Function

inductive Letter where
  | D | I
deriving DecidableEq

/-- The letter order is chronological, with the first letter at the head. -/
def run : List Letter → ℚ → ℚ
  | [], x => x
  | .D :: rest, x => run rest (2*x)
  | .I :: rest, x => run rest ((2*x-1)/3)

def slope : List Letter → ℚ
  | [] => 1
  | .D :: rest => 2*slope rest
  | .I :: rest => (2/3)*slope rest

def doubles : List Letter → ℕ
  | [] => 0
  | .D :: rest => doubles rest+1
  | .I :: rest => doubles rest

theorem slope_pos (w : List Letter) : 0<slope w := by
  induction w with
  | nil => decide
  | cons c w ih => cases c <;> simp only [slope] <;> positivity

theorem run_difference (w : List Letter) (x y : ℚ) :
    run w x - run w y = slope w * (x-y) := by
  induction w generalizing x y with
  | nil => simp [run,slope]
  | cons c w ih =>
    cases c <;> simp only [run,slope] <;> rw [ih] <;> ring

theorem run_le (w : List Letter) (x : ℚ) : run w x ≤ slope w*x := by
  induction w generalizing x with
  | nil => simp [run,slope]
  | cons c w ih =>
    cases c with
    | D => simpa [run,slope,mul_left_comm,mul_comm,mul_assoc] using ih (2*x)
    | I =>
      apply (ih ((2*x-1)/3)).trans
      change slope w*((2*x-1)/3) ≤ (2/3)*slope w*x
      linarith [slope_pos w]

theorem slope_append (w rest : List Letter) : slope (w++rest) = slope w*slope rest := by
  induction w with
  | nil => simp [slope]
  | cons c w ih => cases c <;> simp [slope,ih,mul_assoc]

theorem prefix_coefficient (w : List Letter) :
    slope w * (3/2:ℚ)^w.length = 3^(doubles w) := by
  induction w with
  | nil => simp [slope,doubles]
  | cons c w ih =>
    cases c <;> simp only [slope,doubles,List.length_cons,pow_succ]
    · calc
        _ = (slope w*(3/2:ℚ)^w.length)*3 := by ring
        _ = _ := by rw [ih]
    · convert ih using 1
      ring

/-- State after i forward odd shortcut letters. -/
def oddPrefix (i : ℕ) (β : ℚ) : ℚ := (3/2)^i*(β+1)-1

/-- A prefix has exactly i inverse letters in total, regardless of their type. -/
theorem checkpoint (w : List Letter) (β : ℚ) :
    run w (oddPrefix w.length β) = 3^(doubles w)*(β+1)+run w (-1) := by
  have δ := run_difference w (oddPrefix w.length β) (-1)
  have fact := prefix_coefficient w
  unfold oddPrefix at δ
  calc
    _ = (slope w*(3/2:ℚ)^w.length)*(β+1)+run w (-1) := by
      unfold oddPrefix
      linear_combination δ
    _ = _ := by rw [fact]

/-- The legal signed path of magnitudes starts at 1 (the signed integer −1).
The I equality is precisely the integrality test for this signed preimage. -/
inductive Signed : ℕ → List Letter → ℕ → Prop where
  | nil (n : ℕ) : Signed n [] n
  | double {n m w} : Signed (2*n) w m → Signed n (.D::w) m
  | inverse {n v m w} : 2*n+1=3*v → Signed v w m → Signed n (.I::w) m

theorem signed_eval {n w m} (p : Signed n w m) : run w (-(n:ℚ)) = -(m:ℚ) := by
  induction p with
  | nil n => rfl
  | double r ih => simpa [run] using ih
  | @inverse n v m w pre r ih =>
    have h : 2*(n:ℚ)+1=3*v := by exact_mod_cast pre
    simpa only [run,show (2*(-(n:ℚ))-1)/3 = -(v:ℚ) by linarith] using ih

theorem signed_bounds {n w m} (p : Signed n w m) (pn : 0<n) :
    0 < m ∧ m≤2^(doubles w)*n := by
  induction p with
  | nil n => simp [doubles,pn]
  | @double n m w r ih =>
    obtain ⟨hm,b⟩ := ih (by omega)
    exact ⟨hm,by simpa [doubles,pow_succ,Nat.mul_assoc] using b⟩
  | @inverse n v m w pre r ih =>
    obtain ⟨hm,b⟩ := ih (by omega)
    exact ⟨hm,b.trans (Nat.mul_le_mul_left _ (by omega : v≤n))⟩

theorem integral_checkpoint {w v} (p : Signed 1 w v) (β : ℚ) :
    run w (oddPrefix w.length β) = 3^(doubles w)*(β+1)-v := by
  have s := signed_eval p
  simpa [checkpoint,sub_eq_add_neg] using congrArg (3^(doubles w)*(β+1)+·) s

/-- Legal inverses starting at a positive ordinary integer. Both constructors
really invert shortcutStep, with no arbitrary assumption about orbit convergence. -/
inductive Back : ℕ → List Letter → ℕ → Prop where
  | nil (n : ℕ) : Back n [] n
  | double {n m w} : Back (2*n) w m → Back n (.D::w) m
  | inverse {n v m w} : 3*v+1=2*n → Back v w m → Back n (.I::w) m

theorem back_eval {n w m} (p : Back n w m) : run w (n:ℚ) = (m:ℚ) := by
  induction p with
  | nil n => rfl
  | double r ih => simpa [run] using ih
  | @inverse n v m w pre r ih =>
    have h : 3*(v:ℚ)+1=2*n := by exact_mod_cast pre
    simpa only [run,show (2*(n:ℚ)-1)/3 = v by linarith] using ih

theorem back_orbit {n w m} (p : Back n w m) : shortcutStep^[w.length] m = n := by
  induction p with
  | nil => rfl
  | @double n m w r ih =>
    rw [List.length_cons,iterate_succ_apply',ih]
    simp [shortcutStep]
  | @inverse n v m w pre r ih =>
    rw [List.length_cons,iterate_succ_apply',ih]
    simp [shortcutStep,Nat.even_iff,show v%2≠0 by omega,pre]

theorem back_split {w r : List Letter} {n m : ℕ} (p : Back n (w++r) m) :
    ∃ k, Back n w k ∧ Back k r m := by
  induction w generalizing n with
  | nil => exact ⟨n,.nil n,p⟩
  | cons c w ih =>
    cases p with
    | double tail =>
      obtain ⟨k,a,b⟩ := ih tail
      exact ⟨k,.double a,b⟩
    | inverse pre tail =>
      obtain ⟨k,a,b⟩ := ih tail
      exact ⟨k,.inverse pre a,b⟩

theorem tower_identity {n m : ℕ} {E : ℕ} (p : Back n (List.replicate E .I) m) :
    3^E*(m+1) = 2^E*(n+1) := by
  induction E generalizing n with
  | zero => cases p; simp
  | succ E ih =>
    rw [List.replicate_succ] at p
    cases p with
    | inverse pre tail =>
      rename_i v
      have h := ih tail
      calc
        3^(E+1)*(m+1) = 3*(3^E*(m+1)) := by ring
        _ = 3*(2^E*(_+1)) := by rw [h]
        _ = 2^(E+1)*(n+1) := by
          rw [pow_succ]
          have same := congrArg (fun x : ℕ => 2^E*x) (show 3*(v+1)=2*(n+1) by omega)
          nlinarith only [same]

theorem tower_dvd {n m : ℕ} {E : ℕ} (p : Back n (List.replicate E .I) m) :
    2^E ∣ m+1 := by
  apply ((by decide : Nat.Coprime 2 3).pow E E).dvd_of_dvd_mul_left
  rw [tower_identity p]
  exact dvd_mul_right _ _

/-- Upper bound on every positive integral terminal, using the full-word
affine coefficient bound and the strictly positive signed checkpoint offset. -/
theorem terminal_cap {β K v N m : ℕ} {pre suffix : List Letter}
    (signed : Signed 1 pre v) (check : N+v=3^(doubles pre)*(β+1))
    (walk : Back N suffix m)
    (price : slope (pre++suffix)*(3/2:ℚ)^pre.length ≤ (27*K)/4) :
    4*m < 27*K*(β+1) := by
  have pos := (signed_bounds signed (by decide)).1
  have checkQ : (N:ℚ)+v=3^(doubles pre)*((β:ℚ)+1) := by exact_mod_cast check
  have room : (N:ℚ)<3^(doubles pre)*((β:ℚ)+1) := by
    have pv : 0<(v:ℚ) := by exact_mod_cast pos
    linarith
  have cost : slope suffix*3^(doubles pre) ≤ (27*(K:ℚ))/4 := by
    rw [←prefix_coefficient pre]
    rw [slope_append] at price
    convert price using 1
    ring
  have mstep : (m:ℚ) ≤ slope suffix*N := back_eval walk ▸ run_le suffix (N:ℚ)
  have mlt : (m:ℚ)<(27*(K:ℚ))/4*((β:ℚ)+1) := calc
    _ ≤ _ := mstep
    _ < slope suffix*(3^(doubles pre)*((β:ℚ)+1)) := mul_lt_mul_of_pos_left room (slope_pos _)
    _ = (slope suffix*3^(doubles pre))*((β:ℚ)+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cost (by positivity)
  have h : (4:ℚ)*m<27*K*((β:ℚ)+1) := by linarith
  exact_mod_cast h

/-- Consequence used by an exhaustive long-line orbit scan. The final E inverse
I letters force the dyadic target congruence; the prescribed 3-adic target is
read on its genuine positive integer output. The actual forward orbit returns
to the checkpoint after precisely the leftover word length. -/
theorem long_line_checkpoint {β K v m E : ℕ} {pre mid : List Letter}
    (large : 2 < β) (signed : Signed 1 pre v)
    (walk : Back (3^(doubles pre)*(β+1)-v) (mid++List.replicate E .I) m)
    (target : m%243=67)
    (price : slope (pre++(mid++List.replicate E .I))*(3/2:ℚ)^pre.length ≤ (27*K)/4) :
    let h := doubles pre
    0 < m ∧ 4*m < 27*K*(β+1) ∧ 2^E∣m+1 ∧ m%243=67 ∧
      0<v ∧ v≤2^h ∧
      shortcutStep^[mid.length+E] m=3^h*(β+1)-v ∧
      run pre (oddPrefix pre.length β) = ((3^h*(β+1)-v:ℕ):ℚ) := by
  obtain ⟨pv,vle⟩ := signed_bounds signed (by decide)
  have powLe : (2:ℕ)^(doubles pre) ≤ 3^(doubles pre) := Nat.pow_le_pow_left (by decide) _
  have upper : v≤3^(doubles pre)*(β+1) := by
    have := Nat.le_mul_of_pos_right (3^(doubles pre)) (by omega : 0<β+1)
    omega
  have eq := Nat.sub_add_cancel upper
  obtain ⟨z,_,tail⟩ := back_split walk
  dsimp only
  refine ⟨by omega,terminal_cap signed eq walk price,tower_dvd tail,target,pv,by simpa using vle,?_,?_⟩
  · simpa only [List.length_append,List.length_replicate] using back_orbit walk
  · rw [integral_checkpoint signed,Nat.cast_sub upper]
    simp

#print axioms integral_checkpoint
#print axioms signed_bounds
#print axioms back_orbit
#print axioms tower_dvd
#print axioms terminal_cap
#print axioms long_line_checkpoint
end CollatzConjecture.TriplingMixedIntegerCheckpoint

namespace CollatzConjecture.TriplingMixedIntegerCheckpoint

/-- A rational number is integral at 3 if it has a representation with
denominator coprime to 3, equivalently a 3-adically integral value. -/
def Integral3 (x : ℚ) : Prop := ∃ (a : ℤ) (b : ℕ), b%3≠0 ∧ x*b=a

private theorem integral3_nat (n : ℕ) : Integral3 (n:ℚ) := by
  exact ⟨n,1,by decide,by simp⟩

private theorem integral3_add {x y : ℚ} :
    Integral3 x → Integral3 y → Integral3 (x+y) := by
  rintro ⟨a,b,hb,ex⟩ ⟨c,d,hd,ey⟩
  refine ⟨a*d+c*b,b*d,?_,?_⟩
  · have hb' : ¬3∣b := by simpa [Nat.dvd_iff_mod_eq_zero] using hb
    have hd' : ¬3∣d := by simpa [Nat.dvd_iff_mod_eq_zero] using hd
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h2
    · exact hb' h1
    · exact hd' h2
  · push_cast
    linear_combination (d:ℚ)*ex + (b:ℚ)*ey

private theorem integral3_neg {x : ℚ} (h : Integral3 x) : Integral3 (-x) := by
  obtain ⟨a,b,hb,e⟩ := h
  exact ⟨-a,b,hb,by push_cast; linarith⟩

private theorem integral3_scale (u : ℕ) {x : ℚ} (h : Integral3 x) :
    Integral3 (u*x) := by
  obtain ⟨a,b,hb,e⟩ := h
  exact ⟨u*a,b,hb,by push_cast; linear_combination (u:ℚ)*e⟩

private theorem dvd_of_integral3_div {z : ℤ} (k : ℕ)
    (h : Integral3 ((z:ℚ)/3^k)) : (3:ℤ)^k∣z := by
  obtain ⟨a,b,hb,e⟩ := h
  have eq : (z:ℚ)*b = 3^k*a := by
    field_simp at e
    linear_combination e
  have eqZ : z*(b:ℤ)=(3:ℤ)^k*a := by exact_mod_cast eq
  have hb' : ¬3∣b := by simpa [Nat.dvd_iff_mod_eq_zero] using hb
  have co : Nat.Coprime (3^k) b := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hb').pow_left _
  apply Int.dvd_of_dvd_mul_right_of_gcd_one (show (3:ℤ)^k∣(b:ℤ)*z from
    ⟨a,by rw [mul_comm _ z,eqZ]⟩)
  simpa [Int.gcd,Int.natAbs_pow] using co

/-- Every intermediate rational output must be integral at 3. -/
def Legal : List Letter → ℚ → Prop
  | [], _ => True
  | .D::w, x => Integral3 (2*x) ∧ Legal w (2*x)
  | .I::w, x => Integral3 ((2*x-1)/3) ∧ Legal w ((2*x-1)/3)

theorem legal_append (w s : List Letter) (x : ℚ) :
    Legal (w++s) x ↔ Legal w x ∧ Legal s (run w x) := by
  induction w generalizing x with
  | nil => simp [Legal,run]
  | cons c w ih => cases c <;> simp only [List.cons_append,Legal,run,ih,and_assoc]

theorem run_append (w s : List Letter) (x : ℚ) :
    run (w++s) x = run s (run w x) := by
  induction w generalizing x with
  | nil => simp [run]
  | cons c w ih => cases c <;> simp [run,ih]

/-- Digits spent on D are counted as letters, even though only I divides by 3.
An initial 3^len precision reserve lets every letter of an admissible prefix
be read on the signed integer seed. -/
private theorem signed_of_reserve (w : List Letter) {n : ℕ} {q : ℚ}
    (hq : Integral3 q) (ok : Legal w (-(n:ℚ)+3^w.length*q)) :
    ∃ v, Signed n w v := by
  induction w generalizing n q with
  | nil => exact ⟨n,.nil n⟩
  | cons c w ih =>
    cases c with
    | D =>
      obtain ⟨_,tail⟩ := ok
      have form : 2*(-(n:ℚ)+3^(Letter.D::w).length*q) =
          -((2*n:ℕ):ℚ) + 3^w.length*(6*q) := by
        simp only [List.length_cons,pow_succ,Nat.cast_mul,Nat.cast_ofNat]; ring
      rw [form] at tail
      obtain ⟨m,p⟩ := ih (q:=6*q) (integral3_scale 6 hq) tail
      exact ⟨m,.double p⟩
    | I =>
      obtain ⟨allowed,tail⟩ := ok
      have form : (2*(-(n:ℚ)+3^(Letter.I::w).length*q)-1)/3 =
        -(2*n+1)/3+3^w.length*(2*q) := by simp only [List.length_cons,pow_succ]; ring
      rw [form] at allowed tail
      have shifted : Integral3 (3^w.length*(2*q)) := by
        simpa using integral3_scale (3^w.length) (integral3_scale 2 hq)
      have seed : Integral3 (((2*n+1:ℕ):ℚ)/3) := by
        convert integral3_add (integral3_neg allowed) shifted using 1
        push_cast
        ring
      have dv : (3:ℤ)∣((2*n+1:ℕ):ℤ) := dvd_of_integral3_div 1 (by simpa using seed)
      have dvn : 3∣2*n+1 := by exact_mod_cast dv
      obtain ⟨v,hv⟩ := dvn
      have castv : (2:ℚ)*n+1 = 3*v := by exact_mod_cast hv
      rw [show -(2*(n:ℚ)+1)/3 = -(v:ℚ) by linarith] at tail
      obtain ⟨m,p⟩ := ih (q:=2*q) (integral3_scale 2 hq) tail
      exact ⟨m,.inverse hv p⟩

theorem signed_from_odd_prefix {w : List Letter} (β : ℕ)
    (ok : Legal w (oddPrefix w.length β)) : ∃ v, Signed 1 w v := by
  let i := w.length
  have hq : Integral3 (((β:ℚ)+1)/2^i) := by
    refine ⟨(β:ℤ)+1,2^i,?_,?_⟩
    · have h : ¬(3:ℕ)∣2^i := by
        exact fun hp => (by decide : ¬(3:ℕ)∣2) (Nat.prime_three.dvd_of_dvd_pow hp)
      exact fun hz => h (Nat.dvd_of_mod_eq_zero hz)
    · push_cast
      field_simp
  apply signed_of_reserve w hq
  convert ok using 1
  unfold oddPrefix
  dsimp [i]
  rw [div_pow]; field_simp; ring

/-- Ordinary rational 3-admissible inverses of a positive integer stay positive
integers and are reversed by the true shortcut orbit. -/
theorem back_of_legal (w : List Letter) {N : ℕ} (pN : 0<N)
    (ok : Legal w (N:ℚ)) : ∃ m, Back N w m := by
  induction w generalizing N with
  | nil => exact ⟨N,.nil N⟩
  | cons c w ih =>
    cases c with
    | D =>
      obtain ⟨_,next⟩ := ok
      obtain ⟨m,r⟩ := ih (N:=2*N) (by omega) (by simpa using next)
      exact ⟨m,.double r⟩
    | I =>
      obtain ⟨allowed,next⟩ := ok
      have eq : ((2*N-1:ℕ):ℚ)=2*(N:ℚ)-1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have dv : (3:ℤ)∣((2*N-1:ℕ):ℤ) := dvd_of_integral3_div 1 (by simpa [eq] using allowed)
      obtain ⟨v,hv⟩ : 3∣2*N-1 := by exact_mod_cast dv
      have eqv : 3*v+1=2*N := by omega
      have castv : 3*(v:ℚ)+1=2*N := by exact_mod_cast eqv
      rw [show (2*(N:ℚ)-1)/3 = (v:ℚ) by linarith] at next
      obtain ⟨m,r⟩ := ih (N:=v) (by omega) next
      exact ⟨m,.inverse eqv r⟩

/-- Long-line reduction on an integral mixed witness. All premises are tests
on the rational word itself: the odd-forward prefix, ternary legality of the
inverse letters, final ternary target and original price coefficient. No
signed-tree witness or positive-integer intermediate state is required as input. -/
theorem long_line_of_ternary_legality {β K E : ℕ} (pre mid : List Letter)
    (large : 2<β) (ok : Legal (pre++(mid++List.replicate E .I)) (oddPrefix pre.length β))
    (target : Integral3 ((run (pre++(mid++List.replicate E .I))
      (oddPrefix pre.length β) - 67)/243))
    (price : slope (pre++(mid++List.replicate E .I))*(3/2:ℚ)^pre.length ≤ (27*K)/4) :
    ∃ v m : ℕ, Signed 1 pre v ∧ 0<v ∧ v≤2^(doubles pre) ∧
      0 < m ∧ 4*m<27*K*(β+1) ∧ 2^E∣m+1 ∧ m%243=67 ∧
      run (pre++(mid++List.replicate E .I)) (oddPrefix pre.length β)=m ∧
      shortcutStep^[mid.length+E] m=3^(doubles pre)*(β+1)-v := by
  obtain ⟨preOK,postOK⟩ := (legal_append _ _ _).mp ok
  obtain ⟨v,signed⟩ := signed_from_odd_prefix β preOK
  have vLe : v<3^(doubles pre)*(β+1) := by
    obtain ⟨_,b⟩ := signed_bounds signed (by decide)
    have powLe : (2:ℕ)^(doubles pre) ≤ 3^(doubles pre) := Nat.pow_le_pow_left (by decide) _
    have strict : 3^(doubles pre)*1 < 3^(doubles pre)*(β+1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
    omega
  let N := 3^(doubles pre)*(β+1)-v
  have cp : run pre (oddPrefix pre.length β) = (N:ℚ) := by
    dsimp [N]; rw [integral_checkpoint signed,Nat.cast_sub vLe.le]; simp
  rw [cp] at postOK
  obtain ⟨m,walk⟩ := back_of_legal _ (show 0<N by dsimp [N]; omega) postOK
  have output : run (pre++(mid++List.replicate E .I)) (oddPrefix pre.length β) = (m:ℚ) := by
    rw [run_append,cp,back_eval walk]
  rw [output] at target
  have tgt : Integral3 ((((m:ℤ)-67:ℤ):ℚ)/3^5) := by
    simpa only [Int.cast_sub,Int.cast_natCast,Int.cast_ofNat,show (3:ℚ)^5=243 by norm_num] using target
  obtain ⟨a,ha⟩ := dvd_of_integral3_div 5 tgt
  have zm : (m:ℤ)-67=243*a := by norm_num at ha; exact ha
  have mod : m%243=67 := by omega
  obtain ⟨pm,cap,dv,_,pv,bv,orbit,_⟩ := long_line_checkpoint large signed walk mod price
  exact ⟨v,m,signed,pv,bv,pm,cap,dv,mod,output,orbit⟩

#print axioms signed_from_odd_prefix
#print axioms back_of_legal
#print axioms long_line_of_ternary_legality
end CollatzConjecture.TriplingMixedIntegerCheckpoint
