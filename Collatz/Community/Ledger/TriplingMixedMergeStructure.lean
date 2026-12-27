import Collatz.Community.Ledger.TriplingMixedMergeAffine
import Collatz.Community.Ledger.TriplingMixedMergeShort
import Collatz.Ledger.ProtectedShortcutClocks
import Collatz.Ledger.OddMergerObstruction

/-! The integral, signed and integer-walk lemmas used in the archived
`TriplingSparseFixedMenuObstruction` are adapted here with the corrected
clock `inverses w`. The previous endpoint proof used the full word length. -/
namespace CollatzConjecture.TriplingMixedMergeAffine
open Function

theorem slope_pos (w : List Letter) : 0<slope w := by unfold slope;positivity

theorem slope_cons_D (w : List Letter) : slope (.D::w)=2*slope w := by simp [slope,doublings,inverses,pow_succ];ring

theorem slope_cons_I (w : List Letter) : slope (.I::w)=(2/3)*slope w := by simp [slope,doublings,inverses,pow_succ];ring

theorem slope_append (w rest : List Letter) : slope (w++rest)=slope w*slope rest := by
  induction w with
  | nil => simp [slope,doublings,inverses]
  | cons c w ih => cases c <;> simp only [List.cons_append,slope_cons_D,slope_cons_I,ih,mul_assoc]

theorem prefix_coefficient (w : List Letter) : slope w*(3/2:ℚ)^(inverses w)=2^(doublings w) := by
  unfold slope;rw [mul_assoc,←mul_pow];norm_num

theorem eval_le (w : List Letter) (x : ℚ) : eval w x ≤ slope w*x := by
  induction w generalizing x with
  | nil => simp [eval,slope,doublings,inverses]
  | cons c w ih =>
    cases c with
    | D => simpa [eval,step,slope_cons_D,mul_left_comm,mul_comm,mul_assoc] using ih (2*x)
    | I =>
      apply (ih ((2*x-1)/3)).trans
      rw [slope_cons_I];linarith [slope_pos w]

theorem integral_checkpoint {w : List Letter} {v : ℕ} (path : Signed w 1 v) (β : ℚ) :
    eval w (forward (inverses w) β)=2^(doublings w)*(β+1)-v := by
  simpa using residual_checkpoint path 0 β

inductive Back : ℕ → List Letter → ℕ → Prop where
  | nil (n : ℕ) : Back n [] n
  | double {n m w} : Back (2*n) w m → Back n (.D::w) m
  | inverse {n v m w} : 3*v+1=2*n → Back v w m → Back n (.I::w) m

theorem back_eval {n w m} (p : Back n w m) : eval w (n:ℚ) = (m:ℚ) := by
  induction p with
  | nil n => rfl
  | double r ih => simpa [eval,step] using ih
  | @inverse n v m w pre r ih =>
    have h : 3*(v:ℚ)+1=2*n := by exact_mod_cast pre
    simpa only [eval,step,show (2*(n:ℚ)-1)/3 = v by linarith] using ih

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

theorem integral3_scale (u : ℕ) {x : ℚ} (h : Integral3 x) :
    Integral3 (u*x) := by
  obtain ⟨a,b,hb,e⟩ := h
  exact ⟨u*a,b,hb,by push_cast; linear_combination (u:ℚ)*e⟩

theorem dvd_of_integral3_div {z : ℤ} (k : ℕ)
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

def Legal : List Letter → ℚ → Prop
  | [], _ => True
  | .D::w, x => Integral3 (2*x) ∧ Legal w (2*x)
  | .I::w, x => Integral3 ((2*x-1)/3) ∧ Legal w ((2*x-1)/3)

theorem legal_append (w s : List Letter) (x : ℚ) :
    Legal (w++s) x ↔ Legal w x ∧ Legal s (eval w x) := by
  induction w generalizing x with
  | nil => simp [Legal,eval]
  | cons c w ih => cases c <;> simp only [List.cons_append,Legal,eval,step,ih,and_assoc]

theorem eval_append (w s : List Letter) (x : ℚ) :
    eval (w++s) x = eval s (eval w x) := by
  induction w generalizing x with
  | nil => simp [eval]
  | cons c w ih => cases c <;> simp [eval,step,ih]

private theorem signed_of_reserve (w : List Letter) {n : ℕ} {q : ℚ}
    (hq : Integral3 q) (ok : Legal w (-(n:ℚ)+3^(inverses w)*q)) :
    ∃ v, Signed w n v := by
  induction w generalizing n q with
  | nil => exact ⟨n,.nil n⟩
  | cons c w ih =>
    cases c with
    | D =>
      obtain ⟨_,tail⟩ := ok
      have form : 2*(-(n:ℚ)+3^(inverses (Letter.D::w))*q) =
          -((2*n:ℕ):ℚ) + 3^(inverses w)*(2*q) := by
        simp only [inverses,Nat.cast_mul,Nat.cast_ofNat]; ring
      rw [form] at tail
      obtain ⟨m,p⟩ := ih (q:=2*q) (integral3_scale 2 hq) tail
      exact ⟨m,.double p⟩
    | I =>
      obtain ⟨allowed,tail⟩ := ok
      have form : (2*(-(n:ℚ)+3^(inverses (Letter.I::w))*q)-1)/3 =
        -(2*n+1)/3+3^(inverses w)*(2*q) := by simp only [inverses,pow_succ]; ring
      rw [form] at allowed tail
      have shifted : Integral3 (3^(inverses w)*(2*q)) := by
        simpa using integral3_scale (3^(inverses w)) (integral3_scale 2 hq)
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
      exact ⟨m,.inverse hv.symm p⟩

/-- While any forward odd steps remain unmatched, a legal inverse prefix is
a genuinely legal signed path from -1. -/
theorem signed_until_checkpoint {w : List Letter} (β e : ℕ)
    (ok : Legal w (forward (inverses w+e) β)) : ∃ v, Signed w 1 v := by
  let a := inverses w
  let q : ℚ := 3^e*((β:ℚ)+1)/2^(a+e)
  have hq : Integral3 q := by
    refine ⟨3^e*((β:ℤ)+1),2^(a+e),?_,?_⟩
    · exact fun hz => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hz))
    · push_cast;dsimp [q];field_simp
  apply signed_of_reserve w hq
  convert ok using 1
  dsimp [forward,q,a];rw [div_pow,pow_add 3];field_simp;ring

theorem signed_from_odd_prefix {w : List Letter} (β : ℕ)
    (ok : Legal w (forward (inverses w) β)) : ∃ v, Signed w 1 v := by
  let i := inverses w
  have hq : Integral3 (((β:ℚ)+1)/2^i) := by
    refine ⟨(β:ℤ)+1,2^i,?_,?_⟩
    · have h : ¬(3:ℕ)∣2^i := by
        exact fun hp => (by decide : ¬(3:ℕ)∣2) (Nat.prime_three.dvd_of_dvd_pow hp)
      exact fun hz => h (Nat.dvd_of_mod_eq_zero hz)
    · push_cast
      field_simp
  apply signed_of_reserve w hq
  convert ok using 1
  unfold forward
  dsimp [i]
  rw [div_pow]; field_simp; ring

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

theorem terminal_cap {β K v N m : ℕ} {pre suffix : List Letter}
    (signed : Signed pre 1 v) (check : N+v=2^(doublings pre)*(β+1))
    (walk : Back N suffix m)
    (price : slope (pre++suffix)*(3/2:ℚ)^(inverses pre) ≤ (27*K)/4) :
    4*m < 27*K*(β+1) := by
  have pos := (signed_bounds signed (by decide)).1
  have checkQ : (N:ℚ)+v=2^(doublings pre)*((β:ℚ)+1) := by exact_mod_cast check
  have room : (N:ℚ)<2^(doublings pre)*((β:ℚ)+1) := by
    have pv : 0<(v:ℚ) := by exact_mod_cast pos
    linarith
  have cost : slope suffix*2^(doublings pre) ≤ (27*(K:ℚ))/4 := by
    rw [←prefix_coefficient pre]
    rw [slope_append] at price
    convert price using 1
    ring
  have mstep : (m:ℚ) ≤ slope suffix*N := back_eval walk ▸ eval_le suffix (N:ℚ)
  have mlt : (m:ℚ)<(27*(K:ℚ))/4*((β:ℚ)+1) := calc
    _ ≤ _ := mstep
    _ < slope suffix*(2^(doublings pre)*((β:ℚ)+1)) := mul_lt_mul_of_pos_left room (slope_pos _)
    _ = (slope suffix*2^(doublings pre))*((β:ℚ)+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cost (by positivity)
  have h : (4:ℚ)*m<27*K*((β:ℚ)+1) := by linarith
  exact_mod_cast h

theorem long_line_of_ternary_legality {β K E : ℕ} (pre mid : List Letter)
    (large : 2<β) (ok : Legal (pre++(mid++List.replicate E .I)) (forward (inverses pre) β))
    (target : Integral3 ((eval (pre++(mid++List.replicate E .I))
      (forward (inverses pre) β) - 67)/243))
    (price : slope (pre++(mid++List.replicate E .I))*(3/2:ℚ)^(inverses pre) ≤ (27*K)/4) :
    ∃ v m : ℕ, Signed pre 1 v ∧ 0<v ∧ v≤2^(doublings pre) ∧
      0 < m ∧ 4*m<27*K*(β+1) ∧ 2^E∣m+1 ∧ m%243=67 ∧
      eval (pre++(mid++List.replicate E .I)) (forward (inverses pre) β)=m ∧
      shortcutStep^[mid.length+E] m=2^(doublings pre)*(β+1)-v := by
  obtain ⟨preOK,postOK⟩ := (legal_append _ _ _).mp ok
  obtain ⟨v,signed⟩ := signed_from_odd_prefix β preOK
  have vLe : v<2^(doublings pre)*(β+1) := by
    obtain ⟨_,b⟩ := signed_bounds signed (by decide)
    simp only [Nat.mul_one] at b
    have strict : 2^(doublings pre)*1 < 2^(doublings pre)*(β+1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
    omega
  let N := 2^(doublings pre)*(β+1)-v
  have cp : eval pre (forward (inverses pre) β) = (N:ℚ) := by
    dsimp [N]; rw [integral_checkpoint signed,Nat.cast_sub vLe.le]; simp
  rw [cp] at postOK
  obtain ⟨m,walk⟩ := back_of_legal _ (show 0<N by dsimp [N];omega) postOK
  have output : eval (pre++(mid++List.replicate E .I)) (forward (inverses pre) β) = (m:ℚ) := by
    rw [eval_append,cp,back_eval walk]
  rw [output] at target
  have tgt : Integral3 ((((m:ℤ)-67:ℤ):ℚ)/3^5) := by
    simpa only [Int.cast_sub,Int.cast_natCast,Int.cast_ofNat,show (3:ℚ)^5=243 by norm_num] using target
  obtain ⟨a,ha⟩ := dvd_of_integral3_div 5 tgt
  have zm : (m:ℤ)-67=243*a := by norm_num at ha; exact ha
  have mod : m%243=67 := by omega
  have bound := signed_bounds signed (by decide)
  obtain ⟨z,_,tail⟩ := back_split walk
  have eq : N+v=2^(doublings pre)*(β+1) := Nat.sub_add_cancel vLe.le
  have size := terminal_cap signed eq walk price
  have orbit := back_orbit walk
  exact ⟨v,m,signed,bound.1,by simpa using bound.2,by omega,size,tower_dvd tail,mod,output,
    by simpa [N] using orbit⟩

/-- Necessary mixed-point form of a certificate line after cancelling leading
I against the common forward odd prefix. The terminal congruence modulo four
is relaxed to its necessary tail condition. -/
structure NormalizedLine (E β K : ℕ) where
  clock : ℕ
  word : List Letter
  normal : clock=0 ∨ word=[] ∨ ∃ t, word=.D::t
  tail : (∃ n, word=List.replicate n .I) ∨ ∃ p, word=p++List.replicate E .I
  legal : Legal word (forward clock β)
  target : Integral3 ((eval word (forward clock β)-67)/243)
  price : slope word*(3/2:ℚ)^clock ≤ (27*K)/4

end CollatzConjecture.TriplingMixedMergeAffine

/-! Ternary transport from physical integers to the mixed point. The closeness
lemmas adapt the congruence argument in the archived fixed-menu handover. -/
namespace CollatzConjecture.TriplingMixedMergeShadow
open TriplingMixedMergeAffine Function
private def Close3 (n : ℕ) (x y : ℚ) : Prop :=
  ∃ q : ℚ, Integral3 q ∧ x-y=3^n*q

private theorem ternary_scale (c : ℕ) {q : ℚ} (hq : Integral3 q) :
    Integral3 (c*q) := by
  obtain ⟨a,b,hb,h⟩ := hq
  exact ⟨c*a,b,hb,by push_cast; linear_combination (c:ℚ)*h⟩

private theorem ternary_half {q : ℚ} (hq : Integral3 q) : Integral3 (q/2) := by
  obtain ⟨a,b,hb,h⟩ := hq
  refine ⟨a,2*b,?_,?_⟩
  · omega
  · push_cast
    linear_combination h

private theorem ternary_sub {x y : ℚ} (hx : Integral3 x) (hy : Integral3 y) :
    Integral3 (x-y) := by
  obtain ⟨a,b,hb,h⟩ := hx
  obtain ⟨c,d,hd,g⟩ := hy
  refine ⟨a*d-c*b,b*d,?_,?_⟩
  · intro hz
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (Nat.dvd_of_mod_eq_zero hz) with hv|hv
    · exact hb (Nat.mod_eq_zero_of_dvd hv)
    · exact hd (Nat.mod_eq_zero_of_dvd hv)
  · push_cast
    linear_combination (d:ℚ)*h - (b:ℚ)*g

private theorem ternary_read {n : ℕ} {x y : ℚ} (h : Close3 n x y) (hx : Integral3 x) :
    Integral3 y := by
  obtain ⟨q,hq,e⟩ := h
  have hg : Integral3 ((3:ℚ)^n*q) := by simpa using ternary_scale (3^n) hq
  convert ternary_sub hx hg using 1
  linarith

private theorem inverse_double_close {n : ℕ} {x y : ℚ} (h : Close3 (n+1) x y) :
    Close3 n (2*x) (2*y) := by
  obtain ⟨q,hq,e⟩ := h
  refine ⟨6*q,by simpa using ternary_scale 6 hq,?_⟩
  rw [pow_succ] at e
  linear_combination 2*e

private theorem inverse_odd_close {n : ℕ} {x y : ℚ} (h : Close3 (n+1) x y) :
    Close3 n ((2*x-1)/3) ((2*y-1)/3) := by
  obtain ⟨q,hq,e⟩ := h
  refine ⟨2*q,by simpa using ternary_scale 2 hq,?_⟩
  rw [pow_succ] at e
  linear_combination 2*e/3

private theorem inverse_close (w : List Letter) (d : ℕ) {x y : ℚ}
    (h : Close3 (w.length+d) x y) :
    (Legal w x → Legal w y) ∧ Close3 d (eval w x) (eval w y) := by
  induction w generalizing x y with
  | nil => exact ⟨id,by simpa [TriplingMixedMergeAffine.eval] using h⟩
  | cons c w ih =>
    rw [List.length_cons,show w.length+1+d=(w.length+d)+1 by omega] at h
    cases c with
    | D =>
      have step := inverse_double_close h
      obtain ⟨leg,fin⟩ := ih step
      exact ⟨fun a => ⟨ternary_read step a.1,leg a.2⟩,fin⟩
    | I =>
      have step := inverse_odd_close h
      obtain ⟨leg,fin⟩ := ih step
      exact ⟨fun a => ⟨ternary_read step a.1,leg a.2⟩,fin⟩

private theorem read_target {x y : ℚ} {n d : ℕ} (r : ℚ) (hd : d≤n) (h : Close3 n x y)
    (hx : Integral3 ((x-r)/3^d)) : Integral3 ((y-r)/3^d) := by
  obtain ⟨q,hq,e⟩ := h
  apply ternary_read (n:=n-d) _ hx
  refine ⟨q,hq,?_⟩
  rw [←sub_div,show x-r-(y-r)=x-y by ring,e]
  apply (div_eq_iff (by positivity)).mpr
  conv_lhs => rw [show n=(n-d)+d from (Nat.sub_add_cancel hd).symm,pow_add]
  ring

theorem back_implies_legal {n m : ℕ} {w : List Letter} (p : Back n w m) : Legal w (n:ℚ) := by
  have integral (v : ℕ) : Integral3 (v:ℚ) := ⟨v,1,by decide,by simp⟩
  induction p with
  | nil => trivial
  | @double n m w r ih =>
    change Integral3 (2*(n:ℚ)) ∧ Legal w (2*(n:ℚ))
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using And.intro (integral (2*n)) ih
  | @inverse n v m w pre r ih =>
    have eq : 3*(v:ℚ)+1=2*n := by exact_mod_cast pre
    change Integral3 ((2*(n:ℚ)-1)/3) ∧ Legal w ((2*(n:ℚ)-1)/3)
    rw [show (2*(n:ℚ)-1)/3=v by linarith]
    exact ⟨integral v,ih⟩


private theorem forward_close (i : ℕ) {k : ℕ} {x y : ℚ} (h : Close3 k x y) :
    Close3 k (forward i x) (forward i y) := by
  obtain ⟨q,hq,e⟩ := h
  have scale : Integral3 ((3/2:ℚ)^i*q) := by
    induction i with
    | zero => simpa using hq
    | succ i ih =>
      convert ternary_half (ternary_scale 3 ih) using 1
      rw [pow_succ]; ring
  refine ⟨_,scale,?_⟩
  unfold forward
  linear_combination (3/2:ℚ)^i * e

theorem forward_on_integer {i z : ℕ} (hd : 2^i ∣ z+1) :
    forward i z = ((shortcutStep^[i] z : ℕ):ℚ) := by
  have eq := shortcutIterate_add_one_of_allOdd (allOddShortcutPrefix_of_dvd_add_one hd)
  have eqQ : (2:ℚ)^i*((shortcutStep^[i] z:ℕ)+1) = 3^i*((z:ℚ)+1) := by exact_mod_cast eq
  unfold forward
  rw [div_pow]
  field_simp
  linarith only [eqQ]

theorem ternary_transfer (i β z m : ℕ) (w : List Letter)
    (dy : 2^i ∣ z+1) (ter : z ≡ β [MOD 3^(w.length+5)])
    (walk : Back (shortcutStep^[i] z) w m) (target : m%243=67) :
    Legal w (forward i β) ∧ Integral3 ((eval w (forward i β)-67)/243) := by
  have eq : (3:ℤ)^(w.length+5) ∣ (β:ℤ)-z := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using Nat.modEq_iff_dvd.mp ter
  obtain ⟨a,ha⟩ := eq
  have init : Close3 (w.length+5) (z:ℚ) (β:ℚ) := by
    refine ⟨-(a:ℚ),⟨-a,1,by decide,by simp⟩,?_⟩
    have q : (β:ℚ)-z = 3^(w.length+5)*(a:ℚ) := by exact_mod_cast ha
    linarith only [q]
  obtain ⟨transfer,atEnd⟩ := inverse_close w 5 (forward_close i init)
  rw [forward_on_integer dy] at transfer atEnd
  refine ⟨transfer (back_implies_legal walk),?_⟩
  rw [back_eval walk] at atEnd
  have t : 243 ∣ m-67 := by omega
  obtain ⟨u,hu⟩ := t
  have cast : (m:ℚ)=67+243*u := by exact_mod_cast (show m=67+243*u by omega)
  have actual : Integral3 (((m:ℚ)-67)/3^5) := by
    refine ⟨u,1,by decide,?_⟩
    rw [cast];push_cast;ring
  simpa only [show (3:ℚ)^5=243 by norm_num] using read_target 67 (show 5≤5 by decide) atEnd actual

end CollatzConjecture.TriplingMixedMergeShadow

namespace CollatzConjecture.TriplingMixedMergeAffine
open TriplingMixedMergeShort

def tailCount : List Letter → ℕ → ℕ
  | [], t => t
  | .D::w, _ => tailCount w 0
  | .I::w, t => tailCount w (t+1)

private theorem extend_path {w : List Letter} {v z : ℕ} (signed : Signed w v z) {h t : ℕ}
    (p : Path v h t) : Path z (h+doublings w) (tailCount w t) := by
  induction signed generalizing h t with
  | nil => simpa [doublings,tailCount] using p
  | double tail ih => simpa [doublings,tailCount,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih p.double
  | @inverse w v z b eq tail ih =>
    have div : b=(2*v+1)/3 := by omega
    have next : Path b h (t+1) := div ▸ p.odd (by omega)
    exact ih next

theorem path_of_opening_double {w : List Letter} {v : ℕ} (signed : Signed (.D::w) 1 v) :
    Path v (doublings (.D::w)) (tailCount (.D::w) 0) := by
  cases signed with
  | double p => simpa [doublings,tailCount,Nat.add_comm] using extend_path p Path.start

theorem target_congruence {w : List Letter} {v e β : ℕ} (signed : Signed w 1 v)
    (target : Integral3 ((eval w (forward (inverses w+e) β)-67)/243)) :
    2^(doublings w)*3^e*(β+1) ≡ (67+v)*2^e [MOD 243] := by
  have mul := integral3_scale (2^e) target
  let n := numerator e (doublings w) (β:ℤ) v
  have eq := numerator_rep signed e (β:ℤ)
  have need : Integral3 ((((n-2^e*67:ℤ):ℚ))/3^5) := by
    convert mul using 1
    push_cast
    have hs : (2:ℚ)^e*eval w (forward (inverses w+e) β)=(n:ℚ) := by simpa only [Int.cast_natCast] using eq
    rw [←hs];ring
  have dv := dvd_of_integral3_div 5 need
  have z : n≡2^e*67 [ZMOD 243] := by
    rw [Int.modEq_iff_dvd];simpa only [←neg_sub n,Int.dvd_neg,show (3:ℤ)^5=243 by norm_num] using dv
  have qr := (short_residue_iff e (doublings w) β v).mp z
  apply Int.natCast_modEq_iff.mp
  push_cast;exact qr

theorem missing_cost {w : List Letter} {e K : ℕ}
    (price : slope w*(3/2:ℚ)^(inverses w+e) ≤ (27*K)/4) :
    4*2^(doublings w)*3^e ≤ 27*K*2^e := by
  rw [pow_add,←mul_assoc,prefix_coefficient,div_pow] at price
  have denom : 0<(2:ℚ)^e := by positivity
  have out : (4:ℚ)*2^(doublings w)*3^e ≤ 27*K*2^e := by
    calc (4:ℚ)*2^(doublings w)*3^e = (4*2^e)*(2^(doublings w)*(3^e/2^e)) := by field_simp
         _ ≤ (4*2^e)*((27*K)/4) := mul_le_mul_of_nonneg_left price (by positivity)
         _ = _ := by ring
  exact_mod_cast out

private theorem tower_slope (n : ℕ) : slope (List.replicate n .I)=(2/3:ℚ)^n := by
  induction n with
  | zero => simp [slope,doublings,inverses]
  | succ n ih => rw [List.replicate_succ,slope_cons_I,ih,pow_succ,mul_comm]

theorem inside_cost {w : List Letter} {n K : ℕ}
    (price : slope (w++List.replicate n .I)*(3/2:ℚ)^(inverses w) ≤ (27*K)/4) :
    4*2^(doublings w)*2^n ≤ 27*K*3^n := by
  rw [slope_append,tower_slope,mul_right_comm,prefix_coefficient,div_pow] at price
  have out : (4:ℚ)*2^(doublings w)*2^n ≤ 27*K*3^n := by
    calc (4:ℚ)*2^(doublings w)*2^n = (4*3^n)*(2^(doublings w)*(2^n/3^n)) := by field_simp
         _ ≤ (4*3^n)*((27*K)/4) := mul_le_mul_of_nonneg_left price (by positivity)
         _ = _ := by ring
  exact_mod_cast out

private theorem terminal_nat {x : ℕ} (h : Integral3 (((x:ℚ)-67)/243)) : x%243=67 := by
  have h' : Integral3 ((((x:ℤ)-67:ℤ):ℚ)/3^5) := by simpa only [Int.cast_sub,Int.cast_natCast,Int.cast_ofNat,show (3:ℚ)^5=243 by norm_num] using h
  obtain ⟨a,ha⟩ := dvd_of_integral3_div 5 h'
  norm_num at ha;omega

theorem inside_entry {w : List Letter} {n β : ℕ} (bp : 2<β)
    (ok : Legal (w++List.replicate n .I) (forward (inverses w) β))
    (target : Integral3 ((eval (w++List.replicate n .I) (forward (inverses w) β)-67)/243)) :
    ∃ v, Signed w 1 v ∧ entry n (2^(doublings w)*(β+1)-v) := by
  obtain ⟨pre,post⟩ := (legal_append ..).mp ok
  obtain ⟨v,sw⟩ := signed_from_odd_prefix β pre
  have sv := (signed_bounds sw (by decide)).2
  simp only [Nat.mul_one] at sv
  let x := 2^(doublings w)*(β+1)-v
  have low : v<2^(doublings w)*(β+1) := by
    have p : 0<(2:ℕ)^(doublings w) := by positivity
    exact sv.trans_lt (by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<β+1) p)
  have xp : 0<x := Nat.sub_pos_of_lt low
  have cv : eval w (forward (inverses w) β)=(x:ℚ) := by rw [integral_checkpoint sw];dsimp [x];rw [Nat.cast_sub low.le];push_cast;rfl
  rw [cv] at post
  obtain ⟨y,wy⟩ := back_of_legal _ xp post
  rw [eval_append,cv,back_eval wy] at target
  have yg := terminal_nat target
  have id := tower_identity wy
  have residue : y+1 ≡ 68 [MOD 243] := (show y≡67 [MOD 243] from yg).add_right 1
  refine ⟨v,sw,?_⟩
  change 2^n*(x+1) ≡ 68*3^n [MOD 3^(n+5)]
  rw [←id,pow_add,mul_comm 68]
  exact residue.mul_left' (3^n)

end CollatzConjecture.TriplingMixedMergeAffine

namespace CollatzConjecture.TriplingMixedMergeAffine

private theorem inv_append (w v : List Letter) : inverses (w++v)=inverses w+inverses v := by
  induction w with
  | nil => simp [inverses]
  | cons c w ih => cases c <;> simp [inverses,ih]; omega

private theorem inv_tower (n : ℕ) : inverses (List.replicate n .I)=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,inverses,ih]

private theorem tail_append (w v : List Letter) (a : ℕ) : tailCount (w++v) a = tailCount v (tailCount w a) := by
  induction w generalizing a with
  | nil => rfl
  | cons c w ih => cases c <;> simp [tailCount,ih]

private theorem tail_tower (n a : ℕ) : tailCount (List.replicate n .I) a=a+n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,tailCount,ih];omega

private theorem split_at_inv (w : List Letter) (i : ℕ) (hi : i ≤ inverses w) :
    ∃ a b, w=a++b ∧ inverses a=i := by
  induction w generalizing i with
  | nil => refine ⟨[],[],rfl,?_⟩;change i≤0 at hi;change 0=i;omega
  | cons c w ih =>
    cases c with
    | D =>
      obtain ⟨a,b,ab,ok⟩ := ih i hi
      exact ⟨.D::a,b,congrArg (List.cons .D) ab,ok⟩
    | I =>
      cases i with
      | zero => exact ⟨[],.I::w,rfl,rfl⟩
      | succ i =>
        obtain ⟨a,b,ab,ok⟩ := ih i (by simpa [inverses] using hi)
        exact ⟨.I::a,b,congrArg (List.cons .I) ab,congrArg (·+1) ok⟩

/-- Exhaustive placements of the i-th inverse-odd checkpoint in a normalized
backward word. The final two cases permit the empty backward prefix. -/
inductive ClockSplit (E i : ℕ) (w : List Letter) : Prop
  | long (p mid : List Letter) (eq : w=p++(mid++List.replicate E .I)) (clock : i=inverses p)
      (opening : p=[] ∨ ∃ t, p=.D::t)
  | inside (p : List Letter) (n : ℕ) (eq : w=p++List.replicate n .I) (clock : i=inverses p)
      (opening : ∃ t, p=.D::t) (short : n < E) (tower : E ≤ tailCount p 0+n)
  | missing (opening : ∃ t, w=.D::t) (clock : inverses w < i) (tower : E ≤ tailCount w 0)
  | pure (n : ℕ) (clock : i=0) (eq : w=List.replicate n .I) (short : n < E)
  | empty (eq : w=[]) (clock : 0 < i)

theorem split_normalized {E i : ℕ} {w : List Letter} (pos : 0<E)
    (normal : i=0 ∨ w=[] ∨ ∃ t, w=.D::t)
    (trailing : (∃ n, w=List.replicate n .I) ∨ ∃ p, w=p++List.replicate E .I) : ClockSplit E i w := by
  by_cases zero : i=0
  · rcases trailing with ⟨n,eq⟩|⟨p,eq⟩
    · by_cases short : n < E
      · exact .pure n zero eq short
      · refine .long [] (List.replicate (n-E) .I) ?_ zero (Or.inl rfl)
        simpa [←List.replicate_add,show n-E+E=n by omega] using eq
    · exact .long [] p eq zero (Or.inl rfl)
  rcases normal with contrary|em|⟨t,opening⟩
  · contradiction
  · exact .empty em (by omega)
  rcases trailing with ⟨n,pure⟩|⟨p,endTower⟩
  · cases n with
    | zero => simp [opening] at pure
    | succ n => simp [opening,List.replicate_succ] at pure
  have phead : ∃ q, p=.D::q := by
    cases p with
    | nil =>
      have := opening.symm.trans endTower
      obtain ⟨x,succ⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      simp [succ,List.replicate_succ] at this
    | cons c p =>
      have id := congrArg List.head? (opening.symm.trans endTower)
      simp at id
      exact ⟨p,by subst c;rfl⟩
  obtain ⟨q,rfl⟩ := phead
  by_cases early : i ≤ inverses q
  · obtain ⟨a,b,ab,ac⟩ := split_at_inv q i early
    refine .long (.D::a) b ?_ ac.symm (Or.inr ⟨a,rfl⟩)
    rw [endTower,ab];simp
  by_cases missing : inverses w < i
  · refine .missing ⟨t,opening⟩ missing ?_
    rw [endTower,tail_append,tail_tower];omega
  have inv : inverses w=inverses q+E := by rw [endTower,inv_append,inv_tower];rfl
  let u := i-inverses q
  let n := E-u
  have il : inverses q+u=i := by dsimp [u]; omega
  have er : u+n=E := by dsimp [n,u];omega
  refine .inside ((.D::q)++List.replicate u .I) n ?_ ?_ ⟨q++List.replicate u .I,rfl⟩ (by dsimp [n,u];omega) ?_
  · rw [endTower,List.append_assoc,←List.replicate_add,er]
  · rw [inv_append,inv_tower];exact il.symm
  · rw [tail_append,tail_tower];omega

end CollatzConjecture.TriplingMixedMergeAffine

namespace CollatzConjecture.TriplingMixedMergeAffine
open Function TriplingMixedMergeShort

/-- The long list contributes one ordinary positive target with an actual
orbit to the exact signed checkpoint. The prefix is empty or begins with D. -/
def LongWitness : Prop := ∃ (pre : List Letter) (v m j : ℕ),
    (pre=[] ∨ ∃ t, pre=.D::t) ∧ Signed pre 1 v ∧ 0<v ∧ v≤2^(doublings pre) ∧
    0 < m ∧ 4*m<27*196609*(9592+1) ∧ 2^11∣m+1 ∧ m%243=67 ∧
    shortcutStep^[j] m=2^(doublings pre)*(9592+1)-v

private theorem empty_positive_impossible {i : ℕ} (pos : 0 < i)
    (target : Integral3 ((eval [] (forward i 9592)-67)/243)) : False := by
  have sg : Signed [] 1 1 := .nil 1
  have con := target_congruence (β:=9592) (e:=i) sg (by simpa [inverses] using target)
  have ht := con.of_dvd (by decide : (3:ℕ)∣243)
  simp only [doublings,pow_zero,Nat.one_mul] at ht
  have left : 3∣3^i*(9592+1) := dvd_mul_of_dvd_left (dvd_pow_self 3 pos.ne') _
  have right := Nat.modEq_zero_iff_dvd.mp (ht.symm.trans (Nat.modEq_zero_iff_dvd.mpr left))
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp right with bad|bad
  · exact (by decide : ¬3∣67+1) bad
  · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow bad)

theorem normalized_line_long_only (line : NormalizedLine 11 9592 196609) : LongWitness := by
  obtain ⟨i,w,cancel,trailing,ok,target,price⟩ := line
  cases split_normalized (by decide : 0<11) cancel trailing with
  | long pre mid eq clk opening =>
    subst w;subst i
    obtain ⟨v,m,sg,vp,vb,mp,mb,end₁,end₂,_,hit⟩ :=
      long_line_of_ternary_legality (K:=196609) pre mid (by decide : 2<9592) ok target price
    exact ⟨pre,v,m,mid.length+11,opening,sg,vp,vb,mp,mb,end₁,end₂,hit⟩
  | inside pre n eq clk opening short tower =>
    subst w;subst i
    obtain ⟨v,sg,res⟩ := inside_entry (by decide : 2<9592) ok target
    obtain ⟨t,rfl⟩ := opening
    exact (inside_excluded (path_of_opening_double sg) short ⟨tower,inside_cost price,res⟩).elim
  | missing opening clk tower =>
    obtain ⟨t,rfl⟩ := opening
    let a := inverses (.D::t)
    let e := i-a
    have eq : i=a+e := by dsimp [a,e];omega
    rw [eq] at ok target price
    obtain ⟨v,sg⟩ := signed_until_checkpoint (w:=.D::t) 9592 e ok
    have cost := missing_cost (w:=.D::t) (e:=e) (K:=196609) price
    have res := target_congruence (e:=e) sg target
    exact (missing_excluded (path_of_opening_double sg) ⟨tower,by dsimp [a,e];omega,cost,res⟩).elim
  | pure n clock eq short =>
    subst i;subst w
    obtain ⟨v,sg,res⟩ := inside_entry (w:=[]) (n:=n) (by decide : 2<9592) ok target
    cases sg
    exact (pure_short short (by simpa [doublings,beta] using res)).elim
  | empty eq clk => subst w;exact (empty_positive_impossible clk target).elim

/-- A longer terminal inverse-odd run supplies every shorter terminal run. -/
def NormalizedLine.weaken {E e β K : ℕ} (line : NormalizedLine E β K) (h : e ≤ E) :
    NormalizedLine e β K := by
  refine ⟨line.clock, line.word, line.normal, ?_, line.legal, line.target, line.price⟩
  rcases line.tail with pure | ⟨p, endRun⟩
  · exact Or.inl pure
  · refine Or.inr ⟨p ++ List.replicate (E-e) .I, ?_⟩
    rw [List.append_assoc, ← List.replicate_add, Nat.sub_add_cancel h, endRun]

/-- A checked screen of the positive targets excludes the entire rational
mixed-point line for each terminal precision E at least 11. -/
theorem no_normalized_of_orbit_screen {E : ℕ} (hE : 11 ≤ E)
    (screen : ∀ {m v : ℕ} {w : List Letter}, Signed w 1 v → 0 < m →
      4*m < 27*196609*9593 → 2048 ∣ m+1 → m%243=67 →
      ∀ i, shortcutStep^[i] m ≠ 2^(doublings w)*9593-v) :
    ¬ Nonempty (NormalizedLine E 9592 196609) := by
  rintro ⟨line⟩
  obtain ⟨pre, v, m, i, _, sg, _, _, mp, cost, dy, ter, hit⟩ :=
    normalized_line_long_only (line.weaken hE)
  exact screen sg mp cost dy ter i hit

end CollatzConjecture.TriplingMixedMergeAffine

/-! Actual finite menus in the single-merge congruence certificate model.
The predicates below allow the line to be selected separately at every positive
integer prime to three, without requiring fixed cells or the intermediate-node
tariffs. Every congruence certificate therefore supplies such a menu. -/
namespace CollatzConjecture.TriplingMixedMergeCover
open TriplingMixedMergeAffine TriplingMixedMergeShadow Function

inductive Line where
  | drop (clock : ℕ)
  | merge (clock : ℕ) (word : List Letter)

def Applies (E K z : ℕ) : Line → Prop
  | .drop i => 3^(shortcutOddCount i z) < 2^i
  | .merge i w => ∃ m : ℕ, Back (shortcutStep^[i] z) w m ∧
      m % 972 = 67 ∧ 2^E ∣ m+1 ∧ 4*m+2 < 27*K*z

def FiniteMenuCovers (E K : ℕ) (menu : List Line) : Prop :=
  ∀ z : ℕ, 0 < z → z%3 ≠ 0 → ∃ l ∈ menu, Applies E K z l

private theorem tail_of_walk {E z m : ℕ} {w : List Letter} (walk : Back z w m)
    (dy : 2^E ∣ m+1) :
    (∃ n, w=List.replicate n .I) ∨ ∃ p, w=p++List.replicate E .I := by
  induction E generalizing z m w with
  | zero => exact Or.inr ⟨w,by simp⟩
  | succ E ih =>
    cases w using List.reverseRecOn with
    | nil => exact Or.inl ⟨0,rfl⟩
    | append_singleton u c =>
      obtain ⟨k,p,q⟩ := back_split walk
      have two : 2 ∣ m+1 := (pow_one 2 ▸ pow_dvd_pow 2 (show 1≤E+1 by omega)).trans dy
      cases c with
      | D =>
        cases q with
        | double last => cases last; omega
      | I =>
        have eq : 3*m+1=2*k := by cases q with | inverse eq last => cases last; exact eq
        obtain ⟨a,ha⟩ := dy
        have prev : 2^E ∣ k+1 := by
          refine ⟨3*a,?_⟩
          rw [pow_succ] at ha
          nlinarith only [eq, ha]
        rcases ih p prev with ⟨n,hn⟩ | ⟨v,hv⟩
        · exact Or.inl ⟨n+1,by simp [hn,List.replicate_succ']⟩
        · exact Or.inr ⟨v,by simp [hv,List.replicate_succ',List.append_assoc]⟩

private theorem remove_first {E : ℕ} {w : List Letter}
    (t : (∃ n, .I::w=List.replicate n .I) ∨ ∃ p, .I::w=p++List.replicate E .I) :
    (∃ n, w=List.replicate n .I) ∨ ∃ p, w=p++List.replicate E .I := by
  rcases t with ⟨n,h⟩ | ⟨p,h⟩
  · cases n with
    | zero => simp at h
    | succ n => exact Or.inl ⟨n,by simpa [List.replicate_succ] using h⟩
  · cases p with
    | nil =>
      cases E with
      | zero => simp at h
      | succ E => exact Or.inl ⟨E,by simpa [List.replicate_succ] using h⟩
    | cons l p => exact Or.inr ⟨p,(List.cons.inj h).2⟩

private theorem normalize (E β K i : ℕ) (w : List Letter)
    (tail : (∃ n, w=List.replicate n .I) ∨ ∃ p, w=p++List.replicate E .I)
    (legal : Legal w (forward i β))
    (tgt : Integral3 ((eval w (forward i β)-67)/243))
    (price : slope w*(3/2:ℚ)^i ≤ (27*K)/4) : Nonempty (NormalizedLine E β K) := by
  induction i generalizing w with
  | zero => exact ⟨⟨0,w,Or.inl rfl,tail,legal,tgt,price⟩⟩
  | succ i ih =>
    cases w with
    | nil => exact ⟨⟨i+1,[],Or.inr (Or.inl rfl),tail,legal,tgt,price⟩⟩
    | cons l w =>
      cases l with
      | D => exact ⟨⟨i+1,.D::w,Or.inr (Or.inr ⟨w,rfl⟩),tail,legal,tgt,price⟩⟩
      | I =>
        have st : (2*forward (i+1) β-1)/3=forward i β := by unfold forward;rw [pow_succ];ring
        apply ih w (remove_first tail)
        · simpa only [st] using legal.2
        · rwa [cancel_leading_inverse] at tgt
        · rw [slope_cons_I,pow_succ] at price
          calc
            _ = (2/3*slope w)*((3/2:ℚ)^i*(3/2)) := by ring
            _ ≤ _ := price

private theorem price_threshold (K i : ℕ) (w : List Letter) :
    ∃ N : ℕ, ∀ z : ℕ, N≤z →
      4*eval w (forward i z)+2 < 27*(K:ℚ)*z →
      slope w*(3/2:ℚ)^i ≤ (27*K)/4 := by
  by_cases hp : slope w*(3/2:ℚ)^i ≤ (27*K)/4
  · exact ⟨0,fun _ _ _ => hp⟩
  have pos : 0 < 4*slope w*(3/2:ℚ)^i-27*K := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt ((-4*eval w (forward i 0)-2)/(4*slope w*(3/2:ℚ)^i-27*K))
  refine ⟨N,fun z hz hm => ?_⟩
  have hzq : (N:ℚ)≤z := by exact_mod_cast hz
  have thick := (div_lt_iff₀ pos).mp (hN.trans_le hzq)
  have aff : forward i z=forward i 0+(3/2:ℚ)^i*z := by unfold forward;ring
  rw [aff,eval_translate] at hm
  exfalso
  linarith only [hm,thick]

private theorem odd_count_eq {i z : ℕ} (h : AllOddShortcutPrefix i z) :
    shortcutOddCount i z=i := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih =>
    have o : ¬ Even z := by simpa using h 0 (by omega)
    have next : AllOddShortcutPrefix i (shortcutStep z) := by
      intro j hj
      simpa only [iterate_succ_apply] using h (j+1) (by omega)
    simp [shortcutOddCount,o,ih next]

/-- A single finite precision and size cutoff simultaneously transport every
successful member of the menu to the mixed-point necessary conditions. -/
private theorem menu_precision (menu : List Line) (E β K : ℕ) :
    ∃ F : ℕ, ∀ z : ℕ, F≤z → 2^F ∣ z+1 → z ≡ β [MOD 3^F] →
      (∃ l ∈ menu, Applies E K z l) → Nonempty (NormalizedLine E β K) := by
  induction menu with
  | nil => exact ⟨0,by simp⟩
  | cons l ls ih =>
    obtain ⟨G,old⟩ := ih
    have shrink {p F d : ℕ} (le : d≤F) {z β : ℕ} (h : z ≡ β [MOD p^F]) :
        z ≡ β [MOD p^d] := h.of_dvd (pow_dvd_pow p le)
    cases l with
    | drop i =>
      refine ⟨max i G,?_⟩
      rintro z hz d t ⟨l,mem,app⟩
      rcases List.mem_cons.mp mem with rfl | tail
      · have odds := odd_count_eq (allOddShortcutPrefix_of_dvd_add_one ((pow_dvd_pow 2 (le_max_left i G)).trans d))
        change 3^(shortcutOddCount i z)<2^i at app
        rw [odds] at app
        exact False.elim ((Nat.not_lt_of_ge (Nat.pow_le_pow_left (by decide : 2≤3) i)) app)
      · exact old z (le_trans (le_max_right _ _) hz) ((pow_dvd_pow 2 (le_max_right _ _)).trans d)
          (shrink (le_max_right _ _) t) ⟨l,tail,app⟩
    | merge i w =>
      obtain ⟨N,price⟩ := price_threshold K i w
      let F := max (max G i) (max N (w.length+5))
      have g : G≤F := le_trans (le_max_left ..) (le_max_left ..)
      have ci : i≤F := le_trans (le_max_right ..) (le_max_left ..)
      have cn : N≤F := le_trans (le_max_left ..) (le_max_right ..)
      have cw : w.length+5≤F := le_trans (le_max_right ..) (le_max_right ..)
      refine ⟨F,?_⟩
      rintro z hz d t ⟨l,mem,app⟩
      rcases List.mem_cons.mp mem with rfl | tail
      · obtain ⟨m,walk,term,dym,cheap⟩ := app
        have dy := (pow_dvd_pow 2 ci).trans d
        obtain ⟨legal,tgt⟩ := ternary_transfer i β z m w dy (shrink cw t) walk (by omega)
        apply normalize _ _ _ _ _ (tail_of_walk walk dym) legal tgt
        apply price _ (cn.trans hz)
        rw [forward_on_integer dy,back_eval walk]
        exact_mod_cast cheap
      · exact old z (g.trans hz) ((pow_dvd_pow 2 g).trans d) (shrink g t) ⟨l,tail,app⟩

/-- Real positive integers of arbitrarily high size and mixed precision form
a complete arithmetic progression. Every member is a unit modulo three. -/
private theorem physical_progression (F : ℕ) :
    ∃ R M : ℕ, 0<M ∧ ∀ t : ℕ,
      F<R+M*t ∧ 2^F ∣ R+M*t+1 ∧ (R+M*t) ≡ 9592 [MOD 3^F] ∧ (R+M*t)%3≠0 := by
  let a := 2^(F+1)
  let b := 3^(F+1)
  have ap : 0<a := Nat.pow_pos (by decide)
  have bp : 0<b := Nat.pow_pos (by decide)
  have cop : a.Coprime b := (by decide : Nat.Coprime 2 3).pow _ _
  obtain ⟨u,bin,ter⟩ := Nat.chineseRemainder cop (a-1) 9592
  refine ⟨u+a*b*(F+1),a*b,Nat.mul_pos ap bp,?_⟩
  intro t
  let z := u+a*b*(F+1)+a*b*t
  change F<z ∧ 2^F ∣ z+1 ∧ z ≡ 9592 [MOD 3^F] ∧ z%3≠0
  have ge : F+1 ≤ z := by
    have H := Nat.mul_le_mul_right (F+1) (show 1≤a*b from Nat.mul_pos ap bp)
    dsimp [z];omega
  have sameA : z ≡ u [MOD a] := Nat.modEq_iff_dvd.mpr ⟨-((b:ℤ)*(F+1)+b*t),by dsimp [z];ring⟩
  have sameB : z ≡ u [MOD b] := Nat.modEq_iff_dvd.mpr ⟨-((a:ℤ)*(F+1)+a*t),by dsimp [z];ring⟩
  have da : a ∣ z+1 := by
    have H := (sameA.trans bin).add_right 1
    rw [Nat.sub_add_cancel ap] at H
    exact Nat.modEq_zero_iff_dvd.mp (H.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl a)))
  have tb := sameB.trans ter
  have t3 : z ≡ 9592 [MOD 3] := tb.of_dvd (dvd_pow_self 3 (by omega : F+1≠0))
  have nz : z%3 ≠ 0 := by change z%3=9592%3 at t3;omega
  exact ⟨by omega,(pow_dvd_pow 2 (by omega : F≤F+1)).trans da,
    tb.of_dvd (pow_dvd_pow 3 (by omega : F≤F+1)),nz⟩

theorem mixed_of_cover {E K : ℕ} {menu : List Line} (cover : FiniteMenuCovers E K menu) :
    Nonempty (NormalizedLine E 9592 K) := by
  obtain ⟨F,work⟩ := menu_precision menu E 9592 K
  obtain ⟨R,M,_,ray⟩ := physical_progression F
  obtain ⟨sz,dy,ter,unit⟩ := ray 0
  exact work _ sz.le dy ter (cover _ (by omega) unit)

theorem missing_progression {E K : ℕ} (h : ¬ Nonempty (NormalizedLine E 9592 K))
    (menu : List Line) (B : ℕ) :
    ∃ R M : ℕ, 0<M ∧ ∀ t : ℕ, B<R+M*t ∧ (R+M*t)%3≠0 ∧
      ∀ l∈menu, ¬ Applies E K (R+M*t) l := by
  obtain ⟨F,work⟩ := menu_precision menu E 9592 K
  obtain ⟨R,M,step,ray⟩ := physical_progression (max B F)
  refine ⟨R,M,step,?_⟩
  intro t
  obtain ⟨sz,dy,ter,unit⟩ := ray t
  have room : F ≤ max B F := le_max_right .. 
  exact ⟨lt_of_le_of_lt (le_max_left ..) sz,unit,fun l mem hit =>
    h (work _ (room.trans sz.le) ((pow_dvd_pow 2 room).trans dy)
      (ter.of_dvd (pow_dvd_pow 3 room)) ⟨l,mem,hit⟩)⟩

/-- The imposed cell is a residue modulo exactly 2^a 3^j. -/
structure CellLine where
  binary : ℕ
  ternary : ℕ
  residue : ℕ
  line : Line

def InCell (c : CellLine) (z : ℕ) : Prop := z ≡ c.residue [MOD 2^c.binary*3^c.ternary]

/-- The node inequalities on every valid inverse prefix include both endpoints.
Requiring them at every positive member of a class implies both its base
inequality and the weak slope inequality used by a coefficientwise test. -/
def ValidAt (E K z : ℕ) (c : CellLine) : Prop :=
  match c.line with
  | .drop i => i≤c.binary ∧ 3^(shortcutOddCount i z)<2^i
  | .merge i w => i≤c.binary ∧ ∃ m : ℕ, Back (shortcutStep^[i] z) w m ∧
      m%972=67 ∧ 2^E ∣ m+1 ∧ 4*m+2<27*K*z ∧
      ∀ u v : List Letter, ∀ n : ℕ, w=u++v →
        Back (shortcutStep^[i] z) u n → 4*m+2<27*K*n

def CongruenceCover (E K : ℕ) (cells : List CellLine) : Prop :=
  (∀ c ∈ cells, ∀ z : ℕ, 0<z → z%3≠0 → InCell c z → ValidAt E K z c) ∧
  (∀ z : ℕ, 0<z → z%3≠0 → ∃ c ∈ cells, InCell c z)

theorem menu_of_congruence_cover {E K : ℕ} {cells : List CellLine}
    (h : CongruenceCover E K cells) : FiniteMenuCovers E K (cells.map CellLine.line) := by
  intro z pos unit
  obtain ⟨c,mem,inside⟩ := h.2 z pos unit
  have ok := h.1 c mem z pos unit inside
  refine ⟨c.line,List.mem_map.mpr ⟨c,mem,rfl⟩,?_⟩
  cases eq : c.line with
  | drop i =>
    simp only [ValidAt,eq] at ok
    exact ok.2
  | merge i w =>
    simp only [ValidAt,eq] at ok
    obtain ⟨_,m,walk,terminal,dy,fee,_⟩ := ok
    exact ⟨m,walk,terminal,dy,fee⟩

end CollatzConjecture.TriplingMixedMergeCover

#print axioms CollatzConjecture.TriplingMixedMergeAffine.no_normalized_of_orbit_screen
#print axioms CollatzConjecture.TriplingMixedMergeCover.mixed_of_cover
#print axioms CollatzConjecture.TriplingMixedMergeCover.missing_progression
#print axioms CollatzConjecture.TriplingMixedMergeCover.menu_of_congruence_cover
