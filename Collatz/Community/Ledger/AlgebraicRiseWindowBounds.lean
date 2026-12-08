import Collatz.Community.Ledger.GeneralRiseEvaluatorBridge
import Collatz.Community.Ledger.RapidRiseOrderCertificate

/-! Symbolic rise-window bounds; C4 and all original project authors
retain their credits. This is a partial-family/transport result, not a
completed new original table input, S3, or unconditional170. GPT-6.1-Sol. -/

-- Combined unchanged own body: AlgebraicCofactorBudget
/-!
Symbolic, budget-sensitive cofactor bounds. No enumeration of starts,
residues, first-rise exponents or Run words occurs in these proofs.
This extends C4's weighted-cofactor/high-next-three-depth argument and
retains C4, original Run/cylinder/physical, multiplicative-order and Mathlib
credits. A partial family is not a completed table row. GPT-6.1-Sol.
-/
namespace CollatzConjecture.AlgebraicCofactorBudget
open ThreeRiseArithmetic
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

/-- A rational upper comparison replaces powers at arbitrarily large heights
by one linear inequality. The fixed comparison is supplied with its proof. -/
theorem pow_compare {p q d m : ℕ} (hq : 0<q)
    (hpq : (3:ℕ)^q≤2^p) (h : p*d≤q*m) : (3:ℕ)^d≤2^m := by
  have hpow : ((3:ℕ)^d)^q≤((2:ℕ)^m)^q := by
    calc
      ((3:ℕ)^d)^q=((3:ℕ)^q)^d := by rw [←pow_mul,←pow_mul,Nat.mul_comm d q]
      _≤((2:ℕ)^p)^d := Nat.pow_le_pow_left hpq d
      _=2^(p*d) := by rw [pow_mul]
      _≤2^(q*m) := Nat.pow_le_pow_right (by decide) h
      _=((2:ℕ)^m)^q := by rw [←pow_mul,Nat.mul_comm m q]

  by_contra! hbad
  have hlt : ((2:ℕ)^m)^q<((3:ℕ)^d)^q := Nat.pow_lt_pow_left hbad (by omega : q≠0)
  exact (not_lt_of_ge hpow) hlt

/-- Exact weighted-cofactor transport with ANY nonnegative budget K. -/
theorem score_of_weight {N K a e b f x y z u : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z)
    (hy : y+1=2^b*u) (hs : x+1≤2^N)
    (hw : 3^a≤2^(e+K)*u) : a+b≤N+K := by
  obtain ⟨t,ht,_,hx,hpeak⟩ := run_quotient r1
  obtain ⟨u',hu,_,hy',_⟩ := run_quotient r2
  have heq : u'=u := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b)
    exact hy'.symm.trans hy
  subst u'
  have haN : a≤N := run_source_bound r1 hs
  by_cases hb : b≤K
  · omega
  let V := 2^e*u
  let W := 2^K*V
  have hW : 3^a≤W := by simpa only [W,V,pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hw
  have heW : 2^e≤W := by
    have heV : 2^e≤V := by
      dsimp only [V]
      simpa using Nat.mul_le_mul_left (2^e) (show 1≤u by omega)
    have hVW : V≤W := by
      dsimp only [W]
      simpa using Nat.mul_le_mul_right V (show 1≤(2:ℕ)^K from Nat.two_pow_pos K)
    exact heV.trans hVW
  have hjoin : 3^a*t+2^e=V*2^b+1 := by
    dsimp only [V]
    nlinarith [congrArg (fun n:ℕ=>2^e*n) hy]
  have hbt : 2^(b-K)≤t := by
    by_contra! hn
    have ht1 : t+1≤2^(b-K) := by omega
    have hm := Nat.mul_le_mul_left W ht1
    have hwT := Nat.mul_le_mul_right t hW
    have hp : W*2^(b-K)=V*2^b := by
      dsimp only [W]
      calc
        _=V*(2^K*2^(b-K)) := by ring
        _=V*2^(K+(b-K)) := by rw [pow_add]
        _=V*2^b := by congr 2;omega
    nlinarith
  have hpow : (2:ℕ)^(a+(b-K))≤2^N := by
    calc
      _=2^a*2^(b-K) := pow_add _ _ _
      _≤2^a*t := Nat.mul_le_mul_left _ hbt
      _=x+1 := hx.symm
      _≤2^N := hs
  have hle : a+(b-K)≤N := by
    by_contra! hn
    exact (not_lt_of_ge hpow) (Nat.pow_lt_pow_right (by decide) hn)
  omega

/-- A true score violation must have too little weighted next cofactor. -/
theorem bad_weight {N K a e b f x y z u : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z)
    (hy : y+1=2^b*u) (hs : x+1≤2^N) (hbad : N+K<a+b) :
    2^(e+K)*u<3^a := by
  by_contra! hw
  have := score_of_weight r1 r2 hy hs hw
  omega

/-- C4's exact multiplicative-order consequence, uniform in both cofactors. -/
theorem fall_order_of_next_dvd {C a e b f x y z u : ℕ}
    (hC : 1≤C) (hCa : C≤a) (r1 : Run a e x y) (r2 : Run b f y z)
    (hy : y+1=2^b*u) (hd : 3^C∣u) : 2*3^(C-1)∣e := by
  obtain ⟨t,_,_,_,hpeak⟩ := run_quotient r1
  have hjoin : 3^a*t+2^e=2^(e+b)*u+1 := by
    rw [pow_add]
    nlinarith [congrArg (fun n:ℕ=>2^e*n) hy]
  have hda : (3:ℕ)^C∣3^a*t := dvd_mul_of_dvd_left (pow_dvd_pow 3 hCa) t
  have hdu : (3:ℕ)^C∣2^(e+b)*u := dvd_mul_of_dvd_right hd (2^(e+b))
  have hm : 1<(3:ℕ)^C := by
    calc
      1<(3:ℕ)^1 := by norm_num
      _≤3^C := Nat.pow_le_pow_right (by decide) hC
  have hmod : (2:ℕ)^e%3^C=1 := by
    have hh:=congrArg (fun n:ℕ=>n%3^C) hjoin
    simpa only [Nat.add_mod,Nat.mod_eq_zero_of_dvd hda,
      Nat.mod_eq_zero_of_dvd hdu,Nat.mod_eq_of_lt hm,zero_add,Nat.mod_mod] using hh
  have hp : 3^C*((2:ℕ)^e/3^C)+1=2^e := by
    have h:=Nat.mod_add_div ((2:ℕ)^e) (3^C)
    rw [hmod] at h
    omega
  exact RapidRiseOrderQueries.order_divides hC (by have:=r1.epos;omega) hp

/-- Stronger high-next-depth family: the table's available slack is paid
explicitly, and the initial next-cofactor factor 3^C is retained. -/
theorem high_next_depth_exact {N K C a e b f x y z u : ℕ}
    (hC : 1≤C) (hpow : (3:ℕ)^(N-C)≤2^(2*3^(C-1)+K))
    (r1 : Run a e x y) (r2 : Run b f y z)
    (hy : y+1=2^b*u) (hs : x+1≤2^N) (hd : 3^C∣u) : a+b≤N+K := by
  obtain ⟨u',hu,_,hy',_⟩:=run_quotient r2
  have heq : u'=u := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b)
    exact hy'.symm.trans hy
  subst u'
  have hcu : (3:ℕ)^C≤u := Nat.le_of_dvd hu hd
  apply score_of_weight r1 r2 hy hs
  by_cases ha : a≤C
  · have hp : (3:ℕ)^a≤3^C := Nat.pow_le_pow_right (by decide) ha
    have hm : u≤2^(e+K)*u := by
      simpa using Nat.mul_le_mul_right u (show 1≤(2:ℕ)^(e+K) from Nat.two_pow_pos (e+K))
    exact hp.trans (hcu.trans hm)
  · have hediv:=fall_order_of_next_dvd hC (by omega : C≤a) r1 r2 hy hd
    have he : 2*3^(C-1)≤e := Nat.le_of_dvd (by have:=r1.epos;omega) hediv
    have haN : a≤N := run_source_bound r1 hs
    have hp : (3:ℕ)^(a-C)≤2^(e+K) := by
      calc
        _≤3^(N-C) := Nat.pow_le_pow_right (by decide) (by omega)
        _≤2^(2*3^(C-1)+K) := hpow
        _≤2^(e+K) := Nat.pow_le_pow_right (by decide) (by omega)
    have hm:=Nat.mul_le_mul_right ((3:ℕ)^C) hp
    have haeq : (3:ℕ)^a=3^(a-C)*3^C := by rw [←pow_add];congr 1;omega
    rw [←haeq] at hm
    exact hm.trans (Nat.mul_le_mul_left (2^(e+K)) hcu)

/-- Completely symbolic linear/cubic gate; no integer of size2^N is evaluated. -/
theorem high_next_depth {p q N K C a e b f x y z u : ℕ}
    (hq : 0<q) (hpq : (3:ℕ)^q≤2^p) (hC : 1≤C)
    (hbudget : p*(N-C)≤q*(2*3^(C-1)+K))
    (r1 : Run a e x y) (r2 : Run b f y z)
    (hy : y+1=2^b*u) (hs : x+1≤2^N) (hd : 3^C∣u) : a+b≤N+K :=
  high_next_depth_exact hC (pow_compare hq hpq hbudget) r1 r2 hy hs hd

/-- The elementary fixed comparison243<256 is enough for all heights. -/
theorem high_next_depth_8_5 {N K C a e b f x y z u : ℕ}
    (hC : 1≤C) (hbudget : 8*(N-C)≤5*(2*3^(C-1)+K))
    (r1 : Run a e x y) (r2 : Run b f y z)
    (hy : y+1=2^b*u) (hs : x+1≤2^N) (hd : 3^C∣u) : a+b≤N+K :=
  high_next_depth (by decide : 0<(5:ℕ)) (by norm_num : (3:ℕ)^5≤2^8)
    hC hbudget r1 r2 hy hs hd

#print axioms pow_compare
#print axioms score_of_weight
#print axioms bad_weight
#print axioms fall_order_of_next_dvd
#print axioms high_next_depth_exact
#print axioms high_next_depth
#print axioms high_next_depth_8_5
end CollatzConjecture.AlgebraicCofactorBudget

-- Combined unchanged own body: AlgebraicCofactorApplications
namespace CollatzConjecture.AlgebraicCofactorApplications
open ThreeRiseArithmetic AlgebraicCofactorBudget
set_option autoImplicit false
set_option maxHeartbeats 5000000

-- Only substitutions in a symbolic theorem, not a residue/source census.
theorem family647476 {a e b f x y z u : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z)
    (hy : y+1=2^b*u) (hs : x+1≤2^647476) (hd : 3^13∣u) : a+b≤647476+17 :=
  high_next_depth_8_5 (by norm_num : 1≤(13:ℕ))
    (by norm_num : 8*(647476-13)≤5*(2*3^(13-1)+17)) r1 r2 hy hs hd
#print axioms family647476

theorem family1787745 {a e b f x y z u : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z)
    (hy : y+1=2^b*u) (hs : x+1≤2^1787745) (hd : 3^14∣u) : a+b≤1787745+17 :=
  high_next_depth_8_5 (by norm_num : 1≤(14:ℕ))
    (by norm_num : 8*(1787745-14)≤5*(2*3^(14-1)+17)) r1 r2 hy hs hd
#print axioms family1787745

theorem family17884335 {a e b f x y z u : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z)
    (hy : y+1=2^b*u) (hs : x+1≤2^17884335) (hd : 3^16∣u) : a+b≤17884335+86 :=
  high_next_depth_8_5 (by norm_num : 1≤(16:ℕ))
    (by norm_num : 8*(17884335-16)≤5*(2*3^(16-1)+86)) r1 r2 hy hs hd
#print axioms family17884335

theorem family45380950 {a e b f x y z u : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z)
    (hy : y+1=2^b*u) (hs : x+1≤2^45380950) (hd : 3^17∣u) : a+b≤45380950+1134525 :=
  high_next_depth_8_5 (by norm_num : 1≤(17:ℕ))
    (by norm_num : 8*(45380950-17)≤5*(2*3^(17-1)+1134525)) r1 r2 hy hs hd
#print axioms family45380950

theorem family480399961 {a e b f x y z u : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z)
    (hy : y+1=2^b*u) (hs : x+1≤2^480399961) (hd : 3^19∣u) : a+b≤480399961+23291377 :=
  high_next_depth_8_5 (by norm_num : 1≤(19:ℕ))
    (by norm_num : 8*(480399961-19)≤5*(2*3^(19-1)+23291377)) r1 r2 hy hs hd
#print axioms family480399961

theorem family1255361203 {a e b f x y z u : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z)
    (hy : y+1=2^b*u) (hs : x+1≤2^1255361203) (hd : 3^20∣u) : a+b≤1255361203+105695292 :=
  high_next_depth_8_5 (by norm_num : 1≤(20:ℕ))
    (by norm_num : 8*(1255361203-20)≤5*(2*3^(20-1)+105695292)) r1 r2 hy hs hd
#print axioms family1255361203

end CollatzConjecture.AlgebraicCofactorApplications

-- Combined unchanged own body: AlgebraicWindowClock
/-!
A stronger symbolic clock bound on every compatible Run prefix, of any
length. The shared actual endpoints telescope exactly. No finite row,
residue table, cofactor cutoff, Growth or F71 hypothesis is used.
The original Run, C4 cofactor/clock, prior all-r compactness and Mathlib
authors retain full credit; no literature-priority claim. GPT-6.1-Sol.
-/
namespace CollatzConjecture.AlgebraicWindowClock
open Finset ThreeRiseArithmetic
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

/-- Universal unshifted-source comparison. Its sharp initial-rise-one
constant is retained instead of paying one full bit at every valley. -/
theorem run_scaled {a e x y : ℕ} (hr : Run a e x y) :
    2^(a-1)*(2^e*y)≤2*3^(a-1)*x := by
  obtain ⟨t,ht,_,hx,hpeak⟩:=run_quotient hr
  by_cases ha : a=1
  · subst a
    norm_num at hx hpeak ⊢
    nlinarith
  have ha2 : (2:ℕ)^a=2*2^(a-1) := by
    calc
      _=2^((a-1)+1) := by congr 1;have:=hr.apos;omega
      _=2^(a-1)*2 := by rw [pow_succ]
      _=2*2^(a-1) := by ring
  have ha3 : (3:ℕ)^a=3*3^(a-1) := by
    calc
      _=3^((a-1)+1) := by congr 1;have:=hr.apos;omega
      _=3^(a-1)*3 := by rw [pow_succ]
      _=3*3^(a-1) := by ring
  rw [ha2] at hx
  rw [ha3] at hpeak
  have hd : 2≤(2:ℕ)^(a-1) := by
    calc
      2=(2:ℕ)^1 := by norm_num
      _≤2^(a-1) := Nat.pow_le_pow_right (by decide) (by have:=hr.apos;omega)
  have hdt : 2≤2^(a-1)*t := by nlinarith
  have hm := Nat.mul_le_mul_left ((3:ℕ)^(a-1)) hdt
  have h1:=congrArg (fun n:ℕ=>2*3^(a-1)*n) hx
  have h2:=congrArg (fun n:ℕ=>2^(a-1)*n) hpeak
  nlinarith

/-- A fixed rational comparison gives a uniform clock estimate for all rises. -/
theorem run_clock {p q a e x y : ℕ} (hp : q≤p)
    (hpq : (3:ℕ)^q≤2^p) (hr : Run a e x y) :
    2^(q*e)*y^q≤2^(q+(p-q)*(a-1))*x^q := by
  let C := (2:ℕ)^(q*(a-1))
  let F := q+(p-q)*(a-1)
  have hscaled:=Nat.pow_le_pow_left (run_scaled hr) q
  have h2 : ((2:ℕ)^(a-1))^q=C := by dsimp only [C];rw [←pow_mul,Nat.mul_comm]
  have he : ((2:ℕ)^e)^q=2^(q*e) := by rw [←pow_mul,Nat.mul_comm]
  have h3 : ((3:ℕ)^(a-1))^q≤((2:ℕ)^p)^(a-1) := by
    calc
      _=((3:ℕ)^q)^(a-1) := by simp only [←pow_mul,Nat.mul_comm]
      _≤((2:ℕ)^p)^(a-1) := Nat.pow_le_pow_left hpq _
  have hexp : q+p*(a-1)=q*(a-1)+F := by
    dsimp only [F]
    have hd : p=q+(p-q) := by omega
    nlinarith
  have hC : 2^q*((2:ℕ)^p)^(a-1)=C*2^F := by
    dsimp only [C]
    rw [←pow_mul,←pow_add,←pow_add,hexp]
  have hh : C*(2^(q*e)*y^q)≤C*(2^F*x^q) := by
    calc
      _≤(2^q*((3:ℕ)^(a-1))^q)*x^q := by
        simpa only [mul_pow,h2,he,Nat.mul_assoc] using hscaled
      _≤(2^q*((2:ℕ)^p)^(a-1))*x^q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
      _=C*(2^F*x^q) := by rw [hC];ring
  have hc : 0<C := by dsimp only [C];positivity
  change 2^(q*e)*y^q≤2^F*x^q
  nlinarith

/-- The whole family of rational slopes retains the exact rise-one cost. -/
theorem run_clock_linear {p q a e x y : ℕ} (hp : q≤p) (hp2 : p≤2*q)
    (hpq : (3:ℕ)^q≤2^p) (hr : Run a e x y) :
    2^(q*e)*y^q≤2^((p-q)*a+(2*q-p))*x^q := by
  have h:=run_clock hp hpq hr
  have he : q+(p-q)*(a-1)=(p-q)*a+(2*q-p) := by
    have hd : (p-q)+(2*q-p)=q := by omega
    have ha : a=(a-1)+1 := by have:=hr.apos;omega
    nlinarith only [hd,ha]
  simpa only [he] using h

/-- Arbitrarily many steps, preserving the SAME intermediate endpoints. -/
theorem prefix_clock_rational {p q : ℕ} (hp : q≤p) (hp2 : p≤2*q)
    (hpq : (3:ℕ)^q≤2^p) (a e x : ℕ → ℕ) (n : ℕ)
    (hr : ∀ i<n,Run (a i) (e i) (x i) (x (i+1))) :
    2^(q*(∑ i∈range n,e i))*(x n)^q≤
      2^((p-q)*(∑ i∈range n,a i)+(2*q-p)*n)*(x 0)^q := by
  induction n with
  | zero => simp
  | succ n ih =>
    have old:=ih (fun i hi=>hr i (by omega))
    have step:=run_clock_linear hp hp2 hpq (hr n (by omega))
    simp only [Finset.sum_range_succ]
    calc
      _=2^(q*(∑ i∈range n,e i))*(2^(q*e n)*(x (n+1))^q) := by rw [Nat.mul_add,pow_add];ring
      _≤2^(q*(∑ i∈range n,e i))*(2^((p-q)*a n+(2*q-p))*(x n)^q) := Nat.mul_le_mul_left _ step
      _=2^((p-q)*a n+(2*q-p))*(2^(q*(∑ i∈range n,e i))*(x n)^q) := by ring
      _≤2^((p-q)*a n+(2*q-p))*(2^((p-q)*(∑ i∈range n,a i)+(2*q-p)*n)*(x 0)^q) := Nat.mul_le_mul_left _ old
      _=_ := by rw [←Nat.mul_assoc,←pow_add];congr 2;ring

/-- Quantitative all-length fall compactness, with any certified rational slope. -/
theorem prefix_falls_rational {p q : ℕ} (hq : 0<q)
    (hp : q≤p) (hp2 : p≤2*q) (hpq : (3:ℕ)^q≤2^p)
    {a e x : ℕ → ℕ} {n N : ℕ}
    (hr : ∀ i<n,Run (a i) (e i) (x i) (x (i+1)))
    (hend : 0<x n) (hstart : x 0<2^N) :
    q*(∑ i∈range n,e i)<q*N+(p-q)*(∑ i∈range n,a i)+(2*q-p)*n := by
  have hc:=prefix_clock_rational hp hp2 hpq a e x n hr
  have hxpos : 0<(x n)^q := by positivity
  have he : 2^(q*(∑ i∈range n,e i))≤2^(q*(∑ i∈range n,e i))*(x n)^q := by
    simpa using Nat.mul_le_mul_left (2^(q*(∑ i∈range n,e i)))
      (show 1≤(x n)^q from hxpos)
  have hs : (x 0)^q<((2:ℕ)^N)^q := Nat.pow_lt_pow_left hstart (by omega)
  have hm:=Nat.mul_lt_mul_of_pos_left hs
    (Nat.two_pow_pos ((p-q)*(∑ i∈range n,a i)+(2*q-p)*n))
  have hpow : (2:ℕ)^(q*(∑ i∈range n,e i))<
      2^(q*N+(p-q)*(∑ i∈range n,a i)+(2*q-p)*n) := by
    calc
      _≤2^((p-q)*(∑ i∈range n,a i)+(2*q-p)*n)*(x 0)^q := he.trans hc
      _<2^((p-q)*(∑ i∈range n,a i)+(2*q-p)*n)*((2:ℕ)^N)^q := hm
      _=_ := by rw [←pow_mul,←pow_add];congr 1;ring
  by_contra! hn
  have hb:=Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hn
  omega

/-- Coefficient3/5, with exact two-fifths overhead per Run. -/
theorem run_clock_8_5 {a e x y : ℕ} (hr : Run a e x y) :
    2^(5*e)*y^5≤2^(3*a+2)*x^5 := by
  have h:=run_clock (by decide : (5:ℕ)≤8)
    (by norm_num : (3:ℕ)^5≤2^8) hr
  have he : 5+(8-5)*(a-1)=3*a+2 := by have:=hr.apos;omega
  simpa only [he] using h

def rises (a : ℕ → ℕ) (n : ℕ) := ∑ i∈range n,a i

/-- Shared endpoints cancel; no new height bound is inserted at intermediate phases. -/
theorem prefix_clock (a e x : ℕ → ℕ) (n : ℕ)
    (hr : ∀ i<n,Run (a i) (e i) (x i) (x (i+1))) :
    2^(5*rises e n)*(x n)^5≤2^(3*rises a n+2*n)*(x 0)^5 := by
  induction n with
  | zero => simp [rises]
  | succ n ih =>
    have old:=ih (fun i hi=>hr i (by omega))
    have step:=run_clock_8_5 (hr n (by omega))
    simp only [rises,Finset.sum_range_succ]
    change 2^(5*(rises e n+e n))*(x (n+1))^5≤
      2^(3*(rises a n+a n)+2*(n+1))*(x 0)^5
    calc
      _=2^(5*rises e n)*(2^(5*e n)*(x (n+1))^5) := by rw [Nat.mul_add,pow_add];ring
      _≤2^(5*rises e n)*(2^(3*a n+2)*(x n)^5) := Nat.mul_le_mul_left _ step
      _=2^(3*a n+2)*(2^(5*rises e n)*(x n)^5) := by ring
      _≤2^(3*a n+2)*(2^(3*rises a n+2*n)*(x 0)^5) := Nat.mul_le_mul_left _ old
      _=_ := by rw [←Nat.mul_assoc,←pow_add];congr 2;omega

/-- Stronger all-length compactness: oldE<N+A is replaced by5E<5N+3A+2n. -/
theorem prefix_falls {a e x : ℕ → ℕ} {n N : ℕ}
    (hr : ∀ i<n,Run (a i) (e i) (x i) (x (i+1)))
    (hend : 0<x n) (hstart : x 0<2^N) :
    5*rises e n<5*N+3*rises a n+2*n := by
  have hc:=prefix_clock a e x n hr
  have hxpos : 0<(x n)^5 := by positivity
  have he : 2^(5*rises e n)≤2^(5*rises e n)*(x n)^5 := by
    simpa using Nat.mul_le_mul_left (2^(5*rises e n)) (show 1≤(x n)^5 from hxpos)
  have hs : (x 0)^5<((2:ℕ)^N)^5 := Nat.pow_lt_pow_left hstart (by decide)
  have hm:=Nat.mul_lt_mul_of_pos_left hs (Nat.two_pow_pos (3*rises a n+2*n))
  have hpow : (2:ℕ)^(5*rises e n)<2^(5*N+3*rises a n+2*n) := by
    calc
      _≤2^(3*rises a n+2*n)*(x 0)^5 := he.trans hc
      _<2^(3*rises a n+2*n)*((2:ℕ)^N)^5 := hm
      _=_ := by rw [←pow_mul,←pow_add];congr 1;omega
  by_contra! hn
  have hb:=Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hn
  omega

/-- Any prefix before first crossingT has a much smaller finite clock envelope. -/
theorem before_threshold {a e x : ℕ → ℕ} {n N T R : ℕ}
    (hr : ∀ i<n,Run (a i) (e i) (x i) (x (i+1)))
    (hend : 0<x n) (hstart : x 0<2^N) (hA : rises a n<T) (hn : n≤R) :
    5*(rises a n+rises e n)<5*N+8*(T-1)+2*R := by
  have h:=prefix_falls hr hend hstart
  omega

#print axioms prefix_clock_rational
#print axioms prefix_falls_rational
#print axioms run_scaled
#print axioms run_clock
#print axioms run_clock_8_5
#print axioms prefix_clock
#print axioms prefix_falls
#print axioms before_threshold
end CollatzConjecture.AlgebraicWindowClock

-- Combined unchanged own body: AlgebraicWindowBudget
/-!
Symbolic whole-window rise-budget families. The endpoint shared by each
successive pair is preserved throughout. Conditions on total falls and
next-cofactor divisibility are explicit; no whole numerical row or global
Collatz closure is claimed. C4/original Run/clock/order authors credited.
-/
namespace CollatzConjecture.AlgebraicWindowBudget
open Finset ThreeRiseArithmetic AlgebraicWindowClock AlgebraicCofactorBudget
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

/-- At the first Run, a shifted source gives a strict bound with no
per-transition rounding allowance. -/
theorem shifted_run_clock {p q a e x y : ℕ} (hq : 0<q) (hp : q≤p)
    (hpq : (3:ℕ)^q≤2^p) (hr : Run a e x y) :
    2^(q*e)*y^q<2^((p-q)*a)*(x+1)^q := by
  obtain ⟨t,_,_,hx,hpeak⟩:=run_quotient hr
  have hs : 2^(a+e)*y<3^a*(x+1) := by
    calc
      _=2^a*(2^e*y) := by rw [pow_add];ring
      _<2^a*(3^a*t) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos a)
      _=3^a*(x+1) := by rw [hx];ring
  have hraised:=Nat.pow_lt_pow_left hs (by omega : q≠0)
  let C := (2:ℕ)^(q*a)
  have h2 : ((2:ℕ)^(a+e))^q=C*2^(q*e) := by
    dsimp only [C]
    rw [←pow_mul,←pow_add]
    congr 1
    ring
  have h3 : ((3:ℕ)^a)^q≤((2:ℕ)^p)^a := by
    calc
      _=((3:ℕ)^q)^a := by simp only [←pow_mul,Nat.mul_comm]
      _≤((2:ℕ)^p)^a := Nat.pow_le_pow_left hpq a
  have hC : ((2:ℕ)^p)^a=C*2^((p-q)*a) := by
    dsimp only [C]
    rw [←pow_mul,←pow_add]
    congr 1
    have hd : p=q+(p-q) := by omega
    nlinarith only [hd]
  have hh : C*(2^(q*e)*y^q)<C*(2^((p-q)*a)*(x+1)^q) := by
    calc
      _<((3:ℕ)^a)^q*(x+1)^q := by simpa only [mul_pow,h2,Nat.mul_assoc] using hraised
      _≤((2:ℕ)^p)^a*(x+1)^q := Nat.mul_le_mul_right _ h3
      _=_ := by rw [hC];ring
  have hc : 0<C := by dsimp only [C];positivity
  nlinarith

/-- A strict whole-prefix transport saving the first transition allowance. -/
theorem shifted_prefix_clock {p q : ℕ} (hq : 0<q) (hp : q≤p)
    (hp2 : p≤2*q) (hpq : (3:ℕ)^q≤2^p)
    (a e x : ℕ → ℕ) (n : ℕ) (hn : 1≤n)
    (hr : ∀ i<n,Run (a i) (e i) (x i) (x (i+1))) :
    2^(q*rises e n)*(x n)^q<
      2^((p-q)*rises a n+(2*q-p)*(n-1))*(x 0+1)^q := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n
      simpa [rises] using shifted_run_clock hq hp hpq (hr 0 (by omega))
    have old:=ih (by omega) (fun i hi=>hr i (by omega))
    have step:=run_clock_linear hp hp2 hpq (hr n (by omega))
    simp only [rises,Finset.sum_range_succ]
    change 2^(q*(rises e n+e n))*(x (n+1))^q<
      2^((p-q)*(rises a n+a n)+(2*q-p)*((n+1)-1))*(x 0+1)^q
    calc
      _=2^(q*rises e n)*(2^(q*e n)*(x (n+1))^q) := by rw [Nat.mul_add,pow_add];ring
      _≤2^(q*rises e n)*(2^((p-q)*a n+(2*q-p))*(x n)^q) := Nat.mul_le_mul_left _ step
      _=2^((p-q)*a n+(2*q-p))*(2^(q*rises e n)*(x n)^q) := by ring
      _<2^((p-q)*a n+(2*q-p))*(2^((p-q)*rises a n+(2*q-p)*(n-1))*(x 0+1)^q) :=
        Nat.mul_lt_mul_of_pos_left old (Nat.two_pow_pos _)
      _=_ := by
        rw [←Nat.mul_assoc,←pow_add]
        congr 2
        have hd : (2*q-p)*(n-1)+(2*q-p)=(2*q-p)*n := by
          rw [←Nat.mul_succ]
          congr 1
          omega
        have hn' : n+1-1=n := by omega
        rw [hn']
        nlinarith only [hd]

/-- The last actual rise gives a source lower bound with one binary-bit margin. -/
theorem last_source_lower {a e x y : ℕ} (hr : Run a e x y) : 2^(a-1)≤x := by
  obtain ⟨t,ht,_,hx,_⟩:=run_quotient hr
  have hp : (2:ℕ)^a≤x+1 := by
    rw [hx]
    simpa using Nat.mul_le_mul_left (2^a) (show 1≤t by omega)
  have he:=GeneralRisePartition.two_pred hr.apos
  have hpos:=Nat.two_pow_pos (a-1)
  omega

/-- A single total-fall credit certifies the complete rise window, for any
length. This is a proved family theorem, not an assumed row bound. -/
theorem window_rise_bound {p q N K n : ℕ} (hq : 0<q)
    (hp : q≤p) (hp2 : p≤2*q) (hpq : (3:ℕ)^q≤2^p)
    (a e x : ℕ → ℕ)
    (hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)))
    (hs : x 0+1≤2^N)
    (hcredit : p*rises a n+(2*q-p)*(n-1)≤q*(rises e n+K)) :
    rises a (n+1)≤N+K := by
  by_cases hz : n=0
  · subst n
    have h:=run_source_bound (hr 0 (by omega)) hs
    simpa [rises] using h.trans (Nat.le_add_right N K)
  have hc:=shifted_prefix_clock hq hp hp2 hpq a e x n (by omega)
    (fun i hi=>hr i (by omega))
  have hl:=Nat.pow_le_pow_left (last_source_lower (hr n (by omega))) q
  have hl' : 2^(q*(a n-1))≤(x n)^q := by
    simpa only [←pow_mul,Nat.mul_comm] using hl
  have hlo:=Nat.mul_le_mul_left (2^(q*rises e n)) hl'
  have hs':(x 0+1)^q≤((2:ℕ)^N)^q:=Nat.pow_le_pow_left hs q
  have hm:=Nat.mul_le_mul_left (2^((p-q)*rises a n+(2*q-p)*(n-1))) hs'
  have hpow : (2:ℕ)^(q*(rises e n+(a n-1)))<
      2^(q*N+(p-q)*rises a n+(2*q-p)*(n-1)) := by
    calc
      _=2^(q*rises e n)*2^(q*(a n-1)) := by rw [Nat.mul_add,pow_add]
      _≤2^(q*rises e n)*(x n)^q := hlo
      _<2^((p-q)*rises a n+(2*q-p)*(n-1))*(x 0+1)^q := hc
      _≤2^((p-q)*rises a n+(2*q-p)*(n-1))*((2:ℕ)^N)^q := hm
      _=_ := by rw [←pow_mul,←pow_add];congr 1;ring
  have hlog : q*(rises e n+(a n-1))<q*N+(p-q)*rises a n+(2*q-p)*(n-1) := by
    by_contra! hn
    have h:=Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hn
    omega
  have hpa : (p-q)*rises a n+q*rises a n=p*rises a n := by
    rw [←Nat.add_mul]
    congr 1
    omega
  have hfinal : q*(rises a n+(a n-1))<q*(N+K) := by
    nlinarith only [hlog,hcredit,hpa]
  have hb : rises a n+(a n-1)<N+K := by
    by_contra! hn
    have h:=Nat.mul_le_mul_left q hn
    omega
  have ha:= (hr n (by omega)).apos
  simp only [rises,Finset.sum_range_succ]
  change rises a n+a n≤N+K
  omega

/-- All genuine row violations lie in one explicitly short-fall region. -/
theorem bad_window_falls {p q N K n : ℕ} (hq : 0<q)
    (hp : q≤p) (hp2 : p≤2*q) (hpq : (3:ℕ)^q≤2^p)
    (a e x : ℕ → ℕ)
    (hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)))
    (hs : x 0+1≤2^N) (hbad : N+K<rises a (n+1)) :
    q*(rises e n+K)<p*rises a n+(2*q-p)*(n-1) := by
  by_contra! hc
  have h:=window_rise_bound hq hp hp2 hpq a e x hr hs hc
  omega

#print axioms shifted_run_clock
#print axioms shifted_prefix_clock
#print axioms last_source_lower
#print axioms window_rise_bound
#print axioms bad_window_falls
end CollatzConjecture.AlgebraicWindowBudget

-- Combined unchanged own body: AlgebraicWindowCofactor
/-!
Exact symbolic reduction of ANY rise window to ONE terminal-cofactor
inequality. For two rises it is exactly the weighted-cofactor criterion.
Intermediate endpoints/cofactors are not chosen independently or replaced
by assumed row bounds. The remaining inequality is explicit and unproved
in general. Original Run/C4/clock authors retain all credit. GPT-6.1-Sol.
-/
namespace CollatzConjecture.AlgebraicWindowCofactor
open Finset ThreeRiseArithmetic AlgebraicWindowClock
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

theorem rises_ge_length {a e x : ℕ → ℕ} {n : ℕ}
    (hr : ∀ i<n,Run (a i) (e i) (x i) (x (i+1))) : n≤rises a n := by
  have h : (∑ i∈range n,(1:ℕ))≤∑ i∈range n,a i :=
    Finset.sum_le_sum (fun i hi=>(hr i (Finset.mem_range.mp hi)).apos)
  simpa only [rises,Finset.sum_const,Finset.card_range,smul_eq_mul,Nat.mul_one] using h

theorem shifted_run_exact {a e x y : ℕ} (hr : Run a e x y) :
    2^(a+e)*y<3^a*(x+1) := by
  obtain ⟨t,_,_,hx,hpeak⟩:=run_quotient hr
  calc
    _=2^a*(2^e*y) := by rw [pow_add];ring
    _<2^a*(3^a*t) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos a)
    _=3^a*(x+1) := by rw [hx];ring

theorem unshifted_run_exact {a e x y : ℕ} (hr : Run a e x y) :
    2^(a+e)*y≤4*3^(a-1)*x := by
  have h:=Nat.mul_le_mul_left 2 (run_scaled hr)
  have hp:=GeneralRisePartition.two_pred hr.apos
  calc
    _=2*(2^(a-1)*(2^e*y)) := by rw [pow_add,←hp];ring
    _≤2*(2*3^(a-1)*x) := h
    _=_ := by ring

/-- Exact all-length telescope, with only the FIRST source shifted. -/
theorem prefix_exact (a e x : ℕ → ℕ) (n : ℕ) (hn : 1≤n)
    (hr : ∀ i<n,Run (a i) (e i) (x i) (x (i+1))) :
    2^(rises a n+rises e n)*x n<
      2^(2*(n-1))*3^(rises a n-(n-1))*(x 0+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n
      simpa [rises] using shifted_run_exact (hr 0 (by omega))
    have old:=ih (by omega) (fun i hi=>hr i (by omega))
    have step:=unshifted_run_exact (hr n (by omega))
    have hAn:=rises_ge_length (n:=n) (fun i hi=>hr i (by omega : i<n+1))
    have han:= (hr n (by omega)).apos
    simp only [rises,Finset.sum_range_succ]
    change 2^((rises a n+a n)+(rises e n+e n))*x (n+1)<
      2^(2*((n+1)-1))*3^((rises a n+a n)-((n+1)-1))*(x 0+1)
    calc
      _=2^(rises a n+rises e n)*(2^(a n+e n)*x (n+1)) := by
        rw [←Nat.mul_assoc,←pow_add]
        congr 2
        omega
      _≤2^(rises a n+rises e n)*(4*3^(a n-1)*x n) := Nat.mul_le_mul_left _ step
      _=(4*3^(a n-1))*(2^(rises a n+rises e n)*x n) := by ring
      _<(4*3^(a n-1))*(2^(2*(n-1))*3^(rises a n-(n-1))*(x 0+1)) :=
        Nat.mul_lt_mul_of_pos_left old (by positivity)
      _=_ := by
        have h2 : 2+2*(n-1)=2*((n+1)-1) := by omega
        have h3 : (a n-1)+(rises a n-(n-1))=(rises a n+a n)-((n+1)-1) := by omega
        rw [show (4:ℕ)=2^2 by norm_num]
        calc
          _=(2^2*2^(2*(n-1)))*(3^(a n-1)*3^(rises a n-(n-1)))*(x 0+1) := by ring
          _=_ := by rw [←pow_add,←pow_add,h2,h3]

/-- Retain the last odd cofactor rather than discard it into a size bound. -/
theorem last_cofactor_lower {a e x y u : ℕ}
    (hr : Run a e x y) (hy : x+1=2^a*u) : 2^(a-1)*u≤x := by
  have hu : 0<u := by
    by_contra! hn
    have hz : u=0 := by omega
    rw [hz,mul_zero] at hy
    omega
  have hp : 0<2^(a-1)*u := Nat.mul_pos (Nat.two_pow_pos _) hu
  have he : 2*(2^(a-1)*u)=x+1 := by
    rw [←Nat.mul_assoc,GeneralRisePartition.two_pred hr.apos,←hy]
  omega

/-- ONE shared-cofactor inequality suffices for a whole window of ANY length.
For n1 its left side is exactly3^(a0), recovering the two-rise theorem. -/
theorem window_of_weight {N K n : ℕ} (a e x : ℕ → ℕ) (u : ℕ)
    (hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)))
    (hy : x n+1=2^(a n)*u) (hs : x 0+1≤2^N)
    (hw : 2^(2*(n-1))*3^(rises a n-(n-1))≤2^(rises e n+K)*u) :
    rises a (n+1)≤N+K := by
  by_cases hz : n=0
  · subst n
    have h:=run_source_bound (hr 0 (by omega)) hs
    simpa [rises] using h.trans (Nat.le_add_right N K)
  have hc:=prefix_exact a e x n (by omega) (fun i hi=>hr i (by omega))
  have hl:=last_cofactor_lower (hr n (by omega)) hy
  have hlo:=Nat.mul_le_mul_left (2^(rises a n+rises e n)) hl
  have hm:=Nat.mul_le_mul_left (2^(2*(n-1))*3^(rises a n-(n-1))) hs
  have hw':=(Nat.mul_le_mul_right (2^N) hw)
  have hpow : 2^(rises a n+rises e n+(a n-1))*u<2^(N+rises e n+K)*u := by
    calc
      _=2^(rises a n+rises e n)*(2^(a n-1)*u) := by rw [pow_add];ring
      _≤2^(rises a n+rises e n)*x n := hlo
      _<2^(2*(n-1))*3^(rises a n-(n-1))*(x 0+1) := hc
      _≤2^(2*(n-1))*3^(rises a n-(n-1))*2^N := by simpa only [Nat.mul_comm] using hm
      _≤(2^(rises e n+K)*u)*2^N := hw'
      _=_ := by rw [show N+rises e n+K=N+(rises e n+K) by omega,pow_add];ring
  have ha:=(hr n (by omega)).apos
  by_contra! hb
  have hb' : N+K<rises a n+a n := by simpa only [rises,Finset.sum_range_succ] using hb
  have he : N+rises e n+K≤rises a n+rises e n+(a n-1) := by omega
  have h:=Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) he)
  omega

/-- Every remaining violation must reverse that exact cofactor comparison. -/
theorem bad_window_weight {N K n : ℕ} (a e x : ℕ → ℕ) (u : ℕ)
    (hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)))
    (hy : x n+1=2^(a n)*u) (hs : x 0+1≤2^N)
    (hb : N+K<rises a (n+1)) :
    2^(rises e n+K)*u<2^(2*(n-1))*3^(rises a n-(n-1)) := by
  by_contra! hw
  have h:=window_of_weight a e x u hr hy hs hw
  omega

#print axioms rises_ge_length
#print axioms shifted_run_exact
#print axioms unshifted_run_exact
#print axioms prefix_exact
#print axioms last_cofactor_lower
#print axioms window_of_weight
#print axioms bad_window_weight
end CollatzConjecture.AlgebraicWindowCofactor

-- Combined unchanged own body: AlgebraicWindowFamilies
/-!
Simultaneous symbolic branch closure for arbitrary window lengths and
arbitrary positions of a high-three-depth next cofactor. No enumeration of
source residues, Run words or heights. This proves sufficient families only;
it does not discharge any entire new original table row. C4 and the original
Run/order/physical/clock authors retain all proof credit. GPT-6.1-Sol.
-/
namespace CollatzConjecture.AlgebraicWindowFamilies
open Finset ThreeRiseArithmetic AlgebraicWindowClock AlgebraicWindowBudget
open AlgebraicCofactorBudget AlgebraicWindowCofactor
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

/-- Every prefix fall is positive, so a prefix has at least its length in
fall credit. This statement retains the actual shared endpoints. -/
theorem falls_ge_length {a e x : ℕ → ℕ} {n : ℕ}
    (hr : ∀ i<n,Run (a i) (e i) (x i) (x (i+1))) : n≤rises e n := by
  have h : (∑ i∈range n,(1:ℕ))≤∑ i∈range n,e i :=
    Finset.sum_le_sum (fun i hi=>(hr i (Finset.mem_range.mp hi)).epos)
  simpa only [rises,Finset.sum_const,Finset.card_range,smul_eq_mul,Nat.mul_one] using h

/-- ALL cofactor and fall choices are covered at once when the preceding
total rise is small enough. Only one linear inequality is required. -/
theorem small_prefix {p q N K n : ℕ} (hq : 0<q)
    (hp : q≤p) (hp2 : p≤2*q) (hpq : (3:ℕ)^q≤2^p)
    (a e x : ℕ → ℕ)
    (hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)))
    (hs : x 0+1≤2^N)
    (hsmall : p*rises a n+(2*q-p)*(n-1)≤q*(n+K)) :
    rises a (n+1)≤N+K := by
  have hf:=falls_ge_length (n:=n) (fun i hi=>hr i (by omega : i<n+1))
  apply window_rise_bound hq hp hp2 hpq a e x hr hs
  exact hsmall.trans (Nat.mul_le_mul_left q (by omega))

/-- A high-three-depth next cofactor at ANY position contributes one large
fall to the whole window. No independent intermediate cofactors are assumed. -/
theorem high_next_anywhere {p q N K n C M j u : ℕ}
    (hq : 0<q) (hp : q≤p) (hp2 : p≤2*q) (hpq : (3:ℕ)^q≤2^p)
    (hC : 1≤C) (hj : j<n) (a e x : ℕ → ℕ)
    (hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)))
    (hs : x 0+1≤2^N) (hA : rises a n≤M) (hCa : C≤a j)
    (hy : x (j+1)+1=2^(a (j+1))*u) (hd : 3^C∣u)
    (hbudget : p*M+(2*q-p)*(n-1)≤q*(2*3^(C-1)+K)) :
    rises a (n+1)≤N+K := by
  have hr1:=hr j (by omega)
  have hr2:=hr (j+1) (by omega)
  have hdiv:=fall_order_of_next_dvd hC hCa hr1 hr2 hy hd
  have he : 2*3^(C-1)≤e j := Nat.le_of_dvd (by have:=hr1.epos;omega) hdiv
  have hsum : e j≤rises e n := by
    exact Finset.single_le_sum (fun i _=>Nat.zero_le (e i)) (Finset.mem_range.mpr hj)
  apply window_rise_bound hq hp hp2 hpq a e x hr hs
  calc
    _≤p*M+(2*q-p)*(n-1) := Nat.add_le_add_right (Nat.mul_le_mul_left p hA) _
    _≤q*(2*3^(C-1)+K) := hbudget
    _≤q*(rises e n+K) := Nat.mul_le_mul_left q (by omega)

/-- A concrete original four-rise input gets every first-three-rise sum at
most12, with no checking of its infinitely many fall/cofactor choices.
This is a PARTIAL branch of (4,100,118), not a whole input closure. -/
theorem four_100_small_prefix (a e x : ℕ → ℕ)
    (hr : ∀ i<4,Run (a i) (e i) (x i) (x (i+1)))
    (hs : x 0+1≤2^100) (hA : rises a 3≤12) : rises a 4≤118 := by
  have hc : 8*rises a 3+(2*5-8)*(3-1)≤5*(3+18) := by omega
  exact small_prefix (by decide : 0<(5:ℕ)) (by decide : 5≤(8:ℕ))
    (by decide : 8≤2*(5:ℕ)) (by norm_num : (3:ℕ)^5≤2^8) a e x hr hs hc

/-- The high-depth ANY-position theorem needs only small fixed arithmetic
for this same partial input. All prefix sums at most118 are covered if one
of the first3 next cofactors has depth6 and its preceding rise is at least6. -/
theorem four_100_high_next {j u : ℕ} (hj : j<3) (a e x : ℕ → ℕ)
    (hr : ∀ i<4,Run (a i) (e i) (x i) (x (i+1)))
    (hs : x 0+1≤2^100) (hA : rises a 3≤118) (ha : 6≤a j)
    (hy : x (j+1)+1=2^(a (j+1))*u) (hd : 3^6∣u) : rises a 4≤118 := by
  exact high_next_anywhere (K:=18) (by decide : 0<(5:ℕ)) (by decide : 5≤(8:ℕ))
    (by decide : 8≤2*(5:ℕ)) (by norm_num : (3:ℕ)^5≤2^8)
    (by decide : 1≤(6:ℕ)) hj a e x hr hs hA ha hy hd (by norm_num)

/-- Audit witness: the cofactor criterion is sufficient, NOT necessary.
This single elementary path already satisfies a+b=N+K but fails its weight
inequality. Thus proving all valid rows by that stronger criterion is not
automatically possible. No exhaustive search is involved. -/
theorem weight_not_necessary :
    Run 2 1 27 31 ∧ Run 5 1 31 121 ∧
    27+1≤(2:ℕ)^5 ∧ 2+5≤5+2 ∧ (2:ℕ)^(1+2)*1<3^2 := by
  refine ⟨?_,?_,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨by norm_num,by norm_num,⟨15,by norm_num⟩,⟨7,by norm_num,by norm_num⟩⟩
  · exact ⟨by norm_num,by norm_num,⟨60,by norm_num⟩,⟨1,by norm_num,by norm_num⟩⟩

#print axioms falls_ge_length
#print axioms small_prefix
#print axioms high_next_anywhere
#print axioms four_100_small_prefix
#print axioms four_100_high_next
#print axioms weight_not_necessary
end CollatzConjecture.AlgebraicWindowFamilies

-- Combined unchanged own body: AlgebraicWindowActual
/-!
Actual integral positive-cycle clients of the symbolic window bounds.
Only the canonical structural cycle hypotheses are used; no F71, Growth,
assumed table-row bound or independently selected endpoint occurs.
Credits: source277/physical/actual Run and C4/order/cofactor/clock authors.
-/
namespace CollatzConjecture.AlgebraicWindowActual
open Finset HeavyCyclic HercherThreeRise ActualTrueTrough ThreeRiseArithmetic
open AlgebraicWindowClock AlgebraicWindowBudget AlgebraicWindowCofactor
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

/-- Extract the shared actual path without any evaluator or row assumption. -/
theorem actual_runs (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) (j n : ℕ) :
    ∀ i<n,Run (rise w s (j+i))
      (exponent w (phase w s (j+(i+1)))-1)
      (endpoint w (phase w s (j+i))) (endpoint w (phase w s (j+(i+1)))) := by
  intro i _
  have h:=actual_run w ha hd hi (phase w s (j+i))
  rw [←at_succ w s (j+i)] at h
  simpa only [rise,Nat.add_assoc] using h

/-- The sharpened clock bound for EVERY length and phase of an actual cycle.
No arithmetic row evaluation is needed. -/
theorem prefix_falls (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) (j n N : ℕ) (hh : height w s j≤(N:ℝ)) :
    5*(∑ i∈range n,(exponent w (phase w s (j+(i+1)))-1))<
      5*N+3*(∑ i∈range n,rise w s (j+i))+2*n := by
  let a:=fun i=>rise w s (j+i)
  let e:=fun i=>exponent w (phase w s (j+(i+1)))-1
  let x:=fun i=>endpoint w (phase w s (j+i))
  have hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)) :=
    actual_runs w ha hd hi s j (n+1)
  have hs : x 0+1≤2^N := by simpa only [x,Nat.add_zero] using GeneralRiseActual.source_of_height w s j N hh
  have hp:=last_source_lower (hr n (by omega))
  have hx : 0<x n := (Nat.two_pow_pos _).trans_le hp
  exact AlgebraicWindowClock.prefix_falls (fun i hi=>hr i (by omega)) hx (by omega)

/-- ONE terminal-cofactor comparison certifies an actual whole window.
The comparison remains an explicit sufficient condition, not a proved row. -/
theorem window_of_weight (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) (j n N K u : ℕ) (hh : height w s j≤(N:ℝ))
    (hy : endpoint w (phase w s (j+n))+1=2^(rise w s (j+n))*u)
    (hw : 2^(2*(n-1))*3^((∑ i∈range n,rise w s (j+i))-(n-1))≤
      2^((∑ i∈range n,(exponent w (phase w s (j+(i+1)))-1))+K)*u) :
    (∑ i∈range (n+1),rise w s (j+i))≤N+K := by
  let a:=fun i=>rise w s (j+i)
  let e:=fun i=>exponent w (phase w s (j+(i+1)))-1
  let x:=fun i=>endpoint w (phase w s (j+i))
  have hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)) := actual_runs w ha hd hi s j (n+1)
  have hs : x 0+1≤2^N := by simpa only [x,Nat.add_zero] using GeneralRiseActual.source_of_height w s j N hh
  exact AlgebraicWindowCofactor.window_of_weight a e x u hr hy hs hw

/-- The rational whole-window fall budget on an actual cycle, uniform in
the window length and all heights. Only3^q≤2^p is supplied as a fixed proof. -/
theorem window_of_falls {p q : ℕ} (hq : 0<q) (hp : q≤p) (hp2 : p≤2*q)
    (hpq : (3:ℕ)^q≤2^p)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) (j n N K : ℕ) (hh : height w s j≤(N:ℝ))
    (hc : p*(∑ i∈range n,rise w s (j+i))+(2*q-p)*(n-1)≤
      q*((∑ i∈range n,(exponent w (phase w s (j+(i+1)))-1))+K)) :
    (∑ i∈range (n+1),rise w s (j+i))≤N+K := by
  let a:=fun i=>rise w s (j+i)
  let e:=fun i=>exponent w (phase w s (j+(i+1)))-1
  let x:=fun i=>endpoint w (phase w s (j+i))
  have hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)) := actual_runs w ha hd hi s j (n+1)
  have hs : x 0+1≤2^N := by simpa only [x,Nat.add_zero] using GeneralRiseActual.source_of_height w s j N hh
  exact window_rise_bound hq hp hp2 hpq a e x hr hs hc

#print axioms actual_runs
#print axioms prefix_falls
#print axioms window_of_weight
#print axioms window_of_falls
end CollatzConjecture.AlgebraicWindowActual

-- Combined unchanged own body: AlgebraicWindowNontrivial
/-!
Sharper symbolic transport on windows whose source points are at least2.
The minimum-source condition is explicit. It is not silently supplied by
F71 or by an unproved nontrivial-cycle normalization. Original Run/clock,
C4/cofactor and actual-cycle authors retain credit. GPT-6.1-Sol.
-/
namespace CollatzConjecture.AlgebraicWindowNontrivial
open Finset ThreeRiseArithmetic AlgebraicWindowClock
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

/-- The sharp uniform multiplicative overhead32/27 above(3/2)^a when
x≥2. Equality occurs for the allowed single Run from3to1. -/
theorem run_scaled {a e x y : ℕ} (hr : Run a e x y) (hxmin : 2≤x) :
    27*2^(a+e)*y≤32*3^a*x := by
  obtain ⟨t,ht,_,hx,hpeak⟩:=run_quotient hr
  have ha:=hr.apos
  by_cases ha1 : a=1
  · subst a
    rw [pow_add]
    norm_num at hx hpeak ⊢
    nlinarith
  by_cases ha2 : a=2
  · subst a
    rw [pow_add]
    norm_num at hx hpeak ⊢
    nlinarith
  have hpow : (8:ℕ)≤2^a := by
    have h:=Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (by omega : 3≤a)
    norm_num at h
    exact h
  have hbase : (32:ℕ)≤5*2^a := by omega
  have hmul : 32*3^a≤(5*2^a*3^a)*t := by
    calc
      _≤5*2^a*3^a := Nat.mul_le_mul_right _ hbase
      _≤(5*2^a*3^a)*t := by
        simpa using Nat.mul_le_mul_left (5*2^a*3^a) (show 1≤t by omega)
  have hs : 27*2^a*(2^e*y)≤32*3^a*x := by
    have hp:=congrArg (fun z:ℕ=>27*2^a*z) hpeak
    have hxx:=congrArg (fun z:ℕ=>32*3^a*z) hx
    ring_nf at hp hxx hmul ⊢
    omega
  simpa only [pow_add,Nat.mul_assoc] using hs

/-- Any two fixed small rational comparisons give a symbolic clock bound.
The overhead d is independent of the rise exponent and of the height. -/
theorem run_clock {p q d a e x y : ℕ} (hp : q≤p)
    (hpq : (3:ℕ)^q≤2^p) (hdq : (32:ℕ)^q≤2^d*27^q)
    (hr : Run a e x y) (hxmin : 2≤x) :
    2^(q*e)*y^q≤2^((p-q)*a+d)*x^q := by
  have hs:=Nat.pow_le_pow_left (run_scaled hr hxmin) q
  let C:=(27:ℕ)^q*2^(q*a)
  have h3 : ((3:ℕ)^a)^q≤((2:ℕ)^p)^a := by
    calc
      _=((3:ℕ)^q)^a := by simp only [←pow_mul,Nat.mul_comm]
      _≤((2:ℕ)^p)^a := Nat.pow_le_pow_left hpq a
  have h2 : ((2:ℕ)^(a+e))^q=2^(q*a)*2^(q*e) := by
    rw [←pow_mul,←pow_add]
    congr 1
    ring
  have hC : (27:ℕ)^q*((2:ℕ)^p)^a=C*2^((p-q)*a) := by
    dsimp only [C]
    rw [←pow_mul,Nat.mul_assoc,←pow_add]
    congr 2
    have he : p=q+(p-q) := by omega
    nlinarith only [he]
  have hh : C*(2^(q*e)*y^q)≤C*(2^((p-q)*a+d)*x^q) := by
    calc
      _≤(32:ℕ)^q*((3:ℕ)^a)^q*x^q := by simpa only [mul_pow,h2,C,Nat.mul_assoc] using hs
      _≤(2^d*27^q)*(((2:ℕ)^p)^a)*x^q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hdq h3)
      _=C*(2^((p-q)*a+d)*x^q) := by rw [mul_assoc (2^d) (27^q),hC,pow_add];ring
  have hc : 0<C := by dsimp only [C];positivity
  nlinarith

/-- Every Run in this whole window receives the smaller uniform overhead. -/
theorem prefix_clock {p q d : ℕ} (hp : q≤p)
    (hpq : (3:ℕ)^q≤2^p) (hdq : (32:ℕ)^q≤2^d*27^q)
    (a e x : ℕ → ℕ) (n : ℕ)
    (hr : ∀ i<n,Run (a i) (e i) (x i) (x (i+1)))
    (hmin : ∀ i<n,2≤x i) :
    2^(q*rises e n)*(x n)^q≤2^((p-q)*rises a n+d*n)*(x 0)^q := by
  induction n with
  | zero => simp [rises]
  | succ n ih =>
    have old:=ih (fun i hi=>hr i (by omega)) (fun i hi=>hmin i (by omega))
    have step:=run_clock hp hpq hdq (hr n (by omega)) (hmin n (by omega))
    simp only [rises,Finset.sum_range_succ]
    change 2^(q*(rises e n+e n))*(x (n+1))^q≤
      2^((p-q)*(rises a n+a n)+d*(n+1))*(x 0)^q
    calc
      _=2^(q*rises e n)*(2^(q*e n)*(x (n+1))^q) := by rw [Nat.mul_add,pow_add];ring
      _≤2^(q*rises e n)*(2^((p-q)*a n+d)*(x n)^q) := Nat.mul_le_mul_left _ step
      _=2^((p-q)*a n+d)*(2^(q*rises e n)*(x n)^q) := by ring
      _≤2^((p-q)*a n+d)*(2^((p-q)*rises a n+d*n)*(x 0)^q) := Nat.mul_le_mul_left _ old
      _=_ := by rw [←Nat.mul_assoc,←pow_add];congr 2;ring

/-- The resulting smaller fall envelope, still uniform in all exponents. -/
theorem prefix_falls {p q d : ℕ} (hq : 0<q) (hp : q≤p)
    (hpq : (3:ℕ)^q≤2^p) (hdq : (32:ℕ)^q≤2^d*27^q)
    {a e x : ℕ → ℕ} {n N : ℕ}
    (hr : ∀ i<n,Run (a i) (e i) (x i) (x (i+1)))
    (hmin : ∀ i<n,2≤x i) (hend : 0<x n) (hs : x 0<2^N) :
    q*rises e n<q*N+(p-q)*rises a n+d*n := by
  have hc:=prefix_clock hp hpq hdq a e x n hr hmin
  have hxpos : 0<(x n)^q := by positivity
  have hl : 2^(q*rises e n)≤2^(q*rises e n)*(x n)^q := by
    simpa using Nat.mul_le_mul_left (2^(q*rises e n)) (show 1≤(x n)^q from hxpos)
  have hpow : (2:ℕ)^(q*rises e n)<2^(q*N+(p-q)*rises a n+d*n) := by
    calc
      _≤2^((p-q)*rises a n+d*n)*(x 0)^q := hl.trans hc
      _<2^((p-q)*rises a n+d*n)*((2:ℕ)^N)^q :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hs (by omega)) (Nat.two_pow_pos _)
      _=_ := by rw [←pow_mul,←pow_add];congr 1;ring
  by_contra! hn
  have h:=Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hn
  omega

/-- Only fixed constants of at most205bits are checked; there is no
enumeration of starts, residues or exponent choices. -/
theorem prefix_falls_65_41 {a e x : ℕ → ℕ} {n N : ℕ}
    (hr : ∀ i<n,Run (a i) (e i) (x i) (x (i+1)))
    (hmin : ∀ i<n,2≤x i) (hend : 0<x n) (hs : x 0<2^N) :
    41*rises e n<41*N+24*rises a n+11*n := by
  exact prefix_falls (by decide : 0<(41:ℕ)) (by decide : 41≤(65:ℕ))
    (by norm_num : (3:ℕ)^41≤2^65) (by norm_num : (32:ℕ)^41≤2^11*27^41)
    hr hmin hend hs

#print axioms run_scaled
#print axioms run_clock
#print axioms prefix_clock
#print axioms prefix_falls
#print axioms prefix_falls_65_41
end CollatzConjecture.AlgebraicWindowNontrivial
