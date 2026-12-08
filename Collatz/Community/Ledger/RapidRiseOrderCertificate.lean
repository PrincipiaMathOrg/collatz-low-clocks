import Collatz.Community.Ledger.NextCofactorOneRiseBound

/-!
Small arithmetic query certificates for the WHOLE first-fall-one,
next-odd-cofactor-one subfamily. The initial odd cofactor is arbitrary.

Uses C4's exact unchanged NextCofactorOneRiseBound (c8fa9ab5...), whose
all-height logarithmic theorem and standard LTE/order argument retain C4's
credits. The public divisibility lemma below adapts its existing private
order-lower-bound proof; no novelty in multiplicative order is claimed.

Only O(log N) first-rise exponents need checking for a query (N,N+K).
No enumeration up to N, integer of size 2^N, cycle/F71/Growth assumption,
or numerical oracle is needed. This does not close the other subfamilies.
-/
namespace CollatzConjecture.RapidRiseOrderQueries
open ThreeRiseArithmetic
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

/-- Exact order, retaining divisibility rather than just its lower bound. -/
theorem order_divides {a k t : ℕ} (ha : 1≤a) (hk : 0<k)
    (hp : 3^a*t+1=2^k) : 2*3^(a-1)∣k := by
  have hmod : (2:ℕ)^k%3=1 := by
    rw [←hp,Nat.add_mod,Nat.mul_mod,
      Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega : a≠0))]
    norm_num
  have hEven : Even k := by
    rcases Nat.even_or_odd k with he | ho
    · exact he
    · obtain ⟨j,hj⟩ := ho
      have hj' : k=2*j+1 := by omega
      rw [hj',pow_add,pow_mul] at hmod
      norm_num [Nat.mul_mod,Nat.pow_mod] at hmod
  obtain ⟨s,hs⟩ := hEven
  have hks : k=2*s := by omega
  have hsp : 0<s := by omega
  have hfour : 3^a*t+1=(4:ℕ)^s := by rw [hp,hks,pow_mul];norm_num
  have h4p : 1<(4:ℕ)^s := by
    calc
      1<(4:ℕ)^1 := by norm_num
      _≤4^s := Nat.pow_le_pow_right (by decide) (by omega)
  have hd : (3:ℕ)^a∣4^s-1 := ⟨t,by omega⟩
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hLTE : multiplicity 3 ((4:ℕ)^s-1)=1+multiplicity 3 s := by
    have h3 : multiplicity 3 (3:ℕ)=1 := Nat.multiplicity_self (by decide)
    simpa only [one_pow,h3] using
      (Nat.multiplicity_pow_sub_pow (p:=3) (x:=4) (y:=1) (n:=s)
        (by decide : Odd (3:ℕ)) (by decide : (1:ℕ)<4)
        (by decide : (3:ℕ)∣4-1) (by decide : ¬(3:ℕ)∣4)
        (by omega : s≠0))
  have hav : a ≤ multiplicity 3 ((4:ℕ)^s-1) :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide : (3:ℕ)≠1) (by omega)).mp hd
  have hsd : (3:ℕ)^(a-1)∣s :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide : (3:ℕ)≠1)
      (by omega : s≠0)).mpr (by omega)
  simpa only [←hks] using Nat.mul_dvd_mul_left 2 hsd

theorem source_upper {N a b x y : ℕ} (r : Run a 1 x y)
    (hy : y+1=2^b) (hx : x+1≤2^N) : b+1≤N+a := by
  obtain ⟨t,ht,_,hs,hr⟩ := run_quotient r
  have hp : 3^a*t+1=(2:ℕ)^(b+1) := by
    rw [pow_succ]
    norm_num at hr
    omega
  have h34 : (3:ℕ)^a+1≤4^a := by
    have hlt := Nat.pow_lt_pow_left (by decide : (3:ℕ)<4)
      (by have:=r.apos;omega : a≠0)
    omega
  have hbound : (2:ℕ)^(b+1)≤2^(N+a) := by
    calc
      _=3^a*t+1 := hp.symm
      _≤(3^a+1)*t := by nlinarith
      _≤4^a*t := Nat.mul_le_mul_right t h34
      _=2^a*(x+1) := by
        rw [hs,show (4:ℕ)^a=2^a*2^a by rw [←mul_pow];norm_num]
        ring
      _≤2^a*2^N := Nat.mul_le_mul_left _ hx
      _=2^(N+a) := by rw [pow_add];ring
  by_contra! hn
  have := Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) hn
  omega

def D (a : ℕ) : ℕ := 2*3^(a-1)

def entry (N K a : ℕ) : Bool :=
  if 3^a+1≤2*N then decide (((N+a)/D a)*D a+a≤N+K+1) else true

def check (N K A : ℕ) : Bool :=
  decide (2*N<3^(A+1)+1) && (List.range' 1 A).all (entry N K)

/-- A checked table of A tiny divisibility tests covers arbitrary initial
cofactors and all possible second fall lengths for this whole subfamily. -/
theorem checked_bound {N K A a b f x y z : ℕ} (hN : 2≤N)
    (hc : check N K A=true) (r₁ : Run a 1 x y) (r₂ : Run b f y z)
    (hy : y+1=2^b) (hx : x+1≤2^N) : a+b≤N+K := by
  have hh : 2*N<3^(A+1)+1 ∧ (List.range' 1 A).all (entry N K)=true := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using hc
  have hpower := NextCofactorOneRiseBound.first_power_bound hN r₁ hy r₂.apos hx
  have ha : a≤A := by
    by_contra! hn
    have hp : (3:ℕ)^(A+1)≤3^a := Nat.pow_le_pow_right (by decide) hn
    omega
  have he := (List.all_eq_true.mp hh.2) a
    (by simp only [List.mem_range'_1];have:=r₁.apos;omega)
  have hmax : ((N+a)/D a)*D a+a≤N+K+1 := by
    simpa only [entry,if_pos hpower,decide_eq_true_eq] using he
  obtain ⟨t,_,_,_,hr⟩ := run_quotient r₁
  have hp : 3^a*t+1=(2:ℕ)^(b+1) := by
    rw [pow_succ]
    norm_num at hr
    omega
  have hd : D a∣b+1 := order_divides r₁.apos (by omega) hp
  have hu := source_upper r₁ hy hx
  obtain ⟨j,hj⟩ := hd
  have hD : 0<D a := by unfold D;positivity
  have hjle : j≤(N+a)/D a := (Nat.le_div_iff_mul_le hD).mpr (by nlinarith [hj])
  have hm := Nat.mul_le_mul_right (D a) hjle
  have hk : b+1≤((N+a)/D a)*D a := by nlinarith [hj]
  omega

#print axioms order_divides
#print axioms source_upper
#print axioms checked_bound
end CollatzConjecture.RapidRiseOrderQueries



/-! All 24 currently remaining TWO-RISE rows are checked on the entire
first-fall-one/next-cofactor-one branch. Other branches remain open.
C4's exact public all-height proof and original order/LTE/Run authors
retain credit. No whole-table or unconditional170 claim. GPT-6.1-Sol. -/
namespace CollatzConjecture.RapidRiseOrderTable
open ThreeRiseArithmetic RapidRiseOrderQueries
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

structure Query where
  N : ℕ
  K : ℕ
  deriving DecidableEq, Repr

def queries : List Query := [⟨224519,17⟩,⟨235745,16⟩,⟨384012,16⟩,⟨647476,17⟩,⟨1039710,20⟩,⟨1787745,17⟩,⟨2834057,85⟩,⟨4491844,85⟩,⟨7119356,86⟩,⟨11283836,92⟩,⟨17884335,86⟩,⟨28370425,709262⟩,⟨45380950,1134525⟩,⟨72590757,1814769⟩,⟨116115198,2902882⟩,⟨185774861,5264549⟩,⟨298576123,14049409⟩,⟨480399961,23291377⟩,⟨775040504,46073157⟩,⟨1255361203,105695292⟩,⟨2051528212,215699722⟩,⟨3377771532,722223489⟩,⟨5776114871,1889646924⟩,⟨10260298059,4720017486⟩]

def tableCheck : Bool := queries.all fun q=>decide (2≤q.N) && check q.N q.K 21

theorem rows_count : queries.length=24 := by decide +kernel

theorem table_checked : tableCheck=true := by decide +kernel

/-- Every source, initial cofactor and second fall in this subfamily.
All finite tests have been discharged internally. -/
theorem all_bounds (q : Query) (hq : q∈queries) {a b f x y z : ℕ}
    (r₁ : Run a 1 x y) (r₂ : Run b f y z)
    (hy : y+1=2^b) (hx : x+1≤2^q.N) : a+b≤q.N+q.K := by
  have h := (List.all_eq_true.mp table_checked) q hq
  have hh : 2≤q.N ∧ check q.N q.K 21=true := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using h
  exact checked_bound hh.1 hh.2 r₁ r₂ hy hx

/-- Tight table cells that the coarse N+floor(log2 N) bound does not cover. -/
theorem tight235745 {a b f x y z : ℕ}
    (r₁ : Run a 1 x y) (r₂ : Run b f y z)
    (hy : y+1=2^b) (hx : x+1≤2^235745) : a+b≤235761 := by
  exact all_bounds ⟨235745,16⟩ (by decide +kernel) r₁ r₂ hy hx

theorem tight384012 {a b f x y z : ℕ}
    (r₁ : Run a 1 x y) (r₂ : Run b f y z)
    (hy : y+1=2^b) (hx : x+1≤2^384012) : a+b≤384028 := by
  exact all_bounds ⟨384012,16⟩ (by decide +kernel) r₁ r₂ hy hx

/-- A too-small slack is actually rejected; this gate does not assert
arbitrary queries. The explicit Run pair below realizes the obstruction. -/
theorem reject_false_bound : check 17 0 3=false := by decide +kernel

theorem sharp17_gate : check 17 3 3=true := by decide +kernel

theorem witness_run1 : Run 3 1 77671 131071 := by
  refine ⟨by decide,by decide,?_,?_⟩
  · exact ⟨65535,by decide⟩
  · exact ⟨9709,by decide,by decide⟩

theorem witness_run2 : Run 17 1 131071 64570081 := by
  refine ⟨by decide,by decide,?_,?_⟩
  · exact ⟨32285040,by decide⟩
  · exact ⟨1,by decide,by decide⟩

theorem attained17 : 77671+1≤(2:ℕ)^17 ∧ 131071+1=(2:ℕ)^17 ∧
    (3+17:ℕ)=17+3 := by decide +kernel

#print axioms table_checked
#print axioms all_bounds
#print axioms tight235745
#print axioms tight384012
#print axioms witness_run1
#print axioms witness_run2
#print axioms reject_false_bound
end CollatzConjecture.RapidRiseOrderTable
