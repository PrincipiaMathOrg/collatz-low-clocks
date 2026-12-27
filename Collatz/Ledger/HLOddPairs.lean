import Collatz.Ledger.HLAllPrimes

/-!
# Two odd gap values at a single minimum

The schedule with polynomial 2^(k+1)+z and denominator 2^k+1 changes
the power dates modulo a prime divisor of the denominator. Entrance
holds after a bounded wait for k=1 and k=3.
-/

namespace CollatzConjecture.HLOddPairs

open HLScopeFilter HLScopeLagScore HLPriority HLRestartPrice
open HLResidue HLAllPrimes

variable {x e : Seq} {k l : ℕ} {L : List Test}

def Pair (e : Seq) (k : ℕ) := ∀ i, e i=1 ∨ e i=1+2*k

def p (k : ℕ) : Terms := [(0,2^(k+1)),(1,1)]
def w (e : Seq) (k i : ℕ) := date e i+1+(if e i=1 then 0 else k)

theorem Pair.bounded (h : Pair e k) : HLScopeRange.Bounded e :=
  ⟨1+2*k,fun i => by have := h i; omega⟩

theorem Pair.inc (h : Pair e k) : StrictMono (w e k) := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold w
  rw [date]
  have := h i
  split_ifs <;> omega

theorem Pair.powers (h : Pair e k) (i : ℕ) :
    dot (p k) (power e) i = dot [] (power e) i+(2^k+1)*2^(w e k i) := by
  simp only [p,dot,power,w,add_zero,zero_add,one_mul,date]
  rcases h i with a|a
  · rw [a,ite_eq_left rfl,add_zero,pow_add,pow_succ]
    ring
  by_cases z : k=0
  · simp [z,a,pow_succ]
    ring
  rw [ite_eq_right (by omega),a]
  rw [show 2*k=k+k by omega]
  simp only [pow_add,pow_succ]
  ring

theorem coprime (hk : 0 < k) : Nat.Coprime (2^k+1) 2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.coprime_two_right,Nat.odd_iff,pow_succ]
  omega

theorem Pair.visitor (h : Pair e k) (hk : 0 < k) (hx : Marks x e)
    (c : 2^k+1 ∣ x 0+1) : Schedule x e (p k) [] 1 (2^k+1) (w e k) := by
  refine ⟨hx,?_,?_,?_,coprime hk,h.inc,h.powers,?_⟩
  · simp [Fits,p]
  · simp [Fits]
  · simp [leading,p]
  simp only [p,dot,scaled,power,zero_add,add_zero,date,pow_zero,one_mul]
  have a := hx.step 0
  simp only [zero_add] at a
  rw [a]
  symm
  apply Nat.modEq_zero_iff_dvd.mpr
  rw [show 2^(k+1)*x 0+(3*x 0+1)=(2^k+1)*(2*x 0)+(x 0+1) by rw [pow_succ]; ring]
  exact dvd_add (dvd_mul_right _ _) c

variable [Fact l.Prime]

private theorem unit (hk : 0 < k) (dv : l ∣ 2^k+1) :
    (2:ZMod l) ≠ 0 ∧ (2:ZMod l)^k = -1 := by
  have a : (((2^k+1:ℕ):ℤ):ZMod l) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr (by exact_mod_cast dv)
  push_cast at a
  have t : (2:ZMod l)^k = -1 := eq_neg_of_add_eq_zero_left a
  refine ⟨?_,t⟩
  intro v
  rw [v,zero_pow hk.ne'] at t
  exact neg_ne_zero.mpr one_ne_zero t.symm

private theorem period (hk : 0 < k) (dv : l ∣ 2^k+1) :
    (2:ZMod l)^(2*k) = 1 := by
  rw [Nat.mul_comm,pow_mul,(unit hk dv).2]
  ring

theorem Pair.residue (h : Pair e k) (hk : 0 < k) (dv : l ∣ 2^k+1) (n : ℕ) :
    (2:ZMod l)^date e n = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [date,pow_add,ih,pow_succ]
    rcases h n with v|v
    · rw [v,pow_one]
    rw [v,pow_add _ 1,period hk dv,pow_one,mul_one]

theorem Pair.periodic (h : Pair e k) (hk : 0 < k) (dv : l ∣ 2^k+1) :
    ¬ Aperiodic l e := by
  intro a
  have m := a 0 (2*k) (fun n => by
    dsimp only
    rw [h.residue hk dv,h.residue hk dv,zero_add,pow_add,period hk dv,one_mul])
  omega

theorem Pair.decode (h : Pair e k) (hk : 0 < k) (dv : l ∣ 2^k+1)
    {i j : ℕ} (eq : (2:ZMod l)^w e k i = 2^w e k j)
    (same : (2:ZMod l)^i = 2^j) : e i = e j := by
  have nz := (unit hk dv).1
  have neu : (1:ZMod l) ≠ -1 := by
    intro r
    apply nz
    calc
      (2:ZMod l) = 1+1 := by ring
      _ = 0 := by nth_rw 2 [r]; ring
  unfold w at eq
  simp only [pow_add,h.residue hk dv,same,pow_one] at eq
  have b := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ nz) nz) eq
  have := h i
  have := h j
  split_ifs at b <;> simp only [pow_zero,(unit hk dv).2] at b <;>
    first | exact (neu b).elim | exact (neu b.symm).elim | omega

theorem Pair.free (h : Pair e k) (hk : 0 < k) (dv : l ∣ 2^k+1)
    (hx : Marks x e) (hu : HasUnboundedOrbit (x 0)) :
    Free (fun n => (2:ZMod l)^w e k n) := by
  have no {i j : ℕ} (lt : i < j)
      (eq : ∀ n, (2:ZMod l)^w e k (i+n) = 2^w e k (j+n)) : False := by
    let r := j-i
    have pos : 0 < r := by unfold r; omega
    have rep (a n : ℕ) : (2:ZMod l)^w e k (i+n) = 2^w e k (i+a*r+n) := by
      induction a with
      | zero => simp
      | succ a ih =>
        rw [Nat.succ_mul]
        have b := eq (a*r+n)
        rw [← Nat.add_assoc i (a*r) n] at b
        exact ih.trans (by rwa [show i+(a*r+r)+n=j+(a*r+n) by unfold r; omega])
    have m : i = i+2*k*r := by
      apply HLScopeLift.distinct hx hu
      intro n
      apply h.decode hk dv (rep (2*k) n)
      rw [pow_add _ (i+2*k*r),pow_add _ i (2*k*r),pow_mul _ (2*k) r,period hk dv,
        one_pow,mul_one,← pow_add]
    have t : 0 < 2*k*r := by positivity
    omega
  intro i j r
  exact le_antisymm (le_of_not_gt (fun b => no b (fun n => (r n).symm)))
    (le_of_not_gt (fun b => no b r))

#print axioms Pair.visitor
#print axioms Pair.periodic
#print axioms Pair.free

theorem bounded_start (i : ℕ) (b : HLScopeRange.Bounded (fun n => e (i+n))) :
    HLScopeRange.Bounded e := by
  induction i generalizing e with
  | zero => simpa using b
  | succ i ih =>
    have t : HLScopeRange.Bounded (fun n => e (1+(i+n))) := by
      have a : (fun n => e (1+(i+n))) = (fun n => e (i.succ+n)) := by
        funext n
        rw [show 1+(i+n)=i.succ+n by omega]
      rwa [a]
    obtain ⟨B,r⟩ := ih (e:=fun n => e (1+n)) t
    refine ⟨max (e 0) B,?_⟩
    rintro (_|n)
    · exact le_max_left _ _
    rw [show n+1=1+n by omega]
    exact (r n).trans (le_max_right _ _)

theorem no_change (h : Compared L x e) (s : Stable L) (mem : marker ∈ L) (i : ℕ)
    (b : HLScopeRange.Bounded (fun n => e (i+n)))
    {a q : Terms} {d D : ℕ} {u : Seq}
    (p : Schedule (fun n => x (i+n)) (fun n => e (i+n)) a q d D u)
    (two : (2:ZMod l) ≠ 0) (z : Free (fun n => (2:ZMod l)^u n)) :
    Aperiodic l (fun n => e (i+n)) := by
  have u0 := HLScopeCommon.unb_shift h.marks h.escapes i
  have adm := p.admissible (HLScopeCommon.pos_shift h.marks i) u0
  have max : Maximal (fun n => e (i+n)) := carry (maximal h s mem (bounded_start i b)) (HLAllPrimes.shift e i)
  have f : Aperiodic l (fun i => u (i+1)-u i) := by
    have t (n : ℕ) : u n = u 0+date (fun i => u (i+1)-u i) n := by
      induction n with
      | zero => simp [date]
      | succ n ih =>
        rw [date,← Nat.add_assoc,← ih]
        exact (Nat.add_sub_of_le (p.inc (Nat.lt_succ_self n)).le).symm
    apply z.of_mul (a:=(2:ZMod l)^u 0)
    intro n
    rw [t n,pow_add]
  exact (max adm.output (adm.unbounded u0) (HLAllPrimes.schedule p)
    (l:=l) ⟨Fact.out,two,f⟩).2.2

theorem no_tail (h : Compared L x e) (s : Stable L) (mem : marker ∈ L) (i : ℕ)
    (hk : 0 < k) (v : Pair (fun n => e (i+n)) k) :
    ¬ 2^k+1 ∣ x i+1 := by
  intro c
  obtain ⟨l,p,dv⟩ := Nat.exists_prime_and_dvd (show (2:ℕ)^k+1≠1 by
    have : 0 < (2:ℕ)^k := by positivity
    omega)
  let : Fact l.Prime := ⟨p⟩
  have hx := HLScopeCommon.shift h.marks i
  have u := HLScopeCommon.unb_shift h.marks h.escapes i
  exact v.periodic hk dv (no_change h s mem i v.bounded (v.visitor hk hx c)
    (unit hk dv).1 (v.free hk dv hx u))

#print axioms no_change
#print axioms no_tail

theorem no_13 (h : Compared L x e) (s : Stable L) (mem : marker ∈ L) (i : ℕ) :
    ¬ Pair (fun n => e (i+n)) 1 := by
  intro v
  apply no_tail h s mem (i+1) (k:=1) (by decide) (fun n => by
    dsimp only
    rw [Nat.add_assoc]
    exact v (1+n))
  have t := h.marks.step i
  rcases (show e i=1 ∨ e i=3 from v 0) with a|a <;>
    rw [a] at t <;> norm_num at t ⊢ <;> omega

theorem no_17 (h : Compared L x e) (s : Stable L) (mem : marker ∈ L) (i : ℕ) :
    ¬ Pair (fun n => e (i+n)) 3 := by
  intro v
  apply no_tail h s mem (i+2) (k:=3) (by decide) (fun n => by
    dsimp only
    rw [Nat.add_assoc]
    exact v (2+n))
  have t := h.marks.step i
  have u := h.marks.step (i+1)
  rw [show i+1+1=i+2 by omega] at u
  rcases (show e i=1 ∨ e i=7 from v 0) with a|a <;>
    rcases (show e (i+1)=1 ∨ e (i+1)=7 from v 1) with c|c <;>
      rw [a] at t <;> rw [c] at u <;> norm_num at t u ⊢ <;> omega

#print axioms no_13
#print axioms no_17

end CollatzConjecture.HLOddPairs
