import Collatz.Ledger.HLOddPairs

/-!
# A signed schedule from two possible window sums

Suppose every window of a consecutive gaps has sum h or h+k
for some k≥2. If x_a ≡ x_0 mod 2^k−1 the two-tap polynomial
(2^k−2) 2^h + z^a splits the two possibilities into consecutive
output dates. A prime divisor of 2^k−1 then detects them.
-/

namespace CollatzConjecture.HLRestartWindow

open HLScopeFilter HLScopeLagScore HLPriority HLRestartPrice
open HLResidue HLAllPrimes

variable {e x : Seq} {a h k l i j : ℕ} {L : List Test}

def den (k : ℕ) := 2^k-1

def taps (a h k : ℕ) : Terms := [(0,(2^k-2)*2^h),(a,1)]

def bit (e : Seq) (a h i : ℕ) :=
  if date e (i+a)=date e i+h then 0 else 1

def out (e : Seq) (a h i : ℕ) := date e i+h+bit e a h i

structure Window (e : Seq) (a h k : ℕ) : Prop where
  len : 0 < a
  jump : 2 ≤ k
  sum : ∀ i, date e (i+a)=date e i+h ∨ date e (i+a)=date e i+h+k

theorem Window.bound (c : Window e a h k) (hx : Marks x e) (i : ℕ) :
    e i ≤ h+k := by
  have p := c.len
  have d := hx.inc.monotone (show i+1 ≤ i+a by omega)
  rw [date] at d
  have := c.sum i
  omega

theorem Window.inc (c : Window e a h k) (hx : Marks x e) : StrictMono (out e a h) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have r := c.sum i
  have q := c.sum (i+1)
  have d := c.jump
  have m := hx.pos i
  have n := hx.pos (i+a)
  unfold out bit
  rw [show i+1+a=i+a+1 by omega,date,date]
  rw [show i+1+a=i+a+1 by omega,date,date] at q
  split_ifs <;> omega

theorem Window.powers (c : Window e a h k) (i : ℕ) :
    dot (taps a h k) (power e) i=dot [] (power e) i+den k*2^(out e a h i) := by
  have b : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) c.jump
  have d : den k=2^k-2+1 := by unfold den; omega
  simp only [taps,dot,power,out,bit,add_zero,zero_add,one_mul]
  rcases c.sum i with z|z
  · rw [ite_eq_left z,z,add_zero,d,pow_add]
    ring
  have u := c.jump
  rw [ite_eq_right (by omega),z,pow_add,pow_add,pow_succ,pow_add]
  have t : 2^k-2+2^k=2*den k := by unfold den; omega
  calc
    _ = (2^k-2+2^k)*(2^h*2^date e i) := by ring
    _ = _ := by rw [t]; ring

theorem Window.coprime (c : Window e a h k) : Nat.Coprime (den k) 2 := by
  have p := c.jump
  have b : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) p
  rw [Nat.coprime_two_right,Nat.odd_iff]
  unfold den
  have w : 2^k=2^(k-1)*2 := by
    conv => lhs; rw [show k=k-1+1 by omega,pow_succ]
  omega

theorem Window.visitor (c : Window e a h k) (hx : Marks x e)
    (entry : x a ≡ x 0 [MOD den k]) :
    Schedule x e (taps a h k) [] a (den k) (out e a h) := by
  refine ⟨hx,?_,?_,?_,c.coprime,c.inc hx,c.powers,?_⟩
  · simp [Fits,taps]
  · simp [Fits]
  · simp [leading,taps]
  have t : den k ∣ dot (taps a h k) (power e) 0*x 0 := by
    rw [c.powers,dot,zero_add]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  apply Nat.ModEq.trans (show 0 ≡ dot (taps a h k) (power e) 0*x 0 [MOD den k] from
    (Nat.modEq_zero_iff_dvd.mpr t).symm)
  simp only [taps,scaled,dot,zero_add,add_zero,one_mul,add_mul,mul_assoc]
  exact Nat.ModEq.add_left _ (entry.symm.mul_left _)

#print axioms Window.bound
#print axioms Window.inc
#print axioms Window.powers
#print axioms Window.visitor

private theorem extend {α : Type} {X : ℕ → α} (g : α → α)
    (st : ∀ n, X (n+a)=g (X n)) (hp : 0 < a)
    (s : ∀ n < a, X (i+n)=X (j+n)) : ∀ n, X (i+n)=X (j+n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases t : n < a
    · exact s n t
    have r := congrArg g (ih (n-a) (by omega))
    rw [←st,←st,show i+(n-a)+a=i+n by omega,show j+(n-a)+a=j+n by omega] at r
    exact r

variable [Fact l.Prime]

theorem modulus (c : Window e a h k) (d : l ∣ den k) :
    (2:ZMod l) ≠ 0 ∧ (2:ZMod l)^k=1 := by
  have b : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) c.jump
  have z : ((den k:ℕ):ZMod l)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr d
  have p : (2:ZMod l)^k=1 := by
    rw [show (2:ZMod l)=((2:ℕ):ZMod l) by simp,←Nat.cast_pow,
      show (2:ℕ)^k=den k+1 by unfold den; omega,Nat.cast_add,z]
    simp
  refine ⟨?_,p⟩
  intro q
  have h := c.jump
  rw [q,zero_pow (by omega : k ≠ 0)] at p
  exact zero_ne_one p

theorem Window.step (c : Window e a h k) (d : l ∣ den k) (n : ℕ) :
    (2:ZMod l)^date e (n+a)=(2:ZMod l)^date e n*2^h := by
  rcases c.sum n with r|r
  · rw [r,pow_add]
  rw [r,pow_add,(modulus c d).2,mul_one,pow_add]

theorem Window.periodic (c : Window e a h k) (d : l ∣ den k) :
    ¬ Aperiodic l e := by
  intro r
  obtain ⟨i,j,ne,z⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i (n : Fin a) => (2:ZMod l)^date e (i+n.val))
  have t (n : ℕ) (p : n < a) : (2:ZMod l)^date e (i+n) = 2^date e (j+n) :=
    congrFun z ⟨n,p⟩
  exact ne (r i j (extend (X:=fun n => (2:ZMod l)^date e n) (· * 2^h) (c.step d)
    c.len t))

theorem Window.same (c : Window e a h k) (d : l ∣ den k)
    (p : (2:ZMod l)^date e i=2^date e j)
    (s : (2:ZMod l)^out e a h i=2^out e a h j) :
    date e (i+a)+date e j=date e (j+a)+date e i := by
  have u := (modulus c d).1
  unfold out bit at s
  rw [pow_add,pow_add _ (date e i),pow_add _ (date e j+h),pow_add _ (date e j),p] at s
  have t := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (date e j) u) (pow_ne_zero h u)) s
  have b : (2:ZMod l) ≠ 1 := by
    intro y
    exact u (add_left_cancel (show (1:ZMod l)+2=1+0 by rw [y,one_add_one_eq_two,add_zero,y]))
  have z := c.sum i
  have v := c.sum j
  split_ifs at t <;> simp only [pow_zero,pow_one] at t <;>
    first | exact (b t).elim | exact (b t.symm).elim | omega

#print axioms modulus
#print axioms Window.step
#print axioms Window.periodic
#print axioms Window.same

theorem Window.free (c : Window e a h k) (d : l ∣ den k) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) : Free (fun i => (2:ZMod l)^out e a h i) := by
  have no {i j : ℕ} (lt : i < j)
      (eq : ∀ n, (2:ZMod l)^out e a h (i+n) = 2^out e a h (j+n)) : False := by
    let r := j-i
    have pos : 0 < r := by unfold r; omega
    have rep (b n : ℕ) :
        (2:ZMod l)^out e a h (i+n) = 2^out e a h (i+b*r+n) := by
      induction b with
      | zero => simp
      | succ b ih =>
        rw [Nat.succ_mul]
        have v := eq (b*r+n)
        rw [←Nat.add_assoc i (b*r) n] at v
        exact ih.trans (by rwa [show i+(b*r+r)+n=j+(b*r+n) by unfold r; omega])
    let Y (t : ℕ) (n : Fin a) : ZMod l × Fin (h+k+1) :=
      (2^date e (i+t*r+n.val),⟨e (i+t*r+n.val),Nat.lt_succ_of_le (c.bound hx _)⟩)
    obtain ⟨p,q,ne,b⟩ := Finite.exists_ne_map_eq_of_infinite Y
    let v := i+p*r
    let w := i+q*r
    have t (n : ℕ) : (2:ZMod l)^date e (v+n) = 2^date e (w+n) :=
      extend (X:=fun n => (2:ZMod l)^date e n) (· * 2^h) (c.step d)
        c.len (fun n hn => congrArg Prod.fst (congrFun b ⟨n,hn⟩)) n
    have m (n : ℕ) := c.same d (t n) ((rep p n).symm.trans (rep q n))
    have e_eq (n : ℕ) : e (v+n)=e (w+n) := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases lo : n < a
        · exact congrArg (fun z : ZMod l × Fin (h+k+1) => z.2.val) (congrFun b ⟨n,lo⟩)
        have t := c.len
        have h₀ := m (n-a)
        have h₁ := m (n-a+1)
        rw [show v+(n-a)+a=v+n by omega,show w+(n-a)+a=w+n by omega] at h₀
        rw [show v+(n-a+1)+a=v+n+1 by omega,show w+(n-a+1)+a=w+n+1 by omega,
          ←Nat.add_assoc v (n-a),←Nat.add_assoc w (n-a),date,date,date,date] at h₁
        have := ih (n-a) (by omega)
        omega
    exact ne (Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel
      (show i+p*r=i+q*r from HLScopeLift.distinct hx u e_eq)))
  intro i j b
  exact le_antisymm (le_of_not_gt (fun z => no z (fun n => (b n).symm)))
    (le_of_not_gt (fun z => no z b))

#print axioms Window.free

theorem Window.denom_pos (c : Window e a h k) : 1 < den k := by
  have p : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) c.jump
  unfold den
  omega

theorem Window.no_match (c : Window e a h k) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) (m : Maximal e) : ¬ x a ≡ x 0 [MOD den k] := by
  intro entry
  obtain ⟨l,p,dv⟩ := Nat.exists_prime_and_dvd c.denom_pos.ne'
  let : Fact l.Prime := ⟨p⟩
  have two := (modulus c dv).1
  have f := c.visitor hx entry
  have adm := f.admissible (HLScopeCommon.pos_shift hx 0) u
  let w := out e a h
  have aperiodic : Aperiodic l (fun i => w (i+1)-w i) := by
    have t (n : ℕ) : w n=w 0+date (fun i => w (i+1)-w i) n := by
      induction n with
      | zero => simp [date]
      | succ n ih =>
        rw [date,←Nat.add_assoc,←ih]
        exact (Nat.add_sub_of_le (f.inc (Nat.lt_succ_self n)).le).symm
    apply (c.free dv hx u).of_mul (a:=(2:ZMod l)^w 0)
    intro n
    change (2:ZMod l)^w n = _
    rw [t n,pow_add]
  exact c.periodic dv (m adm.output (adm.unbounded u) (HLAllPrimes.schedule f)
    (l:=l) ⟨p,two,aperiodic⟩).2.2

theorem no_tail (m : Compared L x e) (s : Stable L) (mem : marker ∈ L) (i : ℕ)
    (c : Window (fun n => e (i+n)) a h k) : ¬ x (i+a) ≡ x i [MOD den k] := by
  have hx := HLScopeCommon.shift m.marks i
  have b := HLOddPairs.bounded_start i ⟨h+k,c.bound hx⟩
  exact c.no_match hx (HLScopeCommon.unb_shift m.marks m.escapes i)
    (carry (maximal m s mem b) (HLAllPrimes.shift _ i))

#print axioms Window.denom_pos
#print axioms Window.no_match
#print axioms no_tail

end CollatzConjecture.HLRestartWindow
