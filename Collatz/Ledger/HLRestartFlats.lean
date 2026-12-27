import Collatz.Ledger.HLRestartSpike
import Collatz.Ledger.HLForcedReset

/-!
# Centered contacts in the interior of long runs of unit gaps

A bounded affine path between two odd gap streams must send long runs
of 1s to long runs of 1s, up to bounded losses at the ends. In their
interior the affine maps have common center −1. The result is symmetric
in the two streams even though the path representation is oriented.
-/

namespace CollatzConjecture.HLRestartFlats

open HLScopeFilter HLPriority HLRestartSpike HLForcedReset HLRestartAffine

variable {x y e f s : Seq} {D U : ℕ → ℤ} {a b r C i j n k : ℕ}

def Interior (e : Seq) (i n : ℕ) : Prop :=
  n ≤ i ∧ ∀ j, i ≤ j+n → j < i+n → e j=1

theorem Interior.mono (v : Interior e i n) (h : k ≤ n) : Interior e i k :=
  ⟨h.trans v.1,fun j l m => v.2 j (by omega) (by omega)⟩

private theorem bridge {L R : ℕ}
    (step : ∀ i, e i=1 → 0 ≤ U i →
      0 ≤ U (i+1) ∧ (U (i+1)=0 → U i=0 ∧ f i=1))
    (le : L ≤ R) (flat : ∀ i, L ≤ i → i < R → e i=1)
    (left : U L=0) (right : U R=0) :
    ∀ j, L ≤ j → j < R → U j=0 ∧ f j=1 := by
  have h (i : ℕ) (p : L ≤ i) (q : i ≤ R) :
      0 ≤ U i ∧ (U i=0 → ∀ j, L ≤ j → j < i → U j=0 ∧ f j=1) := by
    induction i,p using Nat.le_induction with
    | base => exact ⟨left.ge,fun _ j _ _ => False.elim (by omega)⟩
    | succ i p ih =>
      have t := ih (by omega)
      obtain ⟨z,w⟩ := step _ (flat _ p q) t.1
      refine ⟨z,fun v j a d => ?_⟩
      rcases lt_or_eq_of_le (show j ≤ i by omega) with u|u
      · exact t.2 (w v).1 j a u
      exact u.symm ▸ w v
  exact (h R le le_rfl).2 right

private theorem deep {B R : ℕ} (hx : Marks x e)
    (dr : ∀ i, date e i ≤ date f i+B ∧ date f i ≤ date e i+B)
    (step : ∀ i, f i=1 → 0 ≤ U i →
      0 ≤ U (i+1) ∧ (U (i+1)=0 → U i=0 ∧ e i=1))
    (zero : ∀ j, Ones e j R → Ones f j R → U j=0)
    (v : Interior f i (n+(2*B+1)*R+1)) :
    Interior e i n ∧ U i=0 := by
  let m := (2*B+1)*R
  have p : n+m+1 ≤ i := v.1
  obtain ⟨L,l,b,c⟩ := quiet hx dr (a:=i-(n+m)) (k:=R)
    (fun j lo hi => v.2 j (by omega) (by omega))
  obtain ⟨A,g,h,d⟩ := quiet hx dr (a:=i+n+1) (k:=R)
    (fun j lo hi => v.2 j (by omega) (by omega))
  have left := zero _ c (fun j lo hi => v.2 j (by omega) (by omega))
  have right := zero _ d (fun j lo hi => v.2 j (by omega) (by omega))
  have t := bridge step (by omega : L ≤ A)
    (fun j lo hi => v.2 j (by omega) (by omega)) left right
  exact ⟨⟨by omega,fun j lo hi => (t j (by omega) (by omega)).2⟩,
    (t i (by omega) (by omega)).1⟩

def shift (D : ℕ → ℤ) (s : Seq) (a b r i : ℕ) :=
  D i+(b:ℤ)*2^s i-(a:ℤ)*2^r

def cap (a b r C : ℕ) := C+b*2^C+a*2^r

variable (p : Path e f s D a b r C)
include p

theorem drift (i : ℕ) :
    date e i ≤ date f i+C ∧ date f i ≤ date e i+C := by
  have := p.total_time i
  have := p.lag i
  have := p.lag 0
  omega

theorem equation (i : ℕ) :
    (2:ℤ)^e i*shift D s a b r (i+1) =
      3*shift D s a b r i+(b:ℤ)*2^s i*(2^f i-2)-(a:ℤ)*2^r*(2^e i-2) := by
  have t : (2:ℤ)^e i*2^s (i+1)=2^f i*2^s i := by
    rw [←pow_add,←pow_add,show e i+s (i+1)=f i+s i by have := p.clock i; omega]
  unfold shift
  linear_combination p.step i + (b:ℤ)*t

theorem joint (l : Ones e i (cap a b r C)) (g : Ones f i (cap a b r C)) :
    shift D s a b r i=0 := by
  by_contra z
  have grow (m : ℕ) (q : m ≤ cap a b r C) :
      (m:ℤ) < shift D s a b r (i+m) ∨ shift D s a b r (i+m) < -(m:ℤ) := by
    induction m with
    | zero => simp only [Nat.add_zero,Nat.cast_zero]; omega
    | succ m ih =>
      have t := equation p (i+m)
      rw [l _ (by omega) (by omega),g _ (by omega) (by omega),pow_one,sub_self,
        mul_zero,mul_zero,add_zero,sub_zero] at t
      rw [←Nat.add_assoc]
      have := ih (by omega)
      omega
  let j := i+cap a b r C
  have v := grow (cap a b r C) le_rfl
  have t : (b:ℤ)*2^s j ≤ (b:ℤ)*2^C := by
    exact_mod_cast Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by decide : 0<2) (p.lag j))
  have w : (0:ℤ) ≤ (b:ℤ)*2^s j := by positivity
  have y : (0:ℤ) ≤ (a:ℤ)*2^r := by positivity
  have q := abs_le.mp (p.small j)
  change ((cap a b r C:ℕ):ℤ) < shift D s a b r j ∨
    shift D s a b r j < -((cap a b r C:ℕ):ℤ) at v
  unfold shift at v
  rw [show ((cap a b r C:ℕ):ℤ) = (C:ℤ)+(b:ℤ)*2^C+(a:ℤ)*2^r by unfold cap; push_cast; rfl] at v
  omega

#print axioms Interior.mono
#print axioms drift
#print axioms equation
#print axioms joint

omit p in
private theorem forward {P Q u v : ℤ} (a : 0 < P) (b : 0 < Q) (h : 0 < n)
    (z : 0 ≤ u) (t : P*v=3*u+Q*(2^n-2)) : 0 ≤ v ∧ (v=0 → u=0 ∧ n=1) := by
  have w : (2:ℤ) ≤ 2^n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (show 1 ≤ n by omega)
  have g := mul_nonneg b.le (sub_nonneg.mpr w)
  refine ⟨nonneg_of_mul_nonneg_right (by omega : 0 ≤ P*v) a,fun e => ?_⟩
  rw [e,mul_zero] at t
  refine ⟨by omega,?_⟩
  by_contra lt
  have r : (2:ℤ) < 2^n := by
    simpa using pow_right_strictMono₀ (by decide : (1:ℤ) < 2) (show 1 < n by omega)
  have := mul_pos b (sub_pos.mpr r)
  omega

def margin (a b r C : ℕ) := (2*C+1)*cap a b r C+1

theorem inside_left (hy : Marks y f) (z : Interior e i (n+margin a b r C)) :
    Interior f i n ∧ shift D s a b r i=0 := by
  unfold margin at z
  rw [←Nat.add_assoc] at z
  apply deep hy (fun i => (drift p i).symm) (U:=shift D s a b r)
    _ (fun j w v => joint p v w) z
  intro j one h
  have t := equation p j
  rw [one,pow_one,sub_self,mul_zero,sub_zero] at t
  have v := p.ob.pos
  exact forward (by decide : (0:ℤ) < 2)
    (by positivity : (0:ℤ) < (b:ℤ)*2^s j) (p.out j) h t

theorem inside_right (hx : Marks x e) (z : Interior f i (n+margin a b r C)) :
    Interior e i n ∧ shift D s a b r i=0 := by
  unfold margin at z
  rw [←Nat.add_assoc] at z
  have g (j : ℕ) (one : f j=1) (h : 0 ≤ -shift D s a b r j) :
      0 ≤ -shift D s a b r (j+1) ∧
      (-shift D s a b r (j+1)=0 → -shift D s a b r j=0 ∧ e j=1) := by
    have t := equation p j
    rw [one,pow_one,sub_self,mul_zero,add_zero] at t
    have v := p.oa.pos
    apply forward (by positivity : (0:ℤ) < 2^e j)
      (by positivity : (0:ℤ) < (a:ℤ)*2^r) (hx.pos j) h
    linear_combination -t
  obtain ⟨v,w⟩ := deep hx (drift p) (U:=fun j => -shift D s a b r j)
    g (fun j h₁ h₂ => by simp [joint p h₁ h₂]) z
  exact ⟨v,neg_eq_zero.mp w⟩

omit p in
theorem center (t : At (node a b r s D i) (x i) (y i))
    (h : shift D s a b r i=0) :
    b*2^s i*(y i+1)=a*2^r*(x i+1) := by
  unfold shift at h
  simp only [At,node,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at t
  zify
  linear_combination t+h

def Reaches (x e y f : Seq) (a b : ℕ) : Prop :=
  ∃ r, ∀ n, ∃ m, ∀ i, Interior e i m →
    Interior f i n ∧ b*(y i+1) ∣ a*2^r*(x i+1)

theorem contacts (hx : Marks x e) (hy : Marks y f)
    (t : ∀ i, At (node a b r s D i) (x i) (y i)) :
    Reaches x e y f a b ∧ Reaches y f x e b a := by
  constructor
  · refine ⟨r,fun n => ⟨n+margin a b r C,fun i hi => ?_⟩⟩
    obtain ⟨v,w⟩ := inside_left p hy hi
    refine ⟨v,2^s i,?_⟩
    rw [←center (t i) w]
    ring
  refine ⟨C,fun n => ⟨n+margin a b r C,fun i hi => ?_⟩⟩
  obtain ⟨v,w⟩ := inside_right p hx hi
  refine ⟨v,2^r*2^(C-s i),?_⟩
  calc
    _ = b*2^s i*(y i+1)*2^(C-s i) := by
      rw [mul_right_comm _ (y i+1),mul_assoc b (2^s i),←pow_add,Nat.add_sub_of_le (p.lag i)]
    _ = _ := by rw [center (t i) w]; ring

#print axioms inside_left
#print axioms inside_right
#print axioms center
#print axioms contacts

end CollatzConjecture.HLRestartFlats
