import Collatz.Ledger.HLRestartFlats
import Collatz.Ledger.HLMarkMinimum

/-!
# Integer divisor bounds at deep flat contacts

Use a positive completely multiplicative weight with W(2)=W(3)=1.
The existence of a gap d>1 with arbitrarily long runs of 1s on
both sides bounds the weight of every common divisor at sufficiently
deep interiors by W(2^d−2). A bounded affine path scales the bound.
-/

namespace CollatzConjecture.HLRestartCenter

open HLScopeFilter HLPriority HLRestartPrice HLGridBound HLPrimePacket
open HLRestartSpike (Pure Ones)
open HLRestartFlats
open HLMarkMinimum (Weight)

variable {x y e f : Seq} {a b d i j n p q r m : ℕ} {W : Weight}

def Clears (x e : Seq) (p q : ℕ) : Prop :=
  ∃ B, ∀ i, Interior e i B → q ∣ p*(x i+1)

def Bound (W : Weight) (x e : Seq) (n : ℕ) : Prop :=
  ∀ p q, 0<p → 0<q → Clears x e p q → W.val q ≤ n*W.val p

theorem Bound.mono (h : Bound W x e n) (v : n ≤ m) : Bound W x e m :=
  fun p q u w t => (h p q u w t).trans (Nat.mul_le_mul_right _ v)

theorem Clears.tail (h : Clears x e p q) (j : ℕ) :
    Clears (drop x j) (drop e j) p q := by
  obtain ⟨B,v⟩ := h
  refine ⟨B,fun i t => v (j+i) ⟨by have := t.1; omega,fun k l u => ?_⟩⟩
  have a := t.1
  have z := t.2 (k-j) (by omega) (by omega)
  rwa [drop,Nat.add_sub_of_le (by omega : j ≤ k)] at z

theorem Clears.pre (h : Clears (drop x j) (drop e j) p q) : Clears x e p q := by
  obtain ⟨B,v⟩ := h
  refine ⟨B+j,fun i t => ?_⟩
  have a := t.1
  have z := v (i-j) ⟨by omega,fun k l u => t.2 (j+k) (by omega) (by omega)⟩
  rwa [drop,Nat.add_sub_of_le (by omega : j ≤ i)] at z

theorem Bound.tail (h : Bound W x e n) (j : ℕ) :
    Bound W (drop x j) (drop e j) n :=
  fun p q u w t => h p q u w t.pre

theorem Bound.pre (h : Bound W (drop x j) (drop e j) n) : Bound W x e n :=
  fun p q u w t => h p q u w (t.tail j)

theorem Bound.iff (W : Weight) (x e : Seq) (n j : ℕ) :
    Bound W (drop x j) (drop e j) n ↔ Bound W x e n :=
  ⟨Bound.pre,fun t => t.tail j⟩

-- The same gcd reduction as HLMarkMinimum.of_integer, now at centered marks.
theorem of_integer (h : ∀ d, 0<d → Clears x e 1 d → W.val d ≤ n) :
    Bound W x e n := by
  intro p q hp hq u
  let g := Nat.gcd p q
  have hg : 0<g := Nat.gcd_pos_of_pos_left q hp
  have pp : g*(p/g)=p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have qq : g*(q/g)=q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  have v : 0<p/g := by
    by_contra! r
    rw [Nat.eq_zero_of_le_zero r,mul_zero] at pp
    omega
  have w : 0<q/g := by
    by_contra! r
    rw [Nat.eq_zero_of_le_zero r,mul_zero] at qq
    omega
  have c : Nat.Coprime (p/g) (q/g) := Nat.coprime_div_gcd_div_gcd hg
  have z : Clears x e 1 (q/g) := by
    obtain ⟨B,v⟩ := u
    refine ⟨B,fun i t => ?_⟩
    rw [one_mul]
    apply c.symm.dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left hg).mp
    rw [qq,←mul_assoc,pp]
    exact v i t
  calc
    W.val q = W.val g * W.val (q/g) := by rw [← W.mul g _ hg w,qq]
    _ ≤ W.val g * n := Nat.mul_le_mul_left _ (h _ w z)
    _ = n * W.val g := Nat.mul_comm _ _
    _ ≤ n * W.val p := Nat.mul_le_mul_left _ (by
      simpa only [← W.mul g (p/g) hg v,pp] using
        Nat.le_mul_of_pos_right (W.val g) (W.pos _ v))

theorem trivial_pow (h : W.val a=1) (p : 0 < a) (n : ℕ) : W.val (a^n)=1 := by
  induction n with
  | zero => rw [pow_zero,W.unit]
  | succ n ih => rw [pow_succ,W.mul _ _ (by positivity) p,ih,h,mul_one]

theorem Bound.descend (h : Bound W x e n) (w2 : W.val 2=1)
    (au : 0 < a) (bu : 0 < b) (lt : W.val a < W.val b)
    (v : Reaches x e y f a b) : ∃ m < n, Bound W y f m := by
  have one := h 1 1 (by decide) (by decide) ⟨0,fun _ _ => one_dvd _⟩
  rw [W.unit,mul_one] at one
  refine ⟨n-1,by omega,of_integer ?_⟩
  rintro d dp ⟨B,t⟩
  obtain ⟨r,s⟩ := v
  obtain ⟨m,g⟩ := s B
  have z : Clears x e (a*2^r) (b*d) := by
    refine ⟨m,fun i p => ?_⟩
    obtain ⟨w,u⟩ := g i p
    have k := t i w
    rw [one_mul] at k
    exact dvd_trans (Nat.mul_dvd_mul_left b k) u
  have w := h (a*2^r) (b*d) (by positivity) (Nat.mul_pos bu dp) z
  rw [W.mul _ _ bu dp,W.mul _ _ au (by positivity),
    trivial_pow w2 (by decide),mul_one] at w
  by_contra! m
  have y := (Nat.mul_lt_mul_of_pos_right lt (W.pos d dp)).trans_le w
  rw [Nat.mul_comm n] at y
  exact (not_lt_of_ge (Nat.mul_le_mul_left (W.val a) (by omega : n ≤ W.val d))) y

private theorem flat (hx : Marks x e) (t : Ones e i n) :
    2^n*(x (i+n)+1)=3^n*(x i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have y := ih (fun j l u => t j l (by omega))
    have z := hx.step (i+n)
    rw [t _ (by omega) (by omega),pow_one] at z
    rw [pow_succ,pow_succ',←Nat.add_assoc,mul_assoc,
      show 2*(x (i+n+1)+1)=3*(x (i+n)+1) by omega,←mul_assoc,
      mul_comm _ (3:ℕ),mul_assoc,y,mul_assoc]

theorem pulse (hx : Marks x e) (v : Pure e d) (t : Clears x e 1 q) :
    ∃ B, q ∣ (2^B*3^B)*(2^d-2) := by
  obtain ⟨B,g⟩ := t
  obtain ⟨i,l,h,u⟩ := v.2 (2*B+1)
  have a := g (i-B) ⟨by omega,fun j x y => u j (by omega) (by omega) (by omega)⟩
  have b := g (i+1+B) ⟨by omega,fun j x y => u j (by omega) (by omega) (by omega)⟩
  rw [one_mul] at a b
  have m : q ∣ 2^B*(x i+1) := by
    have y := flat hx (i:=i-B) (n:=B)
      (fun j x y => u j (by omega) (by omega) (by omega))
    rw [Nat.sub_add_cancel (by omega : B ≤ i)] at y
    rw [y]
    exact dvd_mul_of_dvd_right a _
  have n : q ∣ 3^B*(x (i+1)+1) := by
    rw [←flat hx (i:=i+1) (n:=B) (fun j x y => u j (by omega) (by omega) (by omega))]
    exact dvd_mul_of_dvd_right b _
  have w := hx.step i
  rw [h] at w
  have p : 4 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0<2) v.1
  have z : 2^d*(x (i+1)+1)=3*(x i+1)+(2^d-2) := by rw [mul_add,mul_one,w]; omega
  refine ⟨B,?_⟩
  have l₁ : q ∣ 2^B*3^B*(2^d*(x (i+1)+1)) := by
    rw [show 2^B*3^B*(2^d*(x (i+1)+1))=(2^B*2^d)*(3^B*(x (i+1)+1)) by ring]
    exact dvd_mul_of_dvd_right n _
  have l₂ : q ∣ 2^B*3^B*(3*(x i+1)) := by
    rw [show 2^B*3^B*(3*(x i+1))=(3^B*3)*(2^B*(x i+1)) by ring]
    exact dvd_mul_of_dvd_right m _
  rw [z,mul_add] at l₁
  exact (Nat.dvd_add_right l₂).mp l₁

theorem pure_bound (hx : Marks x e) (v : Pure e d) (w2 : W.val 2=1) (w3 : W.val 3=1) :
    Bound W x e (W.val (2^d-2)) := by
  apply of_integer
  intro d' dp t
  obtain ⟨B,y⟩ := pulse hx v t
  have p : 4 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0<2) v.1
  have z : 0 < 2^d-2 := by omega
  have pos : 0 < 2^B*3^B*(2^d-2) := by positivity
  obtain ⟨a,h⟩ := y
  rw [h] at pos
  have u : 0 < a := Nat.pos_of_mul_pos_left pos
  have eq := congrArg W.val h
  rw [W.mul _ _ (by positivity) z,W.mul _ _ (by positivity) (by positivity),
    trivial_pow w2 (by decide),trivial_pow w3 (by decide),
    one_mul,one_mul,W.mul _ _ dp u] at eq
  rw [eq]
  exact Nat.le_mul_of_pos_right _ (W.pos _ u)

#print axioms Bound.iff
#print axioms of_integer
#print axioms trivial_pow
#print axioms Bound.descend
#print axioms pulse
#print axioms pure_bound

variable {high : Bool} {M : ℕ} {L : List Test}

def Need (W : Weight) (high : Bool) (x e : Seq) (n : ℕ) : Prop :=
  if high then ¬ Bound W x e n else Bound W x e n

theorem Need.iff (W : Weight) (high : Bool) (x e : Seq) (n j : ℕ) :
    Need W high (drop x j) (drop e j) n ↔ Need W high x e n := by
  simp only [Need,Bound.iff]

def Best (W : Weight) (high : Bool) (M : ℕ) (e : Seq) : Prop :=
  ∀ i x, Marks x (drop e i) →
    ∀ {y f n}, Marks y f → HasUnboundedOrbit (y 0) → (high=true → n ≤ M) →
      Need W high y f n → Need W high x (drop e i) n

theorem Best.tail (h : Best W high M e) (j : ℕ) : Best W high M (drop e j) := by
  intro i
  rw [drop_add]
  exact h _

theorem Best.pre (h : Best W high M e) (j : ℕ) : Best W high M (cons j e) := by
  have t (i : ℕ) : drop (cons j e) (i+1)=drop e i := by
    funext k
    rw [drop,show i+1+k=i+k+1 by omega,cons]
    rfl
  intro i
  rcases i with _|i
  · intro x hx y f n hy u p v
    apply (Need.iff _ _ _ _ _ 1).mp
    have m : Marks (drop x 1) (drop (drop (cons j e) 0) 1) :=
      HLScopeCommon.shift hx 1
    rw [drop_add,t] at m ⊢
    exact h 0 _ m hy u p v
  rw [t]
  exact h _

theorem Best.apply (h : Best W high M e) (hx : Marks x e)
    (hy : Marks y f) (u : HasUnboundedOrbit (y 0)) (p : high=true → n ≤ M)
    (v : Need W high y f n) : Need W high x e n := by
  have eq : drop e 0=e := by funext i; simp [drop]
  have t := h 0
  rw [eq] at t
  exact t x hx hy u p v

def heights (W : Weight) (high : Bool) (M d : ℕ) : Prop :=
  high=true → W.val (2^d-2) ≤ M

def test (W : Weight) (high : Bool) (M : ℕ) :=
  HLRestartSpike.test (heights W high M) (Best W high M) (fun h i => h.tail i)

theorem stable (W : Weight) (high : Bool) (M : ℕ) : Prefix (test W high M) :=
  HLRestartSpike.stable _ _ _ (fun h i => h.pre i)

theorem accepts (W : Weight) (high : Bool) (M : ℕ) : Accepts (test W high M) :=
  HLRestartSpike.accepts _ _ _

theorem available (W : Weight) (high : Bool) (M : ℕ) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) : Available (test W high M).holds := by
  classical
  let cost (n : ℕ) := if high then M-n else n
  let P (c : ℕ) := ∃ x e n, Marks x e ∧ HasUnboundedOrbit (x 0) ∧
    (high=true → n ≤ M) ∧ Need W high x e n ∧ cost n=c
  by_cases v : ∃ n, P n
  · obtain ⟨y,f,n,hy,w,z,t,d⟩ := Nat.find_spec v
    refine ⟨y,f,hy,w,fun _ _ _ i a ha b g m hb u' p l => ?_⟩
    have eq : a=drop y i := HLMarkMinimum.unique ha (HLScopeCommon.shift hy i)
    rw [eq,Need.iff]
    have le := Nat.find_min' v (show P (cost m) from ⟨b,g,m,hb,u',p,l,rfl⟩)
    have ord : cost n ≤ cost m := d.le.trans le
    clear d le v P
    unfold cost at ord
    cases high with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at ord
      exact (show Bound W y f n from t).mono ord
    | true =>
      simp only [ite_true] at ord
      have := p rfl
      exact fun h => t (h.mono (by omega))
  refine ⟨x,e,hx,u,fun _ _ _ i a ha b g m hb u' p l => ?_⟩
  exact absurd ⟨cost m,b,g,m,hb,u',p,l,rfl⟩ v

theorem selected (h : Preferred (test W high M) L x e)
    (m : test W high M ∈ L) (j : keep (tests L) e f)
    (t : heights W high M d) (v : Pure f d) : Best W high M f :=
  j (test W high M) (by simp [tests,m])
    (h.priority (available W high M h.min.marks h.min.escapes)) d t v

#print axioms Need.iff
#print axioms Best.pre
#print axioms stable
#print axioms accepts
#print axioms available
#print axioms selected

theorem Best.blocks (h : Best W high M e) (hx : Marks x e)
    (hy : Marks y f) (u : HasUnboundedOrbit (y 0))
    (w2 : W.val 2=1) (src : ∃ n, (high=true → n ≤ M) ∧ Bound W x e n)
    (au : 0 < a) (bu : 0 < b)
    (lt : if high then W.val b < W.val a else W.val a < W.val b)
    (v : Reaches x e y f a b ∧ Reaches y f x e b a) : False := by
  classical
  obtain ⟨n,cap,bound⟩ := src
  have ex : ∃ j, Bound W x e j := ⟨n,bound⟩
  have t := Nat.find_spec ex
  have m := Nat.find_min' ex bound
  cases high with
  | false =>
    obtain ⟨j,w,z⟩ := t.descend w2 au bu lt v.1
    exact Nat.find_min ex w (h.apply hx hy u (by simp) z)
  | true =>
    have first : Bound W y f (Nat.find ex) := by
      by_contra no
      exact h.apply hx hy u (fun _ => m.trans (cap rfl)) no t
    obtain ⟨j,w,z⟩ := first.descend w2 bu au lt v.2
    exact Nat.find_min ex w z

open HLForcedReset HLRestartAffine

theorem no_path {s : Seq} {D : ℕ → ℤ} {C z : ℕ}
    (h : Best W high M e) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (w2 : W.val 2=1) (w3 : W.val 3=1)
    (v : Pure e d) (q : heights W high M d)
    (lt : if high then W.val b < W.val a else W.val a < W.val b)
    (p : Path e f s D a b r C) (start : At (node a b r s D 0) (x 0) z) : False := by
  obtain ⟨y,hy,w,_,t⟩ := p.visitor hx u start
  exact h.blocks hx hy w w2 ⟨_,q,pure_bound hx v w2 w3⟩ p.oa.pos p.ob.pos lt
    (contacts p hx hy t)

#print axioms Best.blocks
#print axioms no_path

/-- The part of a positive number coprime to six. -/
def core : Weight where
  val n := ordCompl[3] (ordCompl[2] n)
  pos n hn := Nat.ordCompl_pos 3 (Nat.ordCompl_pos 2 hn.ne').ne'
  mul i j _ _ := by rw [Nat.ordCompl_mul i j,Nat.ordCompl_mul _ _ 3]

theorem core_two : core.val 2=1 := by
  change ordCompl[3] (ordCompl[2] 2)=1
  have p : ordCompl[2] 2=1 := by simpa using Nat.ordCompl_self_pow (k:=1) Nat.prime_two
  rw [p]
  exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_three).mpr (Or.inr (by decide))

theorem core_three : core.val 3=1 := by
  change ordCompl[3] (ordCompl[2] 3)=1
  rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by decide : ¬ 2 ∣ 3))]
  simpa using Nat.ordCompl_self_pow (k:=1) Nat.prime_three

theorem core_fix (h : ¬ 2 ∣ a) (g : ¬ 3 ∣ a) : core.val a=a := by
  change ordCompl[3] (ordCompl[2] a)=a
  rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr h)]
  exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_three).mpr (Or.inr g)

theorem no_kept {s : Seq} {D : ℕ → ℤ} {C z : ℕ} {g : Seq}
    (h : Preferred (test core high M) L x e)
    (m : test core high M ∈ L) (j : keep (tests L) e f)
    (hy : Marks y f) (u : HasUnboundedOrbit (y 0))
    (v : Pure f d) (q : high=true → core.val (2^d-2) ≤ M)
    (lt : if high then core.val b < core.val a else core.val a < core.val b)
    (p : Path f g s D a b r C) (start : At (node a b r s D 0) (y 0) z) : False :=
  no_path (selected h m j q v) hy u core_two core_three v q lt p start

#print axioms core_two
#print axioms core_three
#print axioms core_fix
#print axioms no_kept

end CollatzConjecture.HLRestartCenter
