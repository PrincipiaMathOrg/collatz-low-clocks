import Collatz.Ledger.HLOddPairs

/-!
# Delayed signed comparisons with two possible window lengths

Based on Sven Ullrich's window argument, Principia n-77a07f45b8.
The congruence at the initial integer is essential. A power of three
in its multiplier can be removed by advancing that many visits.
-/

namespace CollatzConjecture.HLWindow

open HLScopeFilter HLScopeLagScore HLPriority HLRestartPrice
open HLResidue HLAllPrimes

variable {x e b : Seq} {H A d r l : ℕ} {L : List Test}

def M (d : ℕ) := 2^d-1

theorem succ_M (d : ℕ) : M d+1=2^d :=
  Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))

theorem M_coprime (hd : 0<d) : (M d).Coprime 2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Nat.coprime_two_right,Nat.odd_iff]
  unfold M
  rw [pow_succ]
  have : 0 < (2:ℕ)^m := by positivity
  omega

private theorem bigger {a k : ℕ} (ha : 1<a) (hk : 1<k) :
    (a-1)*k < a^k-1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.lt_sub_iff_add_lt]
    have t := Nat.sub_add_cancel (show 1≤a by omega)
    have z : 0<(a-1)*(a-1) := by
      have y : 0<a-1 := by omega
      positivity
    rw [show Nat.succ 1=2 by rfl,pow_two]
    calc
      _ < (a-1+1)*(a-1+1) := by nlinarith
      _ = _ := by rw [t]
  | succ n hn ih =>
    have h : 1<a^n := one_lt_pow₀ ha (show n≠0 by omega)
    have w := Nat.mul_lt_mul_of_pos_left h (show 0<a-1 by omega)
    rw [pow_succ,Nat.mul_succ,Nat.lt_sub_iff_add_lt]
    rw [Nat.lt_sub_iff_add_lt] at ih
    rw [show a^n*a=a^n+(a-1)*a^n by
      rw [← one_add_mul,Nat.add_comm 1,Nat.sub_add_cancel ha.le,Nat.mul_comm]]
    omega

/-- If every prime of 2^d-1 divided 2^r-1, the lifting-the-exponent
identity at the common base would give a strictly impossible upper bound. -/
theorem separate (hr : 0<r) (lt : r<d) :
    ∃ l : ℕ, l.Prime ∧ l ∣ M d ∧ ¬ l ∣ M r := by
  by_contra! bad
  let g := Nat.gcd d r
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ hr
  have gd : g < d := lt_of_le_of_lt (Nat.le_of_dvd hr (Nat.gcd_dvd_right d r)) lt
  obtain ⟨k,eq⟩ := (show g ∣ d from Nat.gcd_dvd_left d r)
  have hk : 1<k := by
    by_contra! v
    have w := Nat.mul_le_mul_left g v
    omega
  have ap : 1<(2:ℕ)^g := one_lt_pow₀ (by decide) gp.ne'
  have am : 0<M g := by unfold M; omega
  have bound : M g*k<M d := by
    rw [show M d=(2^g)^k-1 by unfold M; rw [← pow_mul,← eq]]
    exact bigger ap hk
  have pos : 0<M g*k := by positivity
  apply (not_le.mpr bound)
  apply Nat.le_of_dvd pos
  rw [← Nat.factorization_le_iff_dvd (by omega) pos.ne',
    Nat.factorization_mul am.ne' (show k≠0 by omega)]
  intro p
  by_cases hp : p.Prime
  · by_cases dv : p ∣ M d
    · have dv' : p ∣ 2^g-1 := by
        unfold g
        rw [← Nat.pow_sub_one_gcd_pow_sub_one]
        exact Nat.dvd_gcd dv (bad p hp dv)
      have np : p≠2 := by
        rintro rfl
        exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) dv (dvd_refl _)
          (M_coprime (by omega))
      have no : ¬p ∣ 2^g := by
        intro w
        have v := hp.dvd_of_dvd_pow w
        exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt dv v (M_coprime (by omega))
      let : Fact p.Prime := ⟨hp⟩
      have f := Nat.multiplicity_pow_sub_pow (hp.odd_of_ne_two np) ap dv' no
        (show k≠0 by omega)
      rw [one_pow,← pow_mul,← eq] at f
      simp only [Nat.multiplicity_eq_factorization hp] at f
      exact f.le
    rw [Nat.factorization_eq_zero_of_not_dvd dv]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

#print axioms separate

structure Window (e b : Seq) (H A d : ℕ) : Prop where
  pos : 0<H
  bit : ∀ i, b i=0 ∨ b i=1
  eq : ∀ i, date e (i+H)=date e i+A+d*b i

def W (e b : Seq) (A r i : ℕ) := date e i+A+r*b i

def terms (H A d r : ℕ) : Terms := [(0,2^A*(M d-M r)),(H,M r)]

private theorem translated (e : Seq) (k n : ℕ) :
    date e (k+n) = date e k + date (fun i => e (k+i)) n := by
  induction n with
  | zero => simp [date]
  | succ n ih =>
    rw [← Nat.add_assoc k n 1,date,ih,date,Nat.add_assoc]

theorem Window.tail (h : Window e b H A d) (k : ℕ) :
    Window (fun i => e (k+i)) (fun i => b (k+i)) H A d := by
  refine ⟨h.pos,fun i => h.bit _,?_⟩
  intro i
  have t := h.eq (k+i)
  rw [Nat.add_assoc k i H,translated e k,translated e k] at t
  omega

theorem Window.recGap (h : Window e b H A d) (i : ℕ) :
    e (i+H)+d*b i=e i+d*b (i+1) := by
  have v := h.eq (i+1)
  rw [show i+1+H=i+H+1 by omega,date,h.eq,date] at v
  omega

theorem Window.bounded (h : Window e b H A d) (hx : Marks x e) :
    HLScopeRange.Bounded e := by
  refine ⟨A+d,?_⟩
  intro i
  have t := hx.inc.monotone (Nat.add_le_add_left h.pos i)
  rw [date,h.eq] at t
  rcases h.bit i with p|p <;> rw [p] at t <;> simp at t <;> omega

theorem Window.inc (h : Window e b H A d) (hx : Marks x e) (lt : r<d) :
    StrictMono (W e b A r) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have v := h.recGap i
  have z := hx.pos i
  have z' := hx.pos (i+H)
  unfold W
  rw [date]
  rcases h.bit i with a|a <;> rcases h.bit (i+1) with c|c <;>
    rw [a,c] at v ⊢ <;> simp only [mul_zero,mul_one] at v ⊢ <;> omega

theorem M_lt (lt : r<d) : M r < M d := by
  have := Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) lt
  have := succ_M r
  have := succ_M d
  omega

theorem Window.powers (h : Window e b H A d) (lt : r<d) (i : ℕ) :
    dot (terms H A d r) (power e) i = dot [] (power e) i+M d*2^(W e b A r i) := by
  simp only [terms,dot,power,W,add_zero,zero_add,h.eq]
  have t := Nat.sub_add_cancel (M_lt lt).le
  rcases h.bit i with v|v
  · simp only [v,mul_zero,add_zero,pow_add]
    calc
      _ = (M d-M r+M r)*(2^date e i*2^A) := by ring
      _ = _ := by rw [t]
  simp only [v,mul_one,pow_add]
  rw [←succ_M d,←succ_M r]
  calc
    _ = (M d-M r+M r)*(2^date e i*2^A)+M d*(2^date e i*2^A)*M r := by ring
    _ = _ := by rw [t]; ring

theorem Window.schedule (h : Window e b H A d) (hx : Marks x e)
    (hr : 0<r) (lt : r<d) (c : M r*x H ≡ M r*x 0 [MOD M d]) :
    Schedule x e (terms H A d r) [] H (M d) (W e b A r) := by
  refine ⟨hx,?_,?_,?_,M_coprime (by omega),h.inc hx lt,h.powers lt,?_⟩
  · simp [Fits,terms]
  · simp [Fits]
  · have m := Nat.sub_pos_of_lt (M_lt lt)
    simp only [terms,leading]
    positivity
  have v := congrArg (fun k => k*x 0) (h.powers lt 0)
  simp only [terms,dot,add_zero,zero_add] at v
  simp only [terms,dot,scaled,zero_add,add_zero]
  symm
  calc
    _ ≡ 2^A*(M d-M r)*(power e 0*x 0)+M r*(power e H*x 0) [MOD M d] := by
      apply Nat.ModEq.add (Nat.ModEq.refl _)
      convert c.mul_left (power e H) using 1 <;> ring
    _ = (M d*2^W e b A r 0)*x 0 := by rw [← v]; ring
    _ ≡ 0 [MOD M d] := (dvd_mul_of_dvd_left (dvd_mul_right _ _) _).modEq_zero_nat

#print axioms Window.schedule

theorem power_mod (d n : ℕ) : 2^(d*n) ≡ 1 [MOD M d] := by
  rw [pow_mul]
  have t : 2^d ≡ 1 [MOD M d] := Nat.modEq_sub (Nat.one_le_pow _ _ (by decide))
  simpa only [one_pow] using t.pow n

theorem Window.mod_gap (h : Window e b H A d) (i : ℕ) :
    2^e (i+H) ≡ 2^e i [MOD M d] := by
  have f (m n : ℕ) : 2^(m+d*n) ≡ 2^m [MOD M d] := by
    rw [pow_add]
    simpa using (power_mod d n).mul_left (2^m)
  exact (f _ (b i)).symm.trans (by rw [h.recGap]; exact f _ _)

theorem Window.advance (h : Window e b H A d) (hx : Marks x e) (hd : 0<d)
    {j i c : ℕ} (v : 3^j*c*x (i+H) ≡ 3^j*c*x i [MOD M d]) :
    c*x (i+j+H) ≡ c*x (i+j) [MOD M d] := by
  induction j generalizing i with
  | zero => simpa using v
  | succ j ih =>
    rw [show i+j.succ=i+1+j by omega]
    apply ih
    apply Nat.ModEq.cancel_left_of_coprime ((M_coprime hd).pow_right (e i))
    rw [show i+1+H=i+H+1 by omega]
    calc
      _ ≡ 2^e (i+H)*(3^j*c*x (i+H+1)) [MOD M d] :=
        (h.mod_gap i).symm.mul_right _
      _ = 3^j*c*(3*x (i+H)+1) := by rw [← hx.step (i+H)]; ring
      _ = 3^(j+1)*c*x (i+H)+3^j*c := by ring
      _ ≡ 3^(j+1)*c*x i+3^j*c [MOD M d] := v.add_right _
      _ = 3^j*c*(3*x i+1) := by ring
      _ = _ := by rw [← hx.step i]; ring

variable [Fact l.Prime]

private theorem zpow (l n : ℕ) : (2:ZMod l)^n=1 ↔ l ∣ M n := by
  rw [show M n=2^n-1 by rfl,← Nat.modEq_iff_dvd' (Nat.one_le_pow n 2 (by decide)),
    ← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact eq_comm

theorem nonzero (hd : 0<d) (dv : l ∣ M d) : (2:ZMod l) ≠ 0 := by
  have a := (zpow l d).mpr dv
  intro z
  rw [z,zero_pow hd.ne'] at a
  exact zero_ne_one a

theorem Window.mod_date (h : Window e b H A d) (dv : l ∣ M d) (i : ℕ) :
    (2:ZMod l)^date e (i+H)=(2:ZMod l)^date e i*2^A := by
  rw [h.eq,pow_add,pow_mul,(zpow l d).mpr dv,one_pow,mul_one,pow_add]

theorem Window.periodic (h : Window e b H A d) (hd : 0<d) (dv : l ∣ M d) :
    ¬ Aperiodic l e := by
  have eq (n k : ℕ) : (2:ZMod l)^date e (n+k*H)=(2:ZMod l)^date e n*(2^A)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,h.mod_date dv,ih,pow_succ _ k,mul_assoc]
  intro z
  have a := z 0 (d*H) (fun i => by
    dsimp only
    rw [zero_add,Nat.add_comm (d*H) i,eq i d,← pow_mul,Nat.mul_comm A d,
      pow_mul,(zpow l d).mpr dv,one_pow,mul_one])
  exact (Nat.mul_pos hd h.pos).ne a

private theorem synchronized {F G : Type} [Finite G] {Y : ℕ → F}
    {i j : ℕ} (lt : i<j) (v : ∀ n, Y (i+n)=Y (j+n))
    (X : ℕ → G) (d : ℕ) :
    ∃ u v : ℕ, u ≠ v ∧ (∀ n, Y (u+n)=Y (v+n)) ∧ ∀ n < d, X (u+n)=X (v+n) := by
  let r := j-i
  have hr : 0 < r := by unfold r; omega
  have rep (a n : ℕ) : Y (i+n) = Y (i+a*r+n) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul]
      have b := v (a*r+n)
      rw [← Nat.add_assoc i (a*r) n] at b
      exact ih.trans (by rwa [show i+(a*r+r)+n=j+(a*r+n) by unfold r; omega])
  let u (a : ℕ) (k : Fin d) := X (i+a*r+k.val)
  obtain ⟨a,b,n,h⟩ := Finite.exists_ne_map_eq_of_infinite u
  refine ⟨i+a*r,i+b*r,?_,fun t => (rep a t).symm.trans (rep b t),fun k hk => ?_⟩
  · intro v
    exact n (Nat.eq_of_mul_eq_mul_right hr (Nat.add_left_cancel v))
  exact congrFun h ⟨k,hk⟩

theorem Window.free (h : Window e b H A d) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) (hr : 0<r) (lt : r<d)
    (dv : l ∣ M d) (nd : ¬ l ∣ M r) :
    Free (fun n => (2:ZMod l)^W e b A r n) := by
  obtain ⟨B,a⟩ := h.bounded hx
  let X (i : ℕ) : ZMod l × Fin (B+1) :=
    ((2:ZMod l)^date e i,⟨e i,Nat.lt_succ_of_le (a i)⟩)
  have p := h.pos
  have nz := nonzero (by omega : 0<d) dv
  have diff := mt (zpow l r).mp nd
  have no {i j : ℕ} (ij : i<j)
      (eq : ∀ n, (2:ZMod l)^W e b A r (i+n) = 2^W e b A r (j+n)) : False := by
    obtain ⟨s,t,st,w,block⟩ :=
      synchronized (Y:=fun n => (2:ZMod l)^W e b A r n) ij eq X H
    have dates (n : ℕ) : (2:ZMod l)^date e (s+n)=2^date e (t+n) := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases m : n<H
        · exact congrArg Prod.fst (block n m)
        rw [show s+n=s+(n-H)+H by omega,show t+n=t+(n-H)+H by omega,h.mod_date dv,
          h.mod_date dv,ih _ (by omega)]
    have bits (n : ℕ) : b (s+n)=b (t+n) := by
      have v := w n
      simp only [W,pow_add,dates n] at v
      have y := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ nz) (pow_ne_zero _ nz)) v
      rcases h.bit (s+n) with f|f <;> rcases h.bit (t+n) with g|g <;>
        rw [f,g] at y ⊢ <;> simp only [mul_zero,mul_one,pow_zero] at y <;>
        first | exact (diff y).elim | exact (diff y.symm).elim
    apply st
    apply HLScopeLift.distinct hx u
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases m : n<H
      · exact congrArg (fun u => u.2.val) (block n m)
      have v := h.recGap (s+(n-H))
      have q := h.recGap (t+(n-H))
      rw [show s+(n-H)+H=s+n by omega, Nat.add_assoc s (n-H) 1,bits,bits,
        ih (n-H) (by omega)] at v
      rw [show t+(n-H)+H=t+n by omega,Nat.add_assoc t (n-H) 1] at q
      omega
  intro i j v
  exact le_antisymm (le_of_not_gt (fun b => no b (fun n => (v n).symm)))
    (le_of_not_gt (fun b => no b v))

#print axioms Window.advance
#print axioms Window.periodic
#print axioms Window.free

variable {y f : Seq}

theorem kept_maximal (h : Compared L x e) (s : Stable L) (mem : marker ∈ L)
    (hy : Marks y f) (u : HasUnboundedOrbit (y 0)) (k : keep (tests L) e f)
    (b : HLScopeRange.Bounded f) : Maximal f := by
  obtain ⟨z,g,hz,v,p,t⟩ := extension hy u b
  have m : marker ∈ tests L := by simp [tests,mem]
  intro z' g' hz' v' p' l' good
  exact k marker m ((h.compare hz v (k.trans (p.keep (stable_tests s)))).1 marker m t)
    hz' v' p' good

theorem Window.excludes (h : Window f b H A d) (hy : Marks y f)
    (u : HasUnboundedOrbit (y 0)) (m : Maximal f) (hr : 0<r) (lt : r<d) :
    ¬ M r*y H ≡ M r*y 0 [MOD M d] := by
  intro c
  obtain ⟨p,prime,dv,nd⟩ := separate hr lt
  let : Fact p.Prime := ⟨prime⟩
  have v := h.schedule hy hr lt c
  have a := v.admissible (HLScopeCommon.pos_shift hy 0) u
  have z := h.free hy u hr lt dv nd
  let w := W f b A r
  have q : Aperiodic p (fun i => w (i+1)-w i) := by
    have t (n : ℕ) : w n = w 0+date (fun i => w (i+1)-w i) n := by
      induction n with
      | zero => simp [date]
      | succ n ih =>
        rw [date,← Nat.add_assoc,← ih]
        exact (Nat.add_sub_of_le (v.inc (Nat.lt_succ_self n)).le).symm
    apply z.of_mul (a:=(2:ZMod p)^w 0)
    intro n
    rw [← pow_add,← t]
  exact h.periodic (by omega) dv (m a.output (a.unbounded u) (HLAllPrimes.schedule v)
    (l:=p) ⟨prime,nonzero (by omega : 0<d) dv,q⟩).2.2

/-- A congruence after clearing powers of three is forbidden at every
test-preserving comparison, including at any odd restart. -/
theorem no_kept (h : Compared L x e) (s : Stable L) (mem : marker ∈ L)
    (hy : Marks y f) (u : HasUnboundedOrbit (y 0)) (k : keep (tests L) e f)
    (w : Window f b H A d) (hr : 0<r) (lt : r<d) (j : ℕ) :
    ¬ 3^j*M r*y H ≡ 3^j*M r*y 0 [MOD M d] := by
  intro z
  have max : Maximal f := kept_maximal h s mem hy u k (w.bounded hy)
  have v := w.tail j
  have a := HLScopeCommon.shift hy j
  apply v.excludes a (HLScopeCommon.unb_shift hy u j)
    (carry max (HLAllPrimes.shift _ j)) hr lt
  simpa only [Nat.zero_add,Nat.add_zero] using
    w.advance hy (by omega) (j:=j) (i:=0) (c:=M r) (by simpa using z)

theorem no_tail (h : Compared L x e) (s : Stable L) (mem : marker ∈ L) (i : ℕ)
    (w : Window (fun n => e (i+n)) b H A d) (hr : 0<r) (lt : r<d) (j : ℕ) :
    ¬ 3^j*M r*x (i+H) ≡ 3^j*M r*x i [MOD M d] :=
  no_kept h s mem (HLScopeCommon.shift h.marks i)
    (HLScopeCommon.unb_shift h.marks h.escapes i) (keep_tail _ _ i) w hr lt j

#print axioms kept_maximal
#print axioms Window.excludes
#print axioms no_kept
#print axioms no_tail

/-- Congruent gaps advance the shifted marks by the fixed ratio 3/2. -/
theorem mod_shifted (hx : Marks x e) (p : ∀ i, ∃ a, e i=1+d*a) (n : ℕ) :
    2^n*(x n+1) ≡ 3^n*(x 0+1) [MOD M d] := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    obtain ⟨a,ha⟩ := p n
    have v : 2^e n ≡ 2 [MOD M d] := by
      rw [ha,pow_add]
      simpa only [pow_one,mul_one] using (power_mod d a).mul_left 2
    calc
      _ = 2^n*(2*x (n+1)+2) := by ring
      _ ≡ 2^n*(2^e n*x (n+1)+2) [MOD M d] :=
        ((v.symm.mul_right _).add_right _).mul_left _
      _ = 3*(2^n*(x n+1)) := by rw [hx.step]; ring
      _ ≡ 3*(3^n*(x 0+1)) [MOD M d] := ih.mul_left _
      _ = _ := by ring

theorem automatic (h : Compared L x e) (s : Stable L) (mem : marker ∈ L)
    (hy : Marks y f) (u : HasUnboundedOrbit (y 0)) (k : keep (tests L) e f)
    (w : Window f b H A d) (hr : 0<r) (lt : r<d) (p : ∀ i, ∃ a, f i=1+d*a)
    {j : ℕ} (cost : 3^j*M r*3^H ≡ 3^j*M r*2^H [MOD M d]) : False := by
  apply no_kept h s mem hy u k w hr lt j
  apply Nat.ModEq.cancel_left_of_coprime ((M_coprime (by omega : 0<d)).pow_right H)
  let c := 3^j*M r
  have v : c*(2^H*(y H+1)) ≡ c*2^H*(y 0+1) [MOD M d] := by
    apply ((mod_shifted hy p H).mul_left c).trans
    rw [← Nat.mul_assoc]
    exact cost.mul_right _
  apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (n:=M d) (2^H*c))
  convert v using 1 <;> dsimp [c] <;> ring

#print axioms mod_shifted
#print axioms automatic

end CollatzConjecture.HLWindow
