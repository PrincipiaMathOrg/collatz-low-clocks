import Collatz.Ledger.HLScopeDecoder

/-!
# Two spacings without adjacent short spacings

The visitor in n-052d201543 is due to Mali. Its positive root decodes
the choice between the blocks r and s,r. The adaptive selection retains
these tests for **all** admissible pairs at one minimum.
-/

namespace CollatzConjecture.HLScopeMali

open HLScopeFilter HLScopeLagScore HLScopeRange HLPriority HLRestartPrice
open HLScopeAdaptive

variable {x e P : Seq} {s r : ℕ}

structure Isolated (e P : Seq) (s r : ℕ) : Prop extends HLTwoDistances.Code e P s r where
  next : ∀ n, P (n+1)=P n+s → P (n+1+1)=P (n+1)+r

private theorem Isolated.two_step (c : Isolated e P s r) (n : ℕ) :
    P n+r+s ≤ P (n+1+1) := by
  have h := c.step (n+1)
  have := c.lt
  rcases c.step n with b|b
  · have := c.next n b
    omega
  omega

private theorem Isolated.inside (c : Isolated e P s r) {n : ℕ}
    (h : date e (P n)=P n+n) (i : ℕ) (a : P n < i) (b : i ≤ P (n+1)) :
    date e i=i+(n+1) := by
  induction i,a using Nat.le_induction with
  | base => rw [date,c.two,h]; omega
  | succ i a ih =>
    rw [date,c.one n i a b,ih (by omega)]
    omega

theorem Isolated.date_two (c : Isolated e P s r) (n : ℕ) :
    date e (P n)=P n+n := by
  induction n with
  | zero => rw [c.zero,date,zero_add]
  | succ n ih => exact c.inside ih _ (c.inc (Nat.lt_succ_self n)) le_rfl

theorem Isolated.density (c : Isolated e P s r) : Density e r := by
  have le (n : ℕ) : P n ≤ r*n := by
    induction n with
    | zero => simp [c.zero]
    | succ n ih =>
      rw [Nat.mul_succ]
      have := c.lt
      have := c.step n
      omega
  refine ⟨0,fun i => ?_⟩
  obtain ⟨n,p,q⟩ := c.cover i
  rcases p.eq_or_lt with h|h
  · subst i
    rw [c.date_two]
    nlinarith only [le n]
  rw [c.inside (c.date_two n) _ h q.le]
  nlinarith only [q,le (n+1)]

theorem Isolated.active (c : Isolated e P s r) : r ≤ 2*radius e := by
  have ge (n : ℕ) : r*n ≤ P (2*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,Nat.mul_succ,show 2*n+2=2*n+1+1 by omega]
      have := c.two_step (2*n)
      omega
  obtain ⟨C,b⟩ := density_radius c.density
  have v := b (P (2*(C+1)))
  rw [c.date_two] at v
  by_contra! bad
  have h : (2*radius e+1)*(C+1) ≤ r*(C+1) :=
    Nat.mul_le_mul_right (C+1) bad
  nlinarith only [ge (C+1),v,h]

theorem Isolated.either (c : Isolated e P s r) (i : ℕ) :
    date e (i+r)=date e i+r+1 ∨ date e (i+(r+s))=date e i+(r+s)+2 := by
  obtain ⟨n,p,q⟩ := c.cover i
  rcases p.eq_or_lt with h|h
  · subst i
    rcases c.step n with b|b
    · right
      have a := c.next n b
      rw [show P n+(r+s)=P (n+1+1) by omega,c.date_two,c.date_two]
      omega
    left
    rw [← b,c.date_two,c.date_two,b]
    omega
  have v := c.inside (c.date_two n) i h q.le
  have h1 := c.step n
  have h2 := c.two_step (n+1)
  have := c.lt
  by_cases t : i+r ≤ P (n+1+1)
  · left
    have := c.inside (c.date_two (n+1)) (i+r) (by omega) t
    omega
  right
  have := c.inside (c.date_two (n+1+1)) (i+(r+s)) (by omega) (by omega)
  omega

theorem Isolated.strict (c : Isolated e P s r) (i : ℕ) :
    e i < e (i+(r+s)) + e (i+r) := by
  have := c.binary (i+(r+s))
  have := c.binary (i+r)
  obtain ⟨n,p,q⟩ := c.cover i
  rcases p.eq_or_lt with a|a
  · subst i
    rw [c.two]
    rcases c.step n with h|h
    · have := c.next n h
      rw [show P n+(r+s)=P (n+1+1) by omega,c.two]
      omega
    rw [← h,c.two]
    omega
  have := c.one n i a q
  omega

def plus (s r : ℕ) : Terms := [(r+s,1),(r,2^(s+1))]
def minus (s r : ℕ) : Terms := [(0,2^(r+s+2))]
def out (e : Seq) (s r i : ℕ) :=
  date e (i+(r+s))+date e (i+r)-(date e i+r+1)

theorem Isolated.mono (c : Isolated e P s r) : StrictMono (out e s r) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := c.strict i
  have := c.either i
  unfold out
  rw [show i+1+(r+s)=i+(r+s)+1 by omega,show i+1+r=i+r+1 by omega,date,date,date]
  omega

theorem Isolated.powers (c : Isolated e P s r) (i : ℕ) :
    dot (plus s r) (power e) i = dot (minus s r) (power e) i + 1*2^(out e s r i) := by
  simp only [plus,minus,power,dot,one_mul,add_zero]
  rw [← pow_add,← pow_add]
  unfold out
  rcases c.either i with h|h
  · rw [show date e (i+(r+s))+date e (i+r)-(date e i+r+1)=date e (i+(r+s)) by omega,
      show s+1+date e (i+r)=r+s+2+date e i by omega,add_comm]
  rw [show date e (i+(r+s))+date e (i+r)-(date e i+r+1)=s+1+date e (i+r) by omega,
    show date e (i+(r+s))=r+s+2+date e i by omega]

theorem Isolated.slope (c : Isolated e P s r) :
    leading (minus s r) < leading (plus s r) := by
  have a : 2 ≤ r := by have := c.pos; have := c.lt; omega
  have aux (j : ℕ) (a : 2 ≤ j) : 2^(j+1) < 3^j := by
    induction j,a using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ (2:ℕ),pow_succ (3:ℕ)]; omega
  have h := aux r a
  simp only [plus,minus,leading,pow_zero,one_mul,mul_one,add_zero]
  have t := Nat.mul_lt_mul_of_pos_left h (show 0 < (2:ℕ)^(s+1) by positivity)
  rw [← pow_add,show s+1+(r+1)=r+s+2 by omega] at t
  exact t.trans_le (Nat.le_add_left _ _)

theorem Isolated.schedule (c : Isolated e P s r) (hx : Marks x e) :
    Schedule x e (plus s r) (minus s r) (r+s) 1 (out e s r) := by
  refine ⟨hx,?_,?_,c.slope,by decide,c.mono,c.powers,?_⟩
  · simp [Fits,plus]
  · simp [Fits,minus]
  · simp [Nat.ModEq,Nat.mod_one]

def Param (s r : ℕ) (z : ℝ) : Prop := 1 < z ∧ z^r/2 + z^(r+s)/4 = 1

theorem Isolated.param (c : Isolated e P s r) : ∃ z, Param s r z := by
  let f (z : ℝ) := z^r/2 + z^(r+s)/4
  have a : f 1 < 1 := by norm_num [f]
  have b : 1 < f 2 := by
    have h : 2 ≤ r := by have := c.pos; have := c.lt; omega
    have q := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
    have t : (0:ℝ) < 2^(r+s) := by positivity
    unfold f
    linarith
  obtain ⟨z,h,eq⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 2)
    (show ContinuousOn f (Set.Icc 1 2) by unfold f; fun_prop)
    (show (1:ℝ) ∈ Set.Ioo (f 1) (f 2) from ⟨a,b⟩)
  exact ⟨z,h.1,eq⟩

theorem Param.root {z : ℝ} (a : Param s r z) :
    HLScopeField.eval (2*z) (plus s r)=HLScopeField.eval (2*z) (minus s r) := by
  simp only [plus,minus,HLScopeField.eval,pow_zero,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    one_mul,mul_one,add_zero,mul_pow]
  rw [show s+1=1+s by omega,pow_add (2:ℝ) 1 s,pow_add (2:ℝ) (r+s) 2,
    pow_add (2:ℝ) r s]
  linear_combination 4*(2:ℝ)^r*2^s*a.2

noncomputable def key (s r : ℕ) : Test where
  holds := fun e => ∃ z, Param s r z ∧ Light (2*z) e
  tail := by
    rintro e ⟨z,a,t⟩ i
    exact ⟨z,a,(spectral (2*z)).tail t i⟩
  signed := by
    rintro x e p q d D w u ⟨z,a,t⟩
    exact ⟨z,a,HLScopeRange.transfer u t⟩

noncomputable def table (k : ℕ) : List Test :=
  (List.range (2*k+1)).flatMap (fun r => (List.range r).map (fun s => key s r))

theorem Isolated.mem (c : Isolated e P s r) : key s r ∈ table (radius e) := by
  exact List.mem_flatMap.mpr ⟨r,List.mem_range.mpr (Nat.lt_succ_of_le c.active),
    List.mem_map.mpr ⟨s,List.mem_range.mpr c.lt,rfl⟩⟩

theorem table_stable (k : ℕ) : Stable (table k) := by
  intro t ht
  obtain ⟨r,_,h⟩ := List.mem_flatMap.mp ht
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
  rintro e ⟨z,a,u⟩ j
  have p : 0 < z := lt_trans zero_lt_one a.1
  exact ⟨z,a,spectral_prefix (by positivity : 2*z≠0) u j⟩

private theorem between {z : ℝ} {Z : ℕ → ℝ}
    (v : ∀ i, e i = 1 → Z (i+1)-1=z*(Z i-1)) {i j : ℕ} (le : i ≤ j)
    (ones : ∀ k, i ≤ k → k < j → e k = 1) :
    Z j-1=z^(j-i)*(Z i-1) := by
  induction j,le using Nat.le_induction with
  | base => simp
  | succ j le ih =>
    rw [v j (ones j le (by omega)),ih (fun k h g => ones k h (by omega)),
      show j+1-i=j-i+1 by omega,pow_succ',mul_assoc]

theorem Isolated.compress (c : Isolated e P s r) {z : ℝ} (a : Param s r z)
    (l : Light (2*z) e) :
    ∃ V : ℕ → ℝ, (Set.range V).Finite ∧
      ∀ n g, P (n+1)=P n+g → V (n+1)=z^g/2*(V n-1) := by
  obtain ⟨_,U,fin,step⟩ := l
  have p : 0 < z := lt_trans zero_lt_one a.1
  let Z (i : ℕ) := 2*(1-1/z)*U i-1
  have one (i : ℕ) (h : e i=1) : Z (i+1)-1=z*(Z i-1) := by
    have t := step i
    rw [h,pow_one] at t
    unfold Z
    field_simp
    linear_combination (1-z)*t
  have two (n : ℕ) : 2*Z (P n+1)=z*(Z (P n)-1) := by
    have t := step (P n)
    rw [c.two] at t
    unfold Z
    field_simp
    linear_combination (1-z)*t
  refine ⟨fun n => Z (P n+1),?_,fun n g h => ?_⟩
  · apply (fin.image (fun t => 2*(1-1/z)*t-1)).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨_,⟨P n+1,rfl⟩,rfl⟩
  have b : P n+1 ≤ P (n+1) := c.inc (Nat.lt_succ_self n)
  have t := between one b (fun k h g => c.one n k h g)
  have q := two (n+1)
  rw [t,← mul_assoc,← pow_succ',show P (n+1)-(P n+1)+1=g by omega] at q
  linarith

def J (P : Seq) (r : ℕ) : Seq
  | 0 => 0
  | n+1 => let i := J P r n
           if P (i+1)=P i+r then i+1 else i+2

def Long (P : Seq) (r n : ℕ) := P (J P r n+1)=P (J P r n)+r

theorem Isolated.short (c : Isolated e P s r) (n : ℕ) (h : ¬ Long P r n) :
    P (J P r n+1)=P (J P r n)+s ∧
      P (J P r n+1+1)=P (J P r n+1)+r := by
  have t := (c.step (J P r n)).resolve_right h
  exact ⟨t,c.next _ t⟩

theorem Isolated.choices (c : Isolated e P s r) (l : (key s r).holds e) :
    ∃ i j : ℕ, i < j ∧ ∀ n, Long P r (i+n) ↔ Long P r (j+n) := by
  obtain ⟨z,a,u⟩ := l
  obtain ⟨V,f,t⟩ := c.compress a u
  have p : 0 < z := lt_trans zero_lt_one a.1
  have ne : (z^r/2)^2 ≠ z^(r+s)/4 := by
    have q := mul_lt_mul_of_pos_left (pow_lt_pow_right₀ a.1 c.lt)
      (show 0 < z^r by positivity)
    rw [pow_add]
    exact ne_of_gt (by nlinarith only [q])
  have fin : (Set.range (fun i => V (J P r i))).Finite := by
    apply f.subset
    rintro _ ⟨i,rfl⟩
    exact ⟨J P r i,rfl⟩
  apply HLScopeDecoder.decode (by positivity) (by positivity) a.2 ne fin
  intro i
  by_cases b : Long P r i
  · refine Or.inl ⟨b,?_⟩
    unfold Long at b
    simpa only [J,ite_eq_left b] using (t (J P r i) r b)
  refine Or.inr ⟨b,?_⟩
  obtain ⟨g,h⟩ := c.short i b
  unfold Long at b
  simp only [J,ite_eq_right b]
  rw [show J P r i+2=J P r i+1+1 by omega,t _ r h,t _ s g,pow_add]
  have q := a.2
  rw [pow_add] at q
  linear_combination -q

theorem J_inc (P : Seq) (r : ℕ) : StrictMono (J P r) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [J]
  split <;> omega

private theorem Isolated.repeat_pulses (c : Isolated e P s r) {i j : ℕ}
    (pat : ∀ k, Long P r (i+k) ↔ Long P r (j+k)) (n : ℕ) :
    P (J P r i+n)+P (J P r j)=P (J P r j+n)+P (J P r i) := by
  induction n using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
    have suf (k : ℕ) : Long P r (i+1+k) ↔ Long P r (j+1+k) := by
      rw [show i+1+k=i+(k+1) by omega,show j+1+k=j+(k+1) by omega]
      exact pat (k+1)
    cases n with
    | zero => exact Nat.add_comm _ _
    | succ n =>
      by_cases a : Long P r i
      · have b : Long P r j := (pat 0).mp a
        have v := ih n (by omega) suf
        unfold Long at a b
        simp only [J,ite_eq_left a,ite_eq_left b] at v
        rw [show J P r i+(n+1)=J P r i+1+n by omega,
          show J P r j+(n+1)=J P r j+1+n by omega]
        omega
      have b : ¬Long P r j := fun h => a ((pat 0).mpr h)
      obtain ⟨t,u⟩ := c.short i a
      obtain ⟨v,w⟩ := c.short j b
      cases n with
      | zero => simp only [Nat.zero_add]; omega
      | succ n =>
        have y := ih n (by omega) suf
        unfold Long at a b
        simp only [J,ite_eq_right a,ite_eq_right b] at y
        rw [show J P r i+(n+1+1)=J P r i+2+n by omega,
          show J P r j+(n+1+1)=J P r j+2+n by omega]
        rw [show J P r i+1+1=J P r i+2 by omega] at u
        rw [show J P r j+1+1=J P r j+2 by omega] at w
        omega

theorem Isolated.heavy (c : Isolated e P s r) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) : ¬ (key s r).holds e := by
  intro l
  obtain ⟨a,b,t,v⟩ := c.choices l
  let i := J P r a
  let j := J P r b
  have lt : i < j := J_inc P r t
  have h (n : ℕ) : P (i+n)+P j=P (j+n)+P i := c.repeat_pulses v n
  apply (c.inc lt).ne
  apply HLScopeLift.distinct hx u
  intro n
  obtain ⟨k,p,q⟩ := c.cover (P i+n)
  have ge : i ≤ k := by
    by_contra! z
    have := c.inc.monotone (show k+1 ≤ i by omega)
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ge
  have h0 := h m
  have h1 := h (m+1)
  rw [← Nat.add_assoc i m 1,← Nat.add_assoc j m 1] at h1
  by_cases z : P i+n=P (i+m)
  · rw [z,show P j+n=P (j+m) by omega,c.two,c.two]
  rw [c.one (i+m) (P i+n) (by omega) q,c.one (j+m) (P j+n) (by omega) (by omega)]

variable {L : List Test} {y f : Seq} {a b : ℕ}

theorem no_full_code (h : Full L table e) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) (c : Isolated e P s r) : False := by
  have v := c.schedule hx
  have g := v.admissible (HLScopeCommon.pos_shift hx 0) u
  have back := h.2 g.output (g.unbounded u) (output_bounded v c.bounded)
    (drift_signed v c.bounded).same.symm (keep_signed _ v) (keep_signed _ v)
  obtain ⟨z,a⟩ := c.param
  exact c.heavy hx u (back _ c.mem ⟨z,a,HLScopeField.entry v c.bounded a.root⟩)

theorem no_tail (h : Compared (adaptive L table :: L) x e) (i : ℕ)
    (c : Isolated (fun n => e (i+n)) P s r) : False := by
  have z := force h (shift_back c.bounded)
  exact no_full_code ((adaptive L table).tail z i) (HLScopeCommon.shift h.marks i)
    (HLScopeCommon.unb_shift h.marks h.escapes i) c

def boundedTest : Test where
  holds := Bounded
  tail := by
    rintro e ⟨B,h⟩ i
    exact ⟨B,fun n => h (i+n)⟩
  signed := fun s h => output_bounded s h

noncomputable def extra (L : List Test) : List Test :=
  HLScopePadic.packetTest :: boundedTest :: L

noncomputable def suite (L : List Test) : List Test :=
  adaptive (extra L) table :: extra L

theorem suite_stable (st : Stable L) : Stable (suite L) := by
  apply adaptive_stable _ table_stable
  apply HLScopeStable.stable_cons
  intro t h
  rcases List.mem_cons.mp h with rfl|u
  · exact fun b j => bounded_cons b j
  exact st _ u

theorem no_reached_tail (h : Compared (suite L) x e) (hy : Marks y f)
    (t : Reach (suite L) x e (y 0) a b) (i : ℕ)
    (c : Isolated (fun n => f (i+n)) P s r) : False := by
  have k := t.seen.of_odd hy
  have back := (h.compare hy t.unb k).1
  have bx : Bounded e := back boundedTest (by simp [tests,suite,extra]) (shift_back c.bounded)
  have full : Full (extra L) table f :=
    k (adaptive (extra L) table) (by simp [tests,suite]) (force h bx)
  exact no_full_code ((adaptive (extra L) table).tail full i) (HLScopeCommon.shift hy i)
    (HLScopeCommon.unb_shift hy t.unb i) c

structure Remaining (L : List Test) (x e : Seq) : Prop where
  prior : HLTwoDistances.Remaining (suite L) x e
  spacing : ∀ i P d s r, ¬ HLScopeSpacing.Code (fun n => e (i+n)) P d s r
  isolated : ∀ i P s r, ¬ Isolated (fun n => e (i+n)) P s r

theorem reduce (L : List Test) {m : ℕ} (hp : 0 < m) (hu : HasUnboundedOrbit m) :
    ∃ x e, Remaining L x e := by
  obtain ⟨x,e,h⟩ := HLTwoDistances.reduce (suite L) hp hu
  have mem : HLScopePadic.packetTest ∈ tests (suite L) := by simp [tests,suite,extra]
  exact ⟨x,e,h,fun i _ _ _ _ c => HLScopeSpacing.no_tail h.prior.first.compared mem i c,
    fun i _ _ _ c => no_tail h.prior.first.compared i c⟩

theorem noDivergentOrbit_iff (L : List Test) :
    NoDivergentOrbit ↔ ¬ ∃ x e, Remaining L x e := by
  constructor
  · rintro h ⟨x,e,r⟩
    exact (HLTwoDistances.noDivergentOrbit_iff (suite L)).mp h ⟨x,e,r.prior⟩
  intro h n hp
  by_contra bad
  exact h (reduce L hp ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr bad))

#print axioms Isolated.heavy
#print axioms no_tail
#print axioms suite_stable
#print axioms no_reached_tail
#print axioms reduce
#print axioms noDivergentOrbit_iff
#print axioms table_stable
#print axioms Isolated.compress
#print axioms Isolated.choices
#print axioms Isolated.active
#print axioms Isolated.schedule
#print axioms Isolated.param
#print axioms Param.root

end CollatzConjecture.HLScopeMali
