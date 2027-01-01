import Collatz.Ledger.HLScopeCommonHighLow

/-!
# Extending the common price by independent gap predicates

An additional light class can be chosen freely, as can both prices.
The class must be closed by shifts and reversed spans and omit every
escaping binary gap stream. The price ratio must exceed 33/32.
-/

namespace CollatzConjecture.HLScopePolicy

open HLScopeFilter HLScopeLift HLScopeLagScore
open HLScopeCommon (shift score_shift pos_shift unb_shift visitorDate vp vq visitor visitor_lift)

structure Policy where
  extra : (ℕ → ℕ) → Prop
  lo : ℕ
  hi : ℕ
  pos : 0 < lo
  margin : 33*lo < 32*hi
  shift : ∀ {e : ℕ → ℕ}, extra e → ∀ i : ℕ, extra (fun n => e (i+n))
  reversed : ∀ {e f : ℕ → ℕ} (r h : ℕ), extra e →
    (∀ i, f i + e (i+r) = e i + e (i+r+h)) → extra f
  binary : ∀ {x e : ℕ → ℕ}, Marks x e → HasUnboundedOrbit (x 0) →
    (∀ i, e i ≤ 2) → ¬ extra e

def CheapGap (P : Policy) (e : ℕ → ℕ) : Prop := Lift e ∨ P.extra e
def Light (P : Policy) (m : ℕ) : Prop := ∃ x e, x 0 = m ∧ Marks x e ∧ CheapGap P e
def Heavy (P : Policy) (m : ℕ) : Prop := ¬ Light P m

open Classical in
noncomputable def weight (P : Policy) (m : ℕ) : ℕ := if Light P m then P.lo else P.hi

theorem bounds (P : Policy) (x : ℕ) : (P.lo : ℝ) ≤ weight P x ∧ (weight P x : ℝ) ≤ P.hi := by
  have t := P.margin
  have q : (P.lo : ℝ) ≤ P.hi := by exact_mod_cast (by omega : P.lo ≤ P.hi)
  unfold weight
  split <;> exact ⟨by first | exact q | rfl,by first | exact q | rfl⟩

theorem real_light {P : Policy} {m : ℕ} (h : Light P m) : (weight P m : ℝ) = P.lo := by
  simp only [weight,ite_eq_left h]

theorem real_heavy {P : Policy} {m : ℕ} (h : Heavy P m) : (weight P m : ℝ) = P.hi := by
  simp only [weight,ite_eq_right h]

theorem compare {P : Policy} {m y : ℕ} (f : Light P m → Light P y) :
    (weight P y : ℝ) ≤ weight P m := by
  by_cases h : Light P m
  · rw [real_light h,real_light (f h)]
  · rw [real_heavy h]
    exact (bounds P y).2

variable {x e y f : ℕ → ℕ}

private theorem odd (h : Marks x e) (i : ℕ) : ¬ Even (x i) := by
  have v := h.step i
  have m := h.pos i
  obtain ⟨n,t⟩ := Nat.exists_eq_succ_of_ne_zero (show e i ≠ 0 by omega)
  rw [t,pow_succ',mul_assoc] at v
  rw [Nat.even_iff]
  omega

private theorem gap_le (h : Marks x e) (k : Marks y f) (i : ℕ) (eq : x i = y i) : e i ≤ f i := by
  by_contra! bad
  have a : 2^(f i+1) ∣ 2^(f i)*y (i+1) := by
    rw [k.step,← eq,← h.step]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ bad) _
  rw [pow_succ] at a
  have b := (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < (2:ℕ)^(f i)) a)
  exact odd k (i+1) (even_iff_two_dvd.mpr b)

theorem gap_of_light {P : Policy} (h : Marks x e) (l : Light P (x 0)) : CheapGap P e := by
  obtain ⟨y,f,eq,k,t⟩ := l
  have v (i : ℕ) : x i = y i := by
    induction i with
    | zero => exact eq.symm
    | succ i ih =>
      have same := le_antisymm (gap_le h k i ih) (gap_le k h i ih.symm)
      apply Nat.mul_left_cancel (show 0 < (2:ℕ)^(e i) by positivity)
      rw [h.step,same,k.step,ih]
  have g : e=f := funext fun i =>
    le_antisymm (gap_le h k i (v i)) (gap_le k h i (v i).symm)
  rwa [g]

theorem extra_light (P : Policy) (h : Marks x e) (q : P.extra e) : Light P (x 0) :=
  ⟨x,e,rfl,h,Or.inr q⟩

theorem highLow_heavy (P : Policy) (h : Marks x e) (u : HasUnboundedOrbit (x 0))
    (q : HighLow e) : Heavy P (x 0) :=
  fun l => (gap_of_light h l).elim (HLScopeLift.highLow_heavy h u q)
    (P.binary h u (fun i => (q i).1))

theorem packet_heavy (P : Policy) (h : Marks x e) (u : HasUnboundedOrbit (x 0))
    (q : Packet e) : Heavy P (x 0) := by
  intro l
  apply (gap_of_light h l).elim (HLScopeLift.packet_heavy h u q) (P.binary h u ?_)
  intro i
  have := q (i/2)
  have := h.pos (2*(i/2))
  have := h.pos (2*(i/2)+1)
  rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with a|a <;> nth_rw 1 [a] <;> omega

theorem light_shift {P : Policy} (h : Marks x e) (i : ℕ) (l : Light P (x 0)) : Light P (x i) := by
  refine ⟨_,_,rfl,shift h i,?_⟩
  rcases gap_of_light h l with ⟨c,B,b,r⟩|q
  · exact Or.inl ⟨fun n => c (i+n),B,fun n => b (i+n),fun n => r (i+n)⟩
  · exact Or.inr (P.shift q i)

structure Least (P : Policy) (m : ℕ) : Prop where
  pos : 0 < m
  escapes : HasUnboundedOrbit m
  minimal : ∀ z, 0 < z → HasUnboundedOrbit z →
    (weight P m : ℝ) * shortcutLimitScore m ≤ (weight P z : ℝ) * shortcutLimitScore z

variable {m z : ℕ}

theorem exists_least (P : Policy) {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) :
    ∃ m, Least P m := by
  obtain ⟨m,hp,he,h⟩ := HLScopeScore.exists_weighted (fun x => (weight P x : ℝ))
    (fun x => le_trans (show (1:ℝ) ≤ P.lo by exact_mod_cast P.pos) (bounds P x).1) hn hu
  exact ⟨m,hp,he,h⟩

variable {P : Policy}

theorem Least.score_pos (hm : Least P m) : 0 < shortcutLimitScore m :=
  HLScopeWeighted.positive hm.pos hm.escapes

theorem Least.odd (hm : Least P m) : Odd m := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have ht : Heavy P m := by
    rintro ⟨x,e,rfl,h,_⟩
    exact odd h 0 he
  have hy : 0 < shortcutStep m := by
    rw [shortcutStep,ite_eq_left he]
    rw [Nat.even_iff] at he
    have := hm.pos
    omega
  have hit : shortcutStep^[0] (shortcutStep m) = shortcutStep^[1] m := rfl
  have hu : HasUnboundedOrbit (shortcutStep m) := by
    apply (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr
    intro hb
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp hm.escapes
      ((hasBoundedOrbit_iff_of_commonShortcutEndpoint hit).mp hb)
  have c := (hm.minimal _ hy hu).trans
    (mul_le_mul_of_nonneg_right (bounds P _).2 (HLScopeWeighted.positive hy hu).le)
  rw [real_heavy ht] at c
  have hi : 0 < (P.hi : ℝ) := by
    have := P.margin
    exact_mod_cast (by omega : 0 < P.hi)
  have d := le_of_mul_le_mul_left c hi
  have eq := shortcutLimitScore_iterate_eq_gain_mul hm.pos hm.escapes 1
  simp only [shortcutOddCount,he,ite_true,Function.iterate_one,pow_one] at eq
  linarith [hm.score_pos]

theorem Least.monotone (hm : Least P m) (hp : 0 < z) (hu : HasUnboundedOrbit z)
    (pr : Light P m → Light P z) : shortcutLimitScore m ≤ shortcutLimitScore z := by
  have h := (hm.minimal z hp hu).trans
    (mul_le_mul_of_nonneg_right (compare pr) (HLScopeWeighted.positive hp hu).le)
  exact le_of_mul_le_mul_left h (lt_of_lt_of_le (by exact_mod_cast P.pos) (bounds P m).1)

theorem Least.pay_heavy (hm : Least P m) (ht : Heavy P m) (hp : 0 < z) (hu : HasUnboundedOrbit z)
    (cheap : shortcutLimitScore z < shortcutLimitScore m) : False :=
  (not_lt_of_ge (hm.monotone hp hu (fun l => False.elim (ht l)))) cheap

theorem Least.pay_light (hm : Least P m) (ht : Heavy P m) (hg : Light P z)
    (hp : 0 < z) (hu : HasUnboundedOrbit z)
    (cheap : (P.lo : ℝ) * shortcutLimitScore z < (P.hi : ℝ) * shortcutLimitScore m) : False := by
  have h := hm.minimal z hp hu
  rw [real_heavy ht,real_light hg] at h
  exact (not_lt_of_ge h) cheap

theorem Least.critical_date (hm : Least P (x 0)) (h : Marks x e) (i : ℕ) :
    2^date e i ≤ 3^i := by
  have v := hm.monotone (pos_shift h i) (unb_shift h hm.escapes i) (light_shift h i)
  rw [score_shift h hm.escapes i] at v
  have g' := le_of_mul_le_mul_right ((one_mul _).trans_le v) hm.score_pos
  rw [le_div_iff₀ (by positivity),one_mul] at g'
  exact_mod_cast g'

variable {p q : Terms} {d D : ℕ} {w : ℕ → ℕ}

theorem Least.obstruction (hm : Least P (x 0)) (s : Schedule x e p q d D w)
    (a : CheapGap P e → CheapGap P (fun i => w (i+1) - w i)) :
    leading q + D*2^(w 0) ≤ leading p := by
  let y := value x e p q D w
  let f := fun i => w (i+1) - w i
  have adm := s.admissible hm.pos hm.escapes
  have hy : Marks y f := adm.output
  have cheap : Light P (x 0) → Light P (y 0) := fun l =>
    ⟨y,f,rfl,hy,a (gap_of_light s.marks l)⟩
  have hh := hm.monotone (pos_shift hy 0) (adm.unbounded hm.escapes) cheap
  have hs := s.score hm.pos hm.escapes
  have ss : ((leading q:ℝ) + (D:ℝ)*2^(w 0)) * shortcutLimitScore (x 0) ≤
      (leading p:ℝ) * shortcutLimitScore (x 0) := by
    rw [hs,add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity))
  exact_mod_cast le_of_mul_le_mul_right ss hm.score_pos

variable {h r a b : ℕ}

theorem gap_reversed (hx : Marks x e) (st : Spans e h r a b) (l : CheapGap P e) :
    CheapGap P (fun i => outDate e h r b (i+1) - outDate e h r b i) := by
  rcases l with l|l
  · exact Or.inl (HLScopeCommon.lift_reversed hx st l)
  refine Or.inr (P.reversed r h l (fun i => ?_))
  have inc := st.inc hx (Nat.lt_succ_self i)
  have le := hx.inc.monotone (Nat.le_add_right (i+r) h)
  have le' := hx.inc.monotone (Nat.le_add_right (i+1+r) h)
  unfold outDate at inc ⊢
  rw [show i+1+r=i+r+1 by omega,show i+r+1+h=i+r+h+1 by omega,
    date, date, date] at inc ⊢
  rw [show i+1+r=i+r+1 by omega,show i+r+1+h=i+r+h+1 by omega,
    date, date] at le'
  omega

theorem no_reversed_spans (hm : Least P (x 0)) (hx : Marks x e)
    (ha : 3^h < 2^a) (hb : 3^r < 2^b) : ¬ Spans e h r a b := by
  intro st
  have le := hm.critical_date hx r
  have ht : date e (r+h) = date e r+a := by
    have hu := (st 0).1
    simp only [zero_add,date] at hu
    rcases hu with j|k
    · exact j
    · rw [k] at le
      omega
  have h0 : outDate e h r b 0 = a+b := by
    unfold outDate
    simp only [zero_add,date]
    omega
  have z := hm.obstruction (st.schedule hx hb) (gap_reversed hx st)
  rw [h0] at z
  simp only [positiveTerms,negativeTerms,leading,pow_zero,mul_one,one_mul,Nat.add_zero] at z
  rw [pow_add (3:ℕ) r h, Nat.mul_comm (3^r)] at z
  have lt := Nat.mul_lt_mul_of_pos_right ha (show 0 < (3:ℕ)^r by positivity)
  omega

theorem packets_heavy (P : Policy) {v b : ℕ → ℕ} (u : HasUnboundedOrbit m)
    (p : SignedPulseRestart.Packets m v b) : Heavy P m := by
  have big (i : ℕ) : 3 ≤ v i := by
    induction i with
    | zero => have := p.1; omega
    | succ i ih => have := p.2 i; omega
  let x (i : ℕ) := if i%2=0 then 2*v (i/2)-5 else
    (3*v (i/2)-7)/(1+b (i/2))
  let e (i : ℕ) := if i%2=0 then 1+b (i/2) else 2-b (i/2)
  have x0 : x 0=m := by
    have := p.1
    simp only [x,Nat.zero_mod,ite_true,Nat.zero_div]
    omega
  have even (i : ℕ) : x (2*i) = 2*v i-5 ∧ e (2*i) = 1+b i := by
    simp [x,e,show 2*i/2=i by omega]
  have odd' (i : ℕ) : x (2*i+1) = (3*v i-7)/(1+b i) ∧ e (2*i+1) = 2-b i := by
    simp [x,e,show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega]
  have is : Packet e := by
    intro i
    rw [(even i).2,(odd' i).2]
    have := p.2 i
    omega
  have hx : Marks x e := by
    constructor
    · intro i
      have := p.2 (i/2)
      unfold e
      split <;> omega
    intro i
    rcases Nat.even_or_odd i with ⟨n,h⟩|⟨n,h⟩
    · rw [show i=2*n by omega,(even n).2,(even n).1,(odd' n).1]
      have := big n
      have := p.2 n
      rcases (show b n=0 ∨ b n=1 by omega) with z|z <;> rw [z] <;> norm_num <;> omega
    · rw [show i=2*n+1 by omega,(odd' n).2,(odd' n).1,
        show 2*n+1+1=2*(n+1) by omega,(even (n+1)).1]
      have := big n
      have := p.2 n
      rcases (show b n=0 ∨ b n=1 by omega) with z|z <;> rw [z] <;> norm_num <;> omega
  rw [← x0] at u ⊢
  exact packet_heavy P hx u is

theorem opening_highLow (hm : Least P (x 0)) (hx : Marks x e) (g : HighLow e) :
    e 0=1 ∧ e 1=2 ∧ e 2=1 := by
  have b : date e 1 < 2 := by
    by_contra! bad
    have v := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) bad).trans
      (hm.critical_date hx 1)
    norm_num at v
  have a : date e 3 < 5 := by
    by_contra! bad
    have v := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) bad).trans
      (hm.critical_date hx 3)
    norm_num at v
  change 0 + e 0 < 2 at b
  change 0 + e 0 + e 1 + e 2 < 5 at a
  have := hx.pos 0
  have := hx.pos 2
  have u := g 0
  norm_num at u
  omega

theorem no_highLow (hm : Least P (x 0)) (hx : Marks x e) : ¬ HighLow e := by
  intro g
  obtain ⟨a,b,c⟩ := opening_highLow hm hx g
  have d0 : visitorDate e 0 = 3 := by
    change 0 + 3 + (2-e 1) = 3
    rw [b]
  have d1 : visitorDate e 1 = 5 := by
    change 0+e 0+3+(2-e 2) = 5
    rw [a,c]
  let y := value x e vp vq 1 (visitorDate e)
  let f (i : ℕ) := visitorDate e (i+1) - visitorDate e i
  have s := visitor hx g
  have adm := s.admissible hm.pos hm.escapes
  have hy : Marks y f := adm.output
  have uy : HasUnboundedOrbit (y 0) := adm.unbounded hm.escapes
  have ly : Light P (y 0) := ⟨y,f,rfl,hy,Or.inl (visitor_lift hx g)⟩
  apply hm.pay_light (highLow_heavy P hx hm.escapes g) (light_shift hy 1 ly)
    (pos_shift hy 1) (unb_shift hy uy 1)
  have d : date f 1=2 := by
    change 0+(visitorDate e 1-visitorDate e 0)=2
    rw [d1,d0]
  rw [score_shift hy uy 1,d]
  have u := s.score hm.pos hm.escapes
  rw [d0] at u
  change (20:ℝ) * shortcutLimitScore (x 0) =
    9 * shortcutLimitScore (x 0) + ((1:ℝ)*2^3) * shortcutLimitScore (y 0) at u
  have mar : 33*(P.lo:ℝ) < 32*(P.hi:ℝ) := by exact_mod_cast P.margin
  have v := mul_lt_mul_of_pos_right mar hm.score_pos
  have eq := congrArg (fun t : ℝ => (P.lo:ℝ)*t) u
  linarith only [eq,v]

#print axioms exists_least
#print axioms Least.odd
#print axioms packets_heavy
#print axioms extra_light
#print axioms Least.pay_heavy
#print axioms Least.pay_light
#print axioms Least.critical_date
#print axioms Least.obstruction
#print axioms no_reversed_spans
#print axioms no_highLow

end CollatzConjecture.HLScopePolicy
