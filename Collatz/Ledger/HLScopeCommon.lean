import Collatz.Ledger.HLScopeLift
import Collatz.Ledger.HLScopeWeighted
import Collatz.Ledger.SignedPulseRestart

/-!
# Common price for signed restarts, low-high visitors and reversed spans
-/

namespace CollatzConjecture.HLScopeCommon

open HLScopeFilter HLScopeLift HLScopeLagScore

def Light (m : ℕ) : Prop := ∃ x e, x 0 = m ∧ Marks x e ∧ Lift e
def Heavy (m : ℕ) : Prop := ¬ Light m

open Classical in
noncomputable def weight (m : ℕ) : ℕ := if Light m then 27 else 28

theorem bounds (x : ℕ) : 27 ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ 28 := by
  unfold weight
  split <;> norm_num

theorem real_light {m : ℕ} (h : Light m) : (weight m : ℝ) = 27 := by
  simp only [weight,ite_eq_left h,Nat.cast_ofNat]

theorem real_heavy {m : ℕ} (h : Heavy m) : (weight m : ℝ) = 28 := by
  simp only [weight,ite_eq_right h,Nat.cast_ofNat]

theorem compare {m y : ℕ} (f : Light m → Light y) : (weight y : ℝ) ≤ weight m := by
  by_cases h : Light m
  · rw [real_light h,real_light (f h)]
  · rw [real_heavy h]
    exact (bounds y).2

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

theorem lift_of_light (h : Marks x e) (l : Light (x 0)) : Lift e := by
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

theorem highLow_heavy (h : Marks x e) (u : HasUnboundedOrbit (x 0))
    (q : HighLow e) : Heavy (x 0) :=
  fun l => HLScopeLift.highLow_heavy h u q (lift_of_light h l)

theorem packet_heavy (h : Marks x e) (u : HasUnboundedOrbit (x 0))
    (q : Packet e) : Heavy (x 0) :=
  fun l => HLScopeLift.packet_heavy h u q (lift_of_light h l)

theorem shift (h : Marks x e) (i : ℕ) :
    Marks (fun n => x (i+n)) (fun n => e (i+n)) :=
  ⟨fun n => h.pos (i+n),fun n => h.step (i+n)⟩

theorem light_shift (h : Marks x e) (i : ℕ) (l : Light (x 0)) : Light (x i) := by
  obtain ⟨c,B,b,r⟩ := lift_of_light h l
  exact ⟨_,_,rfl,shift h i,(fun n => c (i+n)),B,fun n => b _,fun n => r _⟩

theorem pos_shift (h : Marks x e) (i : ℕ) : 0 < x i := by
  have := odd h i
  rw [Nat.even_iff] at this
  omega

theorem unb_shift (h : Marks x e) (u : HasUnboundedOrbit (x 0)) (i : ℕ) :
    HasUnboundedOrbit (x i) := by
  have hit : shortcutStep^[0] (x i) = shortcutStep^[date e i] (x 0) := (h.hit i).symm
  apply (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr
  intro hb
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp u
    ((hasBoundedOrbit_iff_of_commonShortcutEndpoint hit).mp hb)

theorem score_shift (h : Marks x e) (u : HasUnboundedOrbit (x 0)) (i : ℕ) :
    shortcutLimitScore (x i) = ((3:ℝ)^i / 2^date e i) * shortcutLimitScore (x 0) := by
  have v := shortcutLimitScore_iterate_eq_gain_mul (pos_shift h 0) u (date e i)
  rwa [h.hit,count_date h] at v

structure Least (m : ℕ) : Prop where
  pos : 0 < m
  escapes : HasUnboundedOrbit m
  minimal : ∀ z, 0 < z → HasUnboundedOrbit z →
    (weight m : ℝ) * shortcutLimitScore m ≤ (weight z : ℝ) * shortcutLimitScore z

variable {m z : ℕ}

theorem exists_least {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) :
    ∃ m, Least m := by
  obtain ⟨m,hp,he,h⟩ := HLScopeScore.exists_weighted (fun x => (weight x : ℝ))
    (fun x => le_trans (by norm_num : (1:ℝ) ≤ 27) (bounds x).1) hn hu
  exact ⟨m,hp,he,h⟩

theorem Least.score_pos (hm : Least m) : 0 < shortcutLimitScore m :=
  HLScopeWeighted.positive hm.pos hm.escapes

theorem Least.monotone (hm : Least m) (hp : 0 < z) (hu : HasUnboundedOrbit z)
    (pr : Light m → Light z) : shortcutLimitScore m ≤ shortcutLimitScore z := by
  have h := (hm.minimal z hp hu).trans
    (mul_le_mul_of_nonneg_right (compare pr) (HLScopeWeighted.positive hp hu).le)
  exact le_of_mul_le_mul_left h (lt_of_lt_of_le (by norm_num) (bounds m).1)

theorem Least.pay_heavy (hm : Least m) (ht : Heavy m) (hp : 0 < z) (hu : HasUnboundedOrbit z)
    (cheap : shortcutLimitScore z < shortcutLimitScore m) : False :=
  (not_lt_of_ge (hm.monotone hp hu (fun l => False.elim (ht l)))) cheap

theorem Least.pay_light (hm : Least m) (ht : Heavy m) (hg : Light z)
    (hp : 0 < z) (hu : HasUnboundedOrbit z)
    (cheap : 27 * shortcutLimitScore z < 28 * shortcutLimitScore m) : False := by
  have h := hm.minimal z hp hu
  rw [real_heavy ht,real_light hg] at h
  exact (not_lt_of_ge h) cheap

theorem Least.critical_date (hm : Least (x 0)) (h : Marks x e) (i : ℕ) :
    2^date e i ≤ 3^i := by
  have v := hm.monotone (pos_shift h i) (unb_shift h hm.escapes i) (light_shift h i)
  rw [score_shift h hm.escapes i] at v
  have g' := le_of_mul_le_mul_right ((one_mul _).trans_le v) hm.score_pos
  rw [le_div_iff₀ (by positivity),one_mul] at g'
  exact_mod_cast g'

variable {p q : Terms} {d D : ℕ} {w : ℕ → ℕ}

theorem Least.obstruction (hm : Least (x 0)) (s : Schedule x e p q d D w)
    (a : Lift e → Lift (fun i => w (i+1) - w i)) :
    leading q + D*2^(w 0) ≤ leading p := by
  let y := value x e p q D w
  let f := fun i => w (i+1) - w i
  have adm := s.admissible hm.pos hm.escapes
  have hy : Marks y f := adm.output
  have cheap : Light (x 0) → Light (y 0) := fun l =>
    ⟨y,f,rfl,hy,a (lift_of_light s.marks l)⟩
  have hh := hm.monotone (pos_shift hy 0) (adm.unbounded hm.escapes) cheap
  have hs := s.score hm.pos hm.escapes
  have ss : ((leading q:ℝ) + (D:ℝ)*2^(w 0)) * shortcutLimitScore (x 0) ≤
      (leading p:ℝ) * shortcutLimitScore (x 0) := by
    rw [hs,add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity))
  exact_mod_cast le_of_mul_le_mul_right ss hm.score_pos

variable {h r a b : ℕ}

theorem lift_reversed (hx : Marks x e) (st : Spans e h r a b) (l : Lift e) :
    Lift (fun i => outDate e h r b (i+1) - outDate e h r b i) := by
  obtain ⟨c,B,v,u⟩ := l
  refine ⟨fun i => c i + c (i+r+h) - c (i+r),3*B,fun i => ?_,fun i => ?_⟩
  · dsimp only
    have := v i
    have := v (i+r+h)
    have := v (i+r)
    omega
  · dsimp only
    have inc := st.inc hx (Nat.lt_succ_self i)
    have le := hx.inc.monotone (Nat.le_add_right (i+r) h)
    have le' := hx.inc.monotone (Nat.le_add_right (i+1+r) h)
    have := u i
    have := u (i+r+h)
    have := u (i+r)
    unfold outDate at inc ⊢
    rw [show i+1+r=i+r+1 by omega,show i+r+1+h=i+r+h+1 by omega,
      date, date, date] at inc ⊢
    rw [show i+1+r=i+r+1 by omega,show i+r+1+h=i+r+h+1 by omega,
      date, date] at le'
    rw [show i+2+r=i+r+2 by omega,show i+r+2+h=i+r+h+2 by omega]
    omega

theorem no_reversed_spans (hm : Least (x 0)) (hx : Marks x e)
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
  have z := hm.obstruction (st.schedule hx hb) (lift_reversed hx st)
  rw [h0] at z
  simp only [positiveTerms,negativeTerms,leading,pow_zero,mul_one,one_mul,Nat.add_zero] at z
  rw [pow_add (3:ℕ) r h, Nat.mul_comm (3^r)] at z
  have lt := Nat.mul_lt_mul_of_pos_right ha (show 0 < (3:ℕ)^r by positivity)
  omega

theorem packets_heavy {v b : ℕ → ℕ} (u : HasUnboundedOrbit m)
    (p : SignedPulseRestart.Packets m v b) : Heavy m := by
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
  exact packet_heavy hx u is

#print axioms packets_heavy
#print axioms exists_least
#print axioms highLow_heavy
#print axioms packet_heavy
#print axioms Least.pay_heavy
#print axioms Least.pay_light
#print axioms Least.critical_date
#print axioms Least.obstruction
#print axioms no_reversed_spans

end CollatzConjecture.HLScopeCommon
