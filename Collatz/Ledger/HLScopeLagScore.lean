import Collatz.Ledger.HLScopeFilter
import Collatz.Ledger.HLScopeScore

/-!
# Signed odd dates at the global least score

The limit of the signed endpoint sum is its polynomial evaluated at
three, times the old score. A first positive numerator would have to
be both a multiple of the new clock power and at most the previous
clock power. This removes the opening sign check.

For the two-lag rule in the final section the first backward match
would be a contracting prefix. The remaining forward match makes the
coefficient strictly cheaper without inspecting the individual gaps.
-/

namespace CollatzConjecture.HLScopeLagScore

open Filter Function HLScopeFilter HLScopeScore
open scoped Topology

variable {x e : ℕ → ℕ} {p q : Terms} {d D : ℕ} {w : ℕ → ℕ}

private theorem count_halves (n k : ℕ) :
    shortcutOddCount k (2^k * n) = 0 := by
  induction k with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    rw [pow_succ', mul_assoc, shortcutOddCount]
    simpa [shortcutStep,Nat.even_iff] using ih

private theorem count_gap {a b k : ℕ} (hk : 0 < k) (ha : 2^k*b=3*a+1) :
    shortcutOddCount k a = 1 := by
  obtain _|k := k
  · omega
  rw [pow_succ',mul_assoc] at ha
  have ne : ¬Even a := by rw [Nat.even_iff]; omega
  rw [shortcutOddCount,shortcutStep,ite_eq_right ne,ite_eq_right ne,
    show (3*a+1)/2=2^k*b by omega, count_halves]

theorem count_date (h : Marks x e) (i : ℕ) :
    shortcutOddCount (date e i) (x 0) = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [date, shortcutOddCount_add, ih, h.hit, count_gap (h.pos i) (h.step i)]

theorem endpoint_date (h : Marks x e) (i : ℕ) :
    shortcutEndpointScore (date e i) (x 0) = (scaled x e i : ℝ)/3^i := by
  rw [shortcutEndpointScore,h.hit,count_date h]
  simp [scaled,power]

theorem endpoint_limit (h : Marks x e) (hp : 0 < x 0) (hu : HasUnboundedOrbit (x 0)) :
    Tendsto (fun i => (scaled x e i : ℝ)/3^i) atTop (𝓝 (shortcutLimitScore (x 0))) := by
  have ht : Tendsto (fun i => shortcutEndpointScore i (x 0)) atTop
      (𝓝 (shortcutLimitScore (x 0))) :=
    tendsto_atTop_ciSup (shortcutEndpointScore_mono _) (bddAbove_shortcutEndpointScore_of_unbounded hp hu)
  simpa only [Function.comp_def,endpoint_date h] using ht.comp h.inc.tendsto_atTop

private theorem lag_limit (h : Marks x e) (hp : 0 < x 0) (hu : HasUnboundedOrbit (x 0))
    (j : ℕ) : Tendsto (fun i => (scaled x e (i+j) : ℝ)/3^i) atTop
      (𝓝 (3^j * shortcutLimitScore (x 0))) := by
  have u := (endpoint_limit h hp hu).comp (tendsto_add_atTop_nat j)
  have v := u.const_mul ((3:ℝ)^j)
  refine v.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [Function.comp_apply]
  rw [pow_add]
  field_simp

theorem dot_limit (h : Marks x e) (hp : 0 < x 0) (hu : HasUnboundedOrbit (x 0))
    (p : Terms) : Tendsto (fun i => (dot p (scaled x e) i : ℝ)/3^i) atTop
      (𝓝 ((leading p:ℝ) * shortcutLimitScore (x 0))) := by
  induction p with
  | nil => simp [dot,leading]
  | cons t u ih =>
    obtain ⟨j,c⟩ := t
    have v := ((lag_limit h hp hu j).const_mul (c:ℝ)).add ih
    simp only [dot,leading,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,add_div,
      add_mul,mul_div_assoc,mul_assoc] at v ⊢
    exact v

private theorem scaled_step (h : Marks x e) (p : Terms) (i : ℕ) :
    dot p (scaled x e) (i+1) =
      3 * dot p (scaled x e) i + dot p (power e) i := by
  induction p with
  | nil => simp [dot]
  | cons t u ih =>
    obtain ⟨j,c⟩ := t
    rw [dot, dot, dot, show i+1+j=i+j+1 by omega, h.update, ih]
    ring

private theorem scaled_dvd (h : Marks x e) (p : Terms) (i : ℕ) :
    power e i ∣ dot p (scaled x e) i := by
  induction p with
  | nil => exact dvd_zero _
  | cons t u ih =>
    obtain ⟨j,c⟩ := t
    rw [dot]
    have d : power e i ∣ power e (i+j) :=
      pow_dvd_pow _ (h.inc.monotone (by omega : i ≤ i+j))
    exact Nat.dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left d _) _) ih

/-- A potentially signed numerator. Only the divisibility at the odd
part of the denominator is tested at the opening. -/
structure Schedule (x e : ℕ → ℕ) (p q : Terms) (d D : ℕ) (w : ℕ → ℕ) : Prop where
  marks : Marks x e
  fitsP : Fits p d
  fitsQ : Fits q d
  slope : leading q < leading p
  oddD : Nat.Coprime D 2
  inc : StrictMono w
  dates : ∀ i, dot p (power e) i = dot q (power e) i + D*2^(w i)
  clears : dot q (scaled x e) 0 ≡ dot p (scaled x e) 0 [MOD D]

variable (s : Schedule x e p q d D w)
include s

theorem Schedule.mod_odd (i : ℕ) :
    dot q (scaled x e) i ≡ dot p (scaled x e) i [MOD D] := by
  induction i with
  | zero => exact s.clears
  | succ i ih =>
    rw [scaled_step s.marks q, scaled_step s.marks p,s.dates]
    have hv : dot q (power e) i ≡ dot q (power e) i + D * 2^(w i) [MOD D] := by
      simp
    exact (ih.mul_left _).add hv

theorem Schedule.mod_two (i : ℕ) :
    dot q (scaled x e) i ≡ dot p (scaled x e) i [MOD 2^(w i)] := by
  let k := i+w i
  have e0 : 2^(w i) ∣ power e k :=
    pow_dvd_pow _ (le_trans (by dsimp [k]; omega : w i ≤ k) (s.marks.inc.id_le k))
  have base : dot q (scaled x e) k ≡ dot p (scaled x e) k [MOD 2^(w i)] :=
    (dvd_trans e0 (scaled_dvd s.marks q k)).modEq_zero_nat.trans
      (dvd_trans e0 (scaled_dvd s.marks p k)).zero_modEq_nat
  have back : ∀ r j, j+r=k → i ≤ j →
      dot q (scaled x e) j ≡ dot p (scaled x e) j [MOD 2^(w i)] := by
    intro r
    induction r with
    | zero =>
      intro j hj _
      rw [show j=k by omega]
      exact base
    | succ r ih =>
      intro j hj lo
      have z := ih (j+1) (by omega) (by omega)
      rw [scaled_step s.marks q,scaled_step s.marks p,s.dates] at z
      have u : 2^(w i) ∣ D * 2^(w j) :=
        dvd_mul_of_dvd_right (pow_dvd_pow _ (s.inc.monotone lo)) _
      have v : dot q (power e) j ≡ dot q (power e) j + D*2^(w j) [MOD 2^(w i)] := by
        simpa using u.zero_modEq_nat.add_left (dot q (power e) j)
      exact Nat.ModEq.cancel_left_of_coprime
        ((show Nat.Coprime 2 3 by decide).pow_left (w i)) (v.add_right_cancel z)
  exact back (w i) i rfl le_rfl

theorem Schedule.positive (hp : 0 < x 0) (hu : HasUnboundedOrbit (x 0)) :
    dot q (scaled x e) 0 < dot p (scaled x e) 0 := by
  have kp : 0 < shortcutLimitScore (x 0) :=
    lt_of_lt_of_le (by exact_mod_cast hp : (0:ℝ) < x 0) (shortcutLimitScore_ge_start hp hu)
  have hs : (leading q:ℝ) * shortcutLimitScore (x 0) <
      (leading p:ℝ) * shortcutLimitScore (x 0) :=
    mul_lt_mul_of_pos_right (by exact_mod_cast s.slope) kp
  obtain ⟨u,lo,hi⟩ := exists_between hs
  obtain ⟨i,h1,h2⟩ := (((dot_limit s.marks hp hu q).eventually (gt_mem_nhds lo)).and
    ((dot_limit s.marks hp hu p).eventually (lt_mem_nhds hi))).exists
  have good : dot q (scaled x e) i < dot p (scaled x e) i := by
    have hv := (div_lt_div_iff_of_pos_right (show (0:ℝ) < 3^i by positivity)).mp
      (lt_trans h1 h2)
    exact_mod_cast hv
  clear h1 h2
  induction i with
  | zero => exact good
  | succ i ih =>
    have lo : D*2^(w (i+1)) ≤ dot p (scaled x e) (i+1) - dot q (scaled x e) (i+1) :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt good)
        ((s.oddD.pow_right _).mul_dvd_of_dvd_of_dvd
          (s.mod_odd (i+1)).dvd' (s.mod_two (i+1)).dvd')
    have hd : 0 < D := by
      by_contra! bad
      have z := s.oddD
      rw [show D=0 by omega] at z
      exact (by decide : ¬Nat.Coprime 0 2) z
    have lt : D*2^(w i) < D*2^(w (i+1)) :=
      Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_right (by decide) (s.inc (Nat.lt_succ_self i))) hd
    rw [scaled_step s.marks q,scaled_step s.marks p,s.dates] at lo
    apply ih
    omega

theorem Schedule.admissible (hp : 0 < x 0) (hu : HasUnboundedOrbit (x 0)) :
    Admissible x e p q d D w :=
  ⟨s.marks,s.fitsP,s.fitsQ,s.slope,s.oddD,s.inc,s.dates,s.positive hp hu,s.clears.dvd'⟩

#print axioms Schedule.positive
#print axioms Schedule.admissible

theorem Schedule.score (hp : 0 < x 0) (hu : HasUnboundedOrbit (x 0)) :
    (leading p:ℝ) * shortcutLimitScore (x 0) =
      (leading q:ℝ) * shortcutLimitScore (x 0) +
      ((D:ℝ)*2^(w 0)) * shortcutLimitScore (value x e p q D w 0) := by
  let y := value x e p q D w
  let f (i : ℕ) := w (i+1)-w i
  have a := s.admissible hp hu
  have h0 : 0 < numerator x e p q 0 := Nat.sub_pos_of_lt a.positive
  rw [← a.exact_value] at h0
  have hy : 0 < y 0 := Nat.pos_of_mul_pos_left h0
  have ww (i : ℕ) : w i = w 0 + date f i := by
    induction i with
    | zero => simp [date]
    | succ i ih =>
      rw [date, ← Nat.add_assoc, ← ih]
      exact (Nat.add_sub_of_le (s.inc (Nat.lt_succ_self i)).le).symm
  have bal (i : ℕ) : dot p (scaled x e) i =
      dot q (scaled x e) i + D*2^(w 0)*scaled y f i := by
    rw [a.balance i,← a.exact_value i]
    unfold scaled power
    rw [ww i,pow_add]
    dsimp only [y]
    ring
  have o : Marks y f := a.output
  have eval := endpoint_limit o hy (a.unbounded hu)
  have eq := (dot_limit s.marks hp hu q).add (eval.const_mul ((D:ℝ)*2^(w 0)))
  apply tendsto_nhds_unique (dot_limit s.marks hp hu p)
  refine eq.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [bal]
  push_cast
  ring

theorem Schedule.obstruction (hm : Least (x 0)) :
    leading q + D*2^(w 0) ≤ leading p := by
  let y := value x e p q D w
  have a := s.admissible hm.pos hm.escapes
  have h0 : 0 < numerator x e p q 0 := Nat.sub_pos_of_lt a.positive
  rw [← a.exact_value] at h0
  have hy : 0 < y 0 := Nat.pos_of_mul_pos_left h0
  have hh := hm.minimal _ hy (a.unbounded hm.escapes)
  have hs := s.score hm.pos hm.escapes
  have ss : ((leading q:ℝ) + (D:ℝ)*2^(w 0)) * shortcutLimitScore (x 0) ≤
      (leading p:ℝ) * shortcutLimitScore (x 0) := by
    rw [hs,add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity))
  exact_mod_cast le_of_mul_le_mul_right ss hm.score_pos

#print axioms Schedule.score
#print axioms Schedule.obstruction

omit s

/-- Two disjoint spans, with independent lengths h and r, have an
exact forward or backward match at each date. -/
def Spans (e : ℕ → ℕ) (h r a b : ℕ) : Prop :=
  ∀ i, (date e (i+r+h) = date e (i+r)+a ∨ date e (i+r) = date e i+b) ∧
    e (i+r) < e i + e (i+r+h)

def outDate (e : ℕ → ℕ) (h r b i : ℕ) :=
  date e (i+r+h) - date e (i+r) + date e i + b

def positiveTerms (h r a b : ℕ) : Terms := [(r+h,1),(0,2^(a+b))]
def negativeTerms (r a : ℕ) : Terms := [(r,2^a)]

variable {h r a b : ℕ}

theorem Spans.inc (hm : Marks x e) (st : Spans e h r a b) :
    StrictMono (outDate e h r b) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have z := (st i).2
  have le := hm.inc.monotone (Nat.le_add_right (i+r) h)
  unfold outDate
  rw [show i+1+r=i+r+1 by omega,show i+r+1+h=i+r+h+1 by omega, date, date, date]
  omega

theorem Spans.powers (hm : Marks x e) (st : Spans e h r a b) (i : ℕ) :
    dot (positiveTerms h r a b) (power e) i =
      dot (negativeTerms r a) (power e) i + 1*2^(outDate e h r b i) := by
  simp only [positiveTerms,negativeTerms,dot,power,one_mul,Nat.add_zero]
  rw [← Nat.add_assoc i r h]
  have le := hm.inc.monotone (Nat.le_add_right (i+r) h)
  rcases (st i).1 with f|g
  · have he : outDate e h r b i = date e i+(a+b) := by unfold outDate; omega
    rw [he,f,pow_add (2:ℕ) (date e (i+r)) a,pow_add (2:ℕ) (date e i) (a+b)]
    ring
  · have he : outDate e h r b i = date e (i+r+h) := by unfold outDate; omega
    rw [he,g,pow_add (2:ℕ) (date e i) b,pow_add (2:ℕ) a b]
    ring

theorem Spans.schedule (hm : Marks x e) (st : Spans e h r a b) (hb : 3^r < 2^b) :
    Schedule x e (positiveTerms h r a b) (negativeTerms r a) (r+h) 1 (outDate e h r b) := by
  refine ⟨hm,?_,?_,?_,by decide,st.inc hm,st.powers hm,?_⟩
  · simp [Fits,positiveTerms]
  · simp [Fits,negativeTerms]
  · simp only [positiveTerms,negativeTerms,leading,pow_zero,mul_one,one_mul,Nat.add_zero]
    rw [pow_add (2:ℕ) a b]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hb (by positivity)) (Nat.le_add_left _ _)
  · simp [Nat.ModEq,Nat.mod_one]

/-- No opening, no size cutoff, and no upper bound on either lag. -/
theorem no_reversed_spans (hm : Least (x 0)) (hx : Marks x e)
    (ha : 3^h < 2^a) (hb : 3^r < 2^b) : ¬ Spans e h r a b := by
  intro st
  have le := hm.critical (date e r)
  rw [count_date hx] at le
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
  have z := (st.schedule hx hb).obstruction hm
  rw [h0] at z
  simp only [positiveTerms,negativeTerms,leading,pow_zero,mul_one,one_mul,Nat.add_zero] at z
  rw [pow_add (3:ℕ) r h, Nat.mul_comm (3^r)] at z
  have lt := Nat.mul_lt_mul_of_pos_right ha (show 0 < (3:ℕ)^r by positivity)
  omega

#print axioms Spans.schedule
#print axioms no_reversed_spans

end CollatzConjecture.HLScopeLagScore
