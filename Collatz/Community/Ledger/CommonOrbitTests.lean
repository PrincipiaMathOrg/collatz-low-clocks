import Collatz.Community.Ledger.InvariantDensity
import Collatz.Community.Ledger.FiniteCeilingMeetings
import Collatz.Community.Ledger.SharedOrbitTails

/-
Eventual labels and the two open steps, including the two cycle entrances.

Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Built on Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
in the relevant sections. No assertion of either open step.
-/

/-!
# Invariant labels on residue classes, with independently chosen cutoffs

Use jtsonis's invariant_density and label_agree. The initial interval in
each residue class may depend on the class, the label and the sample.
-/

namespace CollatzConjecture.Ceiling
open Filter Topology Finset
open scoped Classical

def Invariant (P : ℕ → Prop) : Prop := ∀ x, P x ↔ P (shortcutStep x)

def HasDensity (P : ℕ → Prop) (d : ℝ) : Prop :=
  0 ≤ d ∧ d ≤ 1 ∧ Tendsto (fun n : ℕ => (((range n).filter P).card : ℝ)/n) atTop (𝓝 d)

theorem Invariant.density {P : ℕ → Prop} (hp : Invariant P) : ∃ d, HasDensity P d :=
  InvariantDensity.invariant_density P hp

noncomputable def centered (P : ℕ → Prop) (d : ℝ) (x : ℕ) : ℝ :=
  (if P x then 1 else 0) - d

noncomputable def bias (P : ℕ → Prop) (d : ℝ) (S : Finset ℕ) : ℝ :=
  ∑ x ∈ S, centered P d x

variable {P : ℕ → Prop} {d : ℝ} {m : ℕ}

theorem bias_eq (P : ℕ → Prop) (d : ℝ) (S : Finset ℕ) :
    bias P d S = ((S.filter P).card : ℝ) - S.card*d := by
  simp [bias,centered,sum_sub_distrib,sum_boole]

theorem HasDensity.abs (hd : HasDensity P d) (x : ℕ) : |centered P d x| ≤ 1 := by
  have a := hd.1
  have b := hd.2.1
  unfold centered
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem HasDensity.initial (hd : HasDensity P d) (ε : ℝ) (he : 0 < ε) :
    ∃ B, ∀ n ≥ B, |bias P d (range n)| ≤ ε*n := by
  obtain ⟨B,h⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hd.2.2) ε he)
  refine ⟨B+1,fun n hn => ?_⟩
  have h0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have st := h n (by omega)
  rw [Real.dist_eq,div_sub' h0.ne',abs_div,abs_of_pos h0,div_lt_iff₀ h0] at st
  rw [bias_eq,card_range]
  exact st.le

/-- Decompose into m arithmetic progressions, including the zero row. -/
theorem sum_grid (f : ℕ → ℝ) (m t : ℕ) :
    ∑ r ∈ range m, ∑ i ∈ range t, f (m*i+r) = ∑ n ∈ range (m*t), f n := by
  rw [sum_comm]
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ,sum_range_add f (m*t) m,sum_range_succ,ih]

noncomputable def line (P : ℕ → Prop) (d : ℝ) (m r t : ℕ) : ℝ :=
  ∑ i ∈ range t, centered P d (m*i+r)

theorem line_shift (hp : Invariant P) (d : ℝ) (hm : 0 < m) (ε : ℝ) (he : 0 < ε) :
    ∃ B, ∀ t ≥ B, ∀ r ≤ m,
      |line P d m r t - line P d m 0 t| ≤ ε*((m:ℝ)*t) := by
  choose C hC using fun r => MergingTheorem.label_agree P hp r ε he
  refine ⟨(range (m+1)).sup C,fun t ht r hr => ?_⟩
  have ct : C r ≤ m*t := (le_sup (s:=range (m+1)) (f:=C)
    (mem_range.mpr (by omega))).trans (ht.trans (Nat.le_mul_of_pos_left _ hm))
  have g := hC r (m*t) ct
  let f := fun x => if ¬ (P x ↔ P (x+r)) then (1:ℝ) else 0
  have h : ∑ x ∈ range (m*t), f x ≤ ε*((m:ℝ)*t) := by
    simpa only [f,sum_boole,Nat.cast_mul] using g
  simp only [line,Nat.add_zero,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ h)
  refine sum_le_sum_of_injOn (fun i => m*i)
    (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hm e) ?_ ?_ ?_
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hm)
  · intro i _
    by_cases q : P (m*i) <;> by_cases q' : P (m*i+r) <;> simp [centered,f,q,q']
    rw [abs_le]; constructor <;> linarith
  · intro x _ _
    dsimp [f]
    split <;> norm_num

theorem line_eventually (hp : Invariant P) (hd : HasDensity P d) (hm : 0 < m)
    (ε : ℝ) (he : 0 < ε) : ∃ B, ∀ t ≥ B, ∀ r ≤ m, |line P d m r t| ≤ ε*t := by
  let δ := ε / (1 + 2*m)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨B,hB⟩ := hd.initial δ hδ
  obtain ⟨A,hA⟩ := line_shift hp d hm δ hδ
  refine ⟨max A B,fun t ht r hr => ?_⟩
  have s := hA t ((le_max_left ..).trans ht)
  have g := hB (m*t) (((le_max_right ..).trans ht).trans (Nat.le_mul_of_pos_left _ hm))
  rw [Nat.cast_mul] at g
  have e : (∑ j ∈ range m, (line P d m 0 t - line P d m j t)) =
      (m:ℝ)*line P d m 0 t - bias P d (range (m*t)) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range]
    exact congrArg (_ - ·) (sum_grid (centered P d) m t)
  have a : |(m:ℝ)*line P d m 0 t - bias P d (range (m*t))| ≤
      m*(δ*((m:ℝ)*t)) := by
    rw [← e]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ => δ*((m:ℝ)*t))
      fun j hj => by rw [abs_sub_comm]; exact s j (mem_range.mp hj).le).trans (by simp))
  have b : |line P d m 0 t| ≤ δ*t + δ*((m:ℝ)*t) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by exact_mod_cast hm)

    have q := abs_sub_le ((m:ℝ)*line P d m 0 t) (bias P d (range (m*t))) 0
    simp only [sub_zero] at q
    rw [abs_mul,abs_of_pos (show (0:ℝ) < m by exact_mod_cast hm)] at q
    linarith
  have q := abs_sub_le (line P d m r t) (line P d m 0 t) 0
  simp only [sub_zero] at q
  have w : ε*t = δ*t + δ*((m:ℝ)*t) + δ*((m:ℝ)*t) := by
    dsimp [δ]
    field_simp
    ring
  rw [w]
  linarith [s r hr]

/-- Every length at most N, including all the short prefixes. -/
theorem uniform_lines (hp : Invariant P) (hd : HasDensity P d) (hm : 0 < m)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B, ∀ N ≥ B, ∀ t ≤ N, ∀ r ≤ m, |line P d m r t| ≤ ε*N := by
  obtain ⟨C,hC⟩ := line_eventually hp hd hm ε he
  obtain ⟨B,hB⟩ := exists_nat_gt ((C:ℝ)/ε)
  refine ⟨B,fun N hN t ht r hr => ?_⟩
  rcases le_or_gt C t with l | l
  · exact (hC t l r hr).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) he.le)
  have sm : (C:ℝ) ≤ ε*N := by
    rw [mul_comm]
    exact ((div_lt_iff₀ he).mp (hB.trans_le (Nat.cast_le.mpr hN))).le
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ => (1:ℝ))
    fun _ _ => hd.abs _).trans ((by simpa using l.le : (∑ _i ∈ range t, (1:ℝ)) ≤ C).trans sm))

end CollatzConjecture.Ceiling

/-!
# Conditioning on the first ordinary heights

Within a residue modulo 2^J, every path through date J is increasing
in its original start. A height cut therefore takes an initial segment
in each column, to which the uniform invariant-density estimate applies.
-/

namespace CollatzConjecture.Ceiling
open Filter Topology Finset
open scoped Classical

variable {P : ℕ → Prop} {d : ℝ} {m N J H : ℕ}

def Initial (m : ℕ) (S : Finset ℕ) : Prop :=
  ∀ r < m, ∀ u v : ℕ, u ≤ v → m*v+r+1 ∈ S → m*u+r+1 ∈ S

theorem initial_filter (q : ℕ → Prop) [DecidablePred q] (h : ∀ i j, i ≤ j → q j → q i) (N : ℕ) :
    ∃ t ≤ N, (range N).filter q = range t := by
  by_cases e : ∃ n, ¬ q n
  · let m := Nat.find e
    have a : ∀ i, q i ↔ i < m := by
      intro i
      constructor
      · intro hi
        exact lt_of_not_ge fun g => Nat.find_spec e (h m i g hi)
      · intro hi
        exact not_not.mp (Nat.find_min e hi)
    exact ⟨min N m,min_le_left ..,by ext i; simp [a,lt_min_iff]⟩
  push Not at e
  exact ⟨N,le_rfl,by ext i; simp [e]⟩

lemma grid_sum_on {S : Finset ℕ} (hm : 0 < m) (hs : S ⊆ Icc 1 N) (f : ℕ → ℝ) :
    ∑ x ∈ S, f x = ∑ r ∈ range m, ∑ i ∈ range N,
      if m*i+r+1 ∈ S then f (m*i+r+1) else 0 := by
  rw [sum_grid (fun n => if n+1 ∈ S then f (n+1) else 0)]
  have he : (Ico 1 (1+m*N)).filter (· ∈ S) = S := by
    ext x
    rw [mem_filter,and_iff_right_of_imp]
    intro hx
    obtain ⟨a,b⟩ := mem_Icc.mp (hs hx)
    exact mem_Ico.mpr ⟨a,by have := Nat.le_mul_of_pos_left N hm; omega⟩
  conv_lhs => rw [← he,sum_filter,sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel,add_comm 1]

theorem initial_bias (hp : Invariant P) (hd : HasDensity P d) (hm : 0 < m)
    (ε : ℝ) (he : 0 < ε) : ∃ B, ∀ N ≥ B, ∀ S ⊆ Icc 1 N,
      Initial m S → |bias P d S| ≤ ε*N := by
  have pm : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨B,h⟩ := uniform_lines hp hd hm (ε/m) (by positivity)
  refine ⟨B,fun N hN S hs hi => ?_⟩
  unfold bias
  rw [grid_sum_on hm hs]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ => ε/m*N) ?_).trans ?_)
  · intro r hr
    have l := mem_range.mp hr
    obtain ⟨t,ht,eq⟩ := initial_filter (fun j => m*j+r+1 ∈ S) (hi r l) N
    rw [← sum_filter, eq]
    simp only [add_assoc]
    exact h _ hN _ ht (r+1) (by omega)
  · rw [sum_const,card_range,nsmul_eq_mul]
    exact le_of_eq (by field_simp)

lemma step_shift (x k u : ℕ) :
    ∃ w, collatzStep (x+2^(k+1)*u) = collatzStep x + 2^k*w := by
  have E : Even (2^(k+1)*u) := ⟨2^k*u,by rw [pow_succ]; ring⟩
  have a : Even (x+2^(k+1)*u) ↔ Even x := by rw [Nat.even_add]; simp [E]
  by_cases hx : Even x
  · refine ⟨u,?_⟩
    rw [collatzStep,collatzStep,ite_eq_left (a.mpr hx),ite_eq_left hx]
    rw [show 2^(k+1)*u = 2*(2^k*u) by rw [pow_succ]; ring]
    omega
  · refine ⟨6*u,?_⟩
    rw [collatzStep,collatzStep,ite_eq_right (mt a.mp hx),ite_eq_right hx,pow_succ]
    ring

theorem iterate_order (x u k j : ℕ) (h : j ≤ k) :
    collatzStep^[j] x ≤ collatzStep^[j] (x + 2^k*u) := by
  induction j generalizing k x u with
  | zero => simp
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨w,hw⟩ := step_shift x k u
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,hw]
      exact ih _ _ _ (by omega)

noncomputable def visibleSet (N H J : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (Visible J H)

theorem visible_initial (N H J : ℕ) : Initial (2^J) (visibleSet N H J) := by
  intro r _ u v huv hv
  obtain ⟨b,h⟩ := mem_filter.mp hv
  have e : 2^J*v+r+1 = 2^J*u+r+1 + 2^J*(v-u) := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left (2^J) huv
    omega
  rw [e] at b h
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by have := (mem_Icc.mp b).2; omega⟩,
    fun j hj => (iterate_order _ _ _ _ hj).trans (h j hj)⟩

theorem visible_bias (hp : Invariant P) (hd : HasDensity P d) (J : ℕ)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B, ∀ N ≥ B, ∀ H, |bias P d (visibleSet N H J)| ≤ ε*N := by
  obtain ⟨B,h⟩ := initial_bias hp hd (Nat.two_pow_pos J) ε he
  exact ⟨B,fun N hN H => h _ hN _ (filter_subset ..) (visible_initial N H J)⟩

end CollatzConjecture.Ceiling

/-!
# Reading invariant densities from the finite graph

A uniformly positive fraction lies in components of size at least t
when t is large and sublinear. Among these rows, the finite labels
recover the natural densities of the corresponding invariant events.
The height and the size threshold may be chosen after inspection.
-/

namespace CollatzConjecture.Ceiling
open FirstExitPredecessors Finset Filter Topology
open scoped Classical

variable {N H J Y L t x : ℕ} {P : ℕ → Prop} {d : ℝ} {Q : ℕ → ℕ → Prop}

noncomputable def bulk (N H t : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (Heavy N H t)

noncomputable def estimate (Q : ℕ → ℕ → Prop) (N H t : ℕ) : ℝ :=
  (((bulk N H t).filter (Q H)).card : ℝ)/(bulk N H t).card

/-- A finite test for a fixed label that is correct on all paths
once they have reached the resolved low vertices. -/
def Reads (Q : ℕ → ℕ → Prop) (P : ℕ → Prop) : Prop :=
  ∀ Y H x, Resolved Y H → Low H Y x → (Q H x ↔ P x)

lemma abs_any (r : 0 ≤ d ∧ d ≤ 1) (P : ℕ → Prop) (x : ℕ) : |centered P d x| ≤ 1 := by
  unfold centered
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [r.1,r.2]

theorem switch_bias (hd : HasDensity P d) (hq : Reads Q P)
    {E : Finset ℕ} (a : ExactRows N J L Y E) (hH : N ≤ H) (hL : L ≤ t) (ht : t*L ≤ N) :
    |bias (Q H) d (bulk N H t) - bias P d (visibleSet N H J)| ≤ 2*E.card := by
  let f := fun x => if x ∈ E then (2:ℝ) else 0
  have bound : ∑ x ∈ Icc 1 N, f x ≤ 2*E.card := by
    rw [show (∑ x ∈ Icc 1 N, f x) = ∑ _x ∈ (Icc 1 N).filter (· ∈ E), (2:ℝ) by
      rw [sum_filter]]
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (card_le_card fun _ h => (mem_filter.mp h).2)) (by norm_num)
  rw [bias,bias,bulk,visibleSet,sum_filter,sum_filter,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans bound)
  intro x hx
  by_cases h : x ∈ E
  · have b1 : |if Heavy N H t x then centered (Q H) d x else 0| ≤ 1 := by
      split
      · exact abs_any ⟨hd.1,hd.2.1⟩ _ _
      · norm_num
    have b2 : |if Visible J H x then centered P d x else 0| ≤ 1 := by
      split
      · exact hd.abs x
      · norm_num
    simp only [f,ite_eq_left h]
    exact (abs_sub ..).trans (by linarith)
  have he := (a.rises x hx h _ hH _ hL ht).trans (peak_le hH)
  by_cases v : Visible J H x
  · have e := hq Y H x (a.resolved H hH) (a.lands x hx h H hH v)
    simp [f,h,he,v,centered,e]
  · simp [f,h,he,v]

theorem bulk_bias (hp : Invariant P) (hd : HasDensity P d) (hq : Reads Q P)
    (ε : ℝ) (he : 0 < ε) : ∃ L B : ℕ, 0 < L ∧ ∀ N ≥ B, ∀ H ≥ N,
      ∀ t, L ≤ t → t*L ≤ N → |bias (Q H) d (bulk N H t)| ≤ ε*N := by
  obtain ⟨J,Y,g⟩ := simultaneous_heights (ε/4) (by positivity)
  obtain ⟨L,B,hL,b⟩ := g J le_rfl
  obtain ⟨A,u⟩ := visible_bias hp hd J (ε/2) (by positivity)
  refine ⟨L,max A B,hL,fun N hN H hH t lt' ht => ?_⟩
  obtain ⟨E,_,es,c⟩ := b N ((le_max_right ..).trans hN)
  have e := switch_bias hd hq c hH lt' ht
  have v := u N ((le_max_left ..).trans hN) H
  have q := abs_sub_le (bias (Q H) d (bulk N H t)) (bias P d (visibleSet N H J)) 0
  simp only [sub_zero] at q
  linarith

/-- Use the very paths counted by the first-exit proof, with target 1.
The lower bound is independent of every height choice H ≥ N. -/
theorem bulk_positive : ∃ c : ℝ, 0 < c ∧ ∃ L B : ℕ, 0 < L ∧ ∀ N ≥ B, ∀ H ≥ N,
    ∀ t, t*L ≤ N → c*N ≤ ((bulk N H t).card : ℝ) := by
  obtain ⟨c,hc,B,u⟩ := finite_height_odd_clock (by decide : 0 < 1) (by decide)
  obtain ⟨L,hL,q⟩ := scale_up 1 hc
  refine ⟨c,hc,L,B,hL,fun N hN H hH t ht => ?_⟩
  obtain ⟨S,hS,p⟩ := u N hN
  have tc : t ≤ S.card := by
    have r : 1 ≤ c*L := by simpa using q _ le_rfl
    have a : (t:ℝ) ≤ S.card := by
      calc (t:ℝ) = t*1 := by ring
           _ ≤ t*(c*L) := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg t)
           _ = c*((t*L:ℕ):ℝ) := by push_cast; ring
           _ ≤ c*N := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hc.le
           _ ≤ _ := hS
    exact_mod_cast a
  have row (x : ℕ) (hx : x ∈ S) : x ∈ Icc 1 N ∧ Inside H x 1 := by
    obtain ⟨a,b,i,e,_,f⟩ := p _ hx
    exact ⟨mem_Icc.mpr ⟨b.pos,a.le⟩,i,e,fun k hk => (f k hk).trans hH⟩
  refine hS.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro x hx
  refine mem_filter.mpr ⟨(row x hx).1,tc.trans (card_le_card ?_)⟩
  intro y hy
  exact mem_piece.mpr ⟨(row y hy).1,1,(row x hx).2,(row y hy).2⟩

/-- Uniform recovery of a natural density. -/
theorem bulk_estimate (hp : Invariant P) (hd : HasDensity P d) (hq : Reads Q P)
    (ε : ℝ) (he : 0 < ε) : ∃ L B : ℕ, 0 < L ∧ ∀ N ≥ B, ∀ H ≥ N,
      ∀ t, L ≤ t → t*L ≤ N → |estimate Q N H t - d| < ε := by
  obtain ⟨c,hc,A,M,hA,q⟩ := bulk_positive
  obtain ⟨D,B,_,u⟩ := bulk_bias hp hd hq (ε*c/2) (by positivity)
  refine ⟨max A D,max B (M+1),by omega,fun N hN H hH t hL ht => ?_⟩
  have hv := q N (by omega) H hH t
    ((Nat.mul_le_mul_left _ (le_max_left ..)).trans ht)
  have b := u N (by omega) H hH t (by omega)
    ((Nat.mul_le_mul_left _ (le_max_right ..)).trans ht)
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have pc := (mul_pos hc hn).trans_le hv
  rw [estimate,div_sub' pc.ne',abs_div,abs_of_pos pc,div_lt_iff₀ pc]
  rw [bias_eq] at b
  exact b.trans_lt (lt_of_lt_of_le (by nlinarith [mul_pos (mul_pos he hc) hn] :
    ε*c/2*N < ε*(c*N)) (mul_le_mul_of_nonneg_left hv he.le))

/-- The diagonal sample. All data come from one finite graph. -/
theorem diagonal_estimate (hp : Invariant P) (hd : HasDensity P d) (hq : Reads Q P) :
    Tendsto (fun N => estimate Q N N (Nat.sqrt N)) atTop (𝓝 d) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨L,B,_,h⟩ := bulk_estimate hp hd hq ε he
  refine eventually_atTop.2 ⟨max B (L*L),fun N hN => ?_⟩
  rw [Real.dist_eq]
  have lt' : L ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
  exact h N (by omega) N le_rfl _ lt' ((Nat.mul_le_mul_left _ lt').trans (Nat.sqrt_le _))

end CollatzConjecture.Ceiling

/-!
# Reading the two open steps separately

The finite graph provides a consistent estimator for each missing
density. No rate of convergence is asserted. The zero values are open.
-/

namespace CollatzConjecture.Ceiling
open FirstExitPredecessors Finset Filter Topology
open scoped Classical

variable {P : ℕ → Prop} {d : ℝ} {Q : ℕ → ℕ → Prop}

def Stable (P : ℕ → Prop) : Prop := ∀ x, P x ↔ P (collatzStep x)

theorem Stable.iter (hp : Stable P) (x i : ℕ) : P x ↔ P (collatzStep^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (hp _)

theorem Stable.short (hp : Stable P) : Invariant P := by
  intro x
  obtain ⟨i,e⟩ := TaoDensity.T_collatz x
  change P x ↔ P (TaoDensity.T x)
  rw [← e]
  exact hp.iter _ i

theorem Stable.zero_iff (hp : Stable P) (hd : HasDensity P d) :
    d = 0 ↔ ∀ x, 0 < x → ¬ P x := by
  constructor
  · intro he x hx px
    obtain ⟨a,hi,hu,i,ei⟩ : ∃ a : ℕ, 0 < a ∧ ¬3 ∣ a ∧ reachesTarget a x := by
      by_cases h : ReachesOne x
      · exact ⟨1,by decide,by decide,h⟩
      obtain ⟨a,r,u,t,_⟩ := exists_bad_unit_of_not_reachesOne hx h
      exact ⟨a,r,u,t⟩
    have p := (hp.iter x i).mp px
    rw [ei] at p
    obtain ⟨c,hc,B,h⟩ := finite_height_odd_clock hi hu
    obtain ⟨A,u⟩ := hd.initial (c/2) (half_pos hc)
    let N := max A B + 1
    obtain ⟨S,hs,hh⟩ := h N (by dsimp [N]; omega)
    have sub : S ⊆ (range N).filter P := by
      intro y hy
      obtain ⟨m,_,j,e,_⟩ := hh _ hy
      exact mem_filter.mpr ⟨mem_range.mpr m, (hp.iter y j).mpr (by rwa [e])⟩
    have q := u N (by dsimp [N]; omega)
    rw [bias_eq,he,mul_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg _)] at q
    have a := hs.trans ((Nat.cast_le.mpr (card_le_card sub)).trans q)
    have pn : (0:ℝ) < N := by dsimp [N]; positivity
    linarith [mul_pos hc pn]
  · intro h
    have r : Reads (fun _ x => P x) P := fun _ _ _ _ _ => Iff.rfl
    have u := diagonal_estimate hp.short hd r
    have e (N : ℕ) : estimate (fun _ x => P x) N N N.sqrt = 0 := by
      have q : ((bulk N N N.sqrt).filter P) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨m,p⟩ := mem_filter.mp hx
        exact h x (mem_Icc.mp (mem_filter.mp m).1).1 p
      simp only [estimate,q,card_empty,Nat.cast_zero,zero_div]
    exact tendsto_nhds_unique u (tendsto_const_nhds.congr (fun _ => (e _).symm))

theorem bounded_stable : Stable Bounded := by
  intro x
  constructor
  · rintro ⟨B,h⟩
    exact ⟨B,fun i => by rw [← Function.iterate_succ_apply]; exact h _⟩
  · rintro ⟨B,h⟩
    refine ⟨max x B,fun i => ?_⟩
    cases i with
    | zero => exact le_max_left ..
    | succ i => rw [Function.iterate_succ_apply]; exact (h i).trans (le_max_right ..)

theorem one_stable : Stable One := fun x => (reachesOne_iff_iterate 1 x).symm

def Escapes (x : ℕ) : Prop := ¬ Bounded x

def Other (x : ℕ) : Prop := Bounded x ∧ ¬ One x

def OpenAt (H x : ℕ) : Prop := ¬ Stays H x

def OtherAt (H x : ℕ) : Prop := Stays H x ∧ ¬ Inside H x 1

def MissesAt (H x : ℕ) : Prop := ¬ Inside H x 1

theorem open_stable : Stable Escapes := fun x => not_congr (bounded_stable x)

theorem other_stable : Stable Other :=
  fun x => and_congr (bounded_stable x) (not_congr (one_stable x))

theorem open_reads : Reads OpenAt Escapes :=
  fun _ _ _ h g => not_congr (g.stays h)

theorem other_reads : Reads OtherAt Other :=
  fun _ _ _ h g => and_congr (g.stays h) (not_congr (g.one h))

theorem misses_reads : Reads MissesAt (fun x => ¬ One x) :=
  fun _ _ _ h g => not_congr (g.one h)

/-- The single-orbit argument is the community reduction, applied
only to bounded inputs. -/
theorem no_other_iff : (∀ x, 0 < x → ¬ Other x) ↔ NoNontrivialCycle := by
  constructor
  · intro h x p hx hp e
    have b : Bounded x := orbit_bounded_of_repeat (f:=collatzStep) (i:=0) (j:=p)
      (a:=x) hp e.symm
    have o : One x := by by_contra q; exact h x hx ⟨b,q⟩
    obtain ⟨m,hm⟩ := o
    have period : Function.IsPeriodicPt collatzStep p x := e
    have hpt : collatzStep^[p*m] x = x := (period.mul_const m).eq
    have hle : m ≤ p*m := Nat.le_mul_of_pos_left m hp
    have a : collatzStep^[p*m] x = collatzStep^[p*m-m] 1 := by
      rw [← hm,← Function.iterate_add_apply,Nat.sub_add_cancel hle]
    rw [hpt] at a
    rw [a]
    exact iterate_one_mem _
  · rintro h x hx ⟨⟨B,b⟩,q⟩
    obtain ⟨i,p,hp,e⟩ := exists_periodic_of_bounded b
    apply q
    apply (one_stable.iter x i).mpr
    rcases h _ p (iterate_collatzStep_pos hx i) hp e with r | r | r
    · exact ⟨0,r⟩
    · exact ⟨1,by rw [r]; exact collatzStep_two⟩
    · exact ⟨2,by rw [r]; exact show collatzStep (collatzStep 4) = 1 by
                    rw [collatzStep_four,collatzStep_two]⟩

theorem diagonal_zero (hp : Stable P) (hq : Reads Q P) :
    Tendsto (fun N => estimate Q N N N.sqrt) atTop (𝓝 0) ↔ ∀ x, 0 < x → ¬ P x := by
  obtain ⟨d,h⟩ := hp.short.density
  have t := diagonal_estimate hp.short h hq
  rw [← hp.zero_iff h]
  exact ⟨fun u => tendsto_nhds_unique t u, fun e => e ▸ t⟩

theorem escape_density :
    ∃ d, HasDensity Escapes d ∧ Tendsto (fun N => estimate OpenAt N N N.sqrt) atTop (𝓝 d) ∧
      (d = 0 ↔ NoDivergentOrbit) := by
  obtain ⟨d,h⟩ := open_stable.short.density
  refine ⟨d,h,diagonal_estimate open_stable.short h open_reads,?_⟩
  rw [open_stable.zero_iff h]
  simp only [Escapes,not_not,Bounded,Stays,NoDivergentOrbit]

theorem other_density :
    ∃ d, HasDensity Other d ∧ Tendsto (fun N => estimate OtherAt N N N.sqrt) atTop (𝓝 d) ∧
      (d = 0 ↔ NoNontrivialCycle) := by
  obtain ⟨d,h⟩ := other_stable.short.density
  exact ⟨d,h,diagonal_estimate other_stable.short h other_reads,
    (other_stable.zero_iff h).trans no_other_iff⟩

theorem noDivergentOrbit_iff_bulk :
    NoDivergentOrbit ↔ Tendsto (fun N => estimate OpenAt N N N.sqrt) atTop (𝓝 0) := by
  rw [diagonal_zero open_stable open_reads]
  simp only [Escapes,not_not,Bounded,Stays,NoDivergentOrbit]

theorem noNontrivialCycle_iff_bulk :
    NoNontrivialCycle ↔ Tendsto (fun N => estimate OtherAt N N N.sqrt) atTop (𝓝 0) :=
  no_other_iff.symm.trans (diagonal_zero other_stable other_reads).symm

theorem collatz_iff_bulk :
    (∀ n : ℕ, n > 0 → ∃ k : ℕ, collatzStep^[k] n = 1) ↔
      Tendsto (fun N => estimate MissesAt N N N.sqrt) atTop (𝓝 0) := by
  have s : Stable (fun x => ¬ One x) := fun x => not_congr (one_stable x)
  rw [diagonal_zero s misses_reads]
  simp only [One,not_not]

end CollatzConjecture.Ceiling

/-!
# Three events in a single distribution

An event determined by the two eventual classes has zero limiting mass
iff there is no positive pair realizing it. This uses the community's
positive predecessor theorem. We give separate tests for each open step
as well as one for the full conjecture. The values are unknown.
-/

namespace CollatzConjecture.Ceiling
open Filter Topology Finset
open scoped Classical

variable {x y a b : ℕ} {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → Prop}

theorem common_nonempty : (Common x y).Nonempty ↔ Same x y := by
  constructor
  · rintro ⟨_,⟨i,u⟩,j,v⟩
    exact Same.iff_paths.mpr ⟨i,j,u.trans v.symm⟩
  intro s
  obtain ⟨i,j,e⟩ := Same.iff_paths.mp s
  exact ⟨_,⟨i,rfl⟩,j,e.symm⟩

theorem common_infinite : (Common x y).Infinite ↔ ShareRay x y := by
  constructor
  · intro h
    refine ⟨common_nonempty.mp h.nonempty,?_⟩
    rintro ⟨B,hb⟩
    refine h.not_bddAbove ⟨B,fun z hz => ?_⟩
    obtain ⟨i,rfl⟩ := hz.1
    exact hb i
  intro h f
  obtain ⟨B,hb⟩ := f.bddAbove
  obtain ⟨z,hz,p,q⟩ := h.high B
  exact hz.not_ge (hb (show z ∈ Common x y from ⟨p,q⟩))

def FiniteAway (s : Set ℕ) := s.Nonempty ∧ s.Finite ∧ 1 ∉ s

theorem same_ancestor (h : reachesTarget a x) : Same x a := by
  obtain ⟨i,rfl⟩ := h
  exact Same.iff_paths.mpr ⟨i,0,rfl⟩

theorem same_one (h : Same x y) : One x ↔ One y := by
  obtain ⟨i,j,e⟩ := Same.iff_paths.mp h
  rw [one_stable.iter x i,one_stable.iter y j,e]

theorem common_away : FiniteAway (Common x y) ↔ Same x y ∧ Other x := by
  have b : (Common x y).Finite ↔ ¬ ShareRay x y := by rw [← common_infinite,Set.not_infinite]
  have o : 1 ∈ Common x y ↔ One x ∧ One y := Iff.rfl
  rw [FiniteAway,common_nonempty,b,o]
  constructor
  · rintro ⟨s,u,v⟩
    exact ⟨s,Classical.byContradiction fun q => u ⟨s,q⟩,fun p => v ⟨p,(same_one s).mp p⟩⟩
  exact fun ⟨s,p,q⟩ => ⟨s,fun v => v.2 p,fun v => q v.1⟩

/-- A positive answer survives cutting either finite prefix, in both
directions. Arbitrary events on the whole intersection need not do so. -/
def ClassEvent (Q : Set ℕ → Prop) := ∀ {x y a b}, reachesTarget a x → reachesTarget b y →
  (Q (Common x y) ↔ Q (Common a b))

lemma same_cut (u : reachesTarget a x) (v : reachesTarget b y) : Same x y ↔ Same a b := by
  have p := same_ancestor u
  have q := same_ancestor v
  exact ⟨fun s => p.symm.trans (s.trans q),fun s => p.trans (s.trans q.symm)⟩

theorem infinite_class : ClassEvent Set.Infinite := by
  intro x y a b u v
  rw [common_infinite,common_infinite,ShareRay,ShareRay,same_cut u v,ancestor_bounded u]

theorem away_class : ClassEvent FiniteAway := by
  intro x y a b u v
  rw [common_away,common_away,Other,Other,same_cut u v,ancestor_bounded u,same_one (same_ancestor u)]

theorem empty_class : ClassEvent (· = ∅) := by
  intro x y a b u v
  change Common x y = ∅ ↔ Common a b = ∅
  rw [← Set.not_nonempty_iff_eq_empty,← Set.not_nonempty_iff_eq_empty,
    common_nonempty,common_nonempty,same_cut u v]

theorem CommonLaw.positive_rectangle (h : CommonLaw μ) (ha : 0 < a) (hu : ¬3 ∣ a)
    (hb : 0 < b) (hv : ¬3 ∣ b)
    (s : ∀ x y, reachesTarget a x → reachesTarget b y → Q (Common x y)) : 0 < μ Q := by
  obtain ⟨c,hc,B,p⟩ := positiveUnitPredecessorMass_fromMazur a ha hu
  obtain ⟨d,hd,D,q⟩ := positiveUnitPredecessorMass_fromMazur b hb hv
  refine lt_of_lt_of_le (mul_pos hc hd) (ge_of_tendsto (h.at_event Q) ?_)
  filter_upwards [eventually_ge_atTop (max B D)] with N hn
  have j := p N (by omega)
  refine (mul_le_mul j (q N (by omega)) hd.le (hc.le.trans j)).trans ?_
  unfold predecessorFraction
  rw [← pairFraction_rect]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact sum_le_sum fun _ _ => positiveStartsFraction_mono (fun _ t => s _ _ t.1 t.2) _

theorem CommonLaw.null_event (h : CommonLaw μ)
    (g : ∀ x y : ℕ, 0 < x → 0 < y → ¬Q (Common x y)) : μ Q = 0 := by
  refine tendsto_nhds_unique (h.at_event Q) (tendsto_const_nhds.congr ?_)
  intro N
  rw [observation,pair_sum,sum_eq_zero,zero_div]
  intro p _
  exact ite_eq_right (g _ _ (Nat.succ_pos p.1) (Nat.succ_pos p.2))

lemma some_unit (hx : 0 < x) : ∃ a : ℕ, 0 < a ∧ ¬3 ∣ a ∧ reachesTarget a x := by
  by_cases h : ReachesOne x
  · exact ⟨1,by decide,by decide,h⟩
  obtain ⟨a,r,u,t,_⟩ := exists_bad_unit_of_not_reachesOne hx h
  exact ⟨a,r,u,t⟩

theorem CommonLaw.class_zero (h : CommonLaw μ) (e : ClassEvent Q) :
    μ Q = 0 ↔ ∀ x y : ℕ, 0 < x → 0 < y → ¬Q (Common x y) := by
  refine ⟨fun z x y hx hy g => ?_,h.null_event⟩
  obtain ⟨a,ha,hu,p⟩ := some_unit hx
  obtain ⟨b,hb,hv,q⟩ := some_unit hy
  exact (h.positive_rectangle ha hu hb hv (Q:=Q)
    (fun _ _ u v => (e u v).mpr ((e p q).mp g))).ne' z

theorem CommonLaw.infinite_zero (h : CommonLaw μ) :
    μ Set.Infinite = 0 ↔ NoDivergentOrbit := by
  rw [h.class_zero infinite_class]
  constructor
  · intro t x hx
    by_contra v
    exact t x x hx hx (common_infinite.mpr ⟨Same.refl x,v⟩)
  exact fun t x _ hx _ p => (common_infinite.mp p).2 (t x hx)

theorem CommonLaw.away_zero (h : CommonLaw μ) :
    μ FiniteAway = 0 ↔ NoNontrivialCycle := by
  rw [h.class_zero away_class,← no_other_iff]
  exact ⟨fun t x hx p => t x x hx hx (common_away.mpr ⟨Same.refl x,p⟩),
    fun t x _ hx _ p => t x hx (common_away.mp p).2⟩

theorem CommonLaw.empty_zero (h : CommonLaw μ) :
    μ (· = ∅) = 0 ↔ ∀ n : ℕ, 0 < n → ∃ k : ℕ, collatzStep^[k] n = 1 := by
  rw [h.class_zero empty_class]
  constructor
  · intro t x hx
    have s := common_nonempty.mp (Set.nonempty_iff_ne_empty.mpr (t x 1 hx (by decide)))
    exact (same_one s).mpr ⟨0,rfl⟩
  exact fun t x y hx hy => Set.nonempty_iff_ne_empty.mp
    (show (Common x y).Nonempty from ⟨1,t x hx,t y hy⟩)

end CollatzConjecture.Ceiling

/-!
# The shared last-exit tests have the same unconditional limit

The common value is the probability of an infinite intersection in
the limiting law. There is no prescribed relation between the
sample size, exit height and landing cutoff. The lookahead is free.
-/

namespace CollatzConjecture.Ceiling
open Finset
open scoped Classical

variable {μ : (Set ℕ → Prop) → ℝ}

theorem CommonLaw.raw_limit (g : CommonLaw μ) (ε : ℝ) (he : 0 < ε) :
    ∃ B, ∀ N ≥ B, ∀ X ≥ B, ∀ L,
      |sharedExitFraction X L N - μ Set.Infinite| ≤ ε := by
  obtain ⟨A,p⟩ := last_exit_matrix (ε/2) (half_pos he)
  obtain ⟨C,u⟩ := g (ε/2) (half_pos he)
  refine ⟨max A C,fun N hn X hx L => ?_⟩
  have b : |sharedExitFraction X L N - observation N Set.Infinite| ≤ ε/2 := by
    refine pair_error (P:=sharesExitCandidate X L) (Q:=fun x y => (Common x y).Infinite)
      (half_pos he).le (p N) ?_
    intro x h y k q
    rw [common_infinite]
    by_contra v
    exact q (mem_filter.mpr ⟨mem_product.mpr ⟨h,k⟩,X,(le_max_left ..).trans hx,L,v⟩)
  exact (abs_sub_le _ (observation N Set.Infinite) _).trans
    ((add_le_add b (u N ((le_max_right ..).trans hn) Set.Infinite)).trans_eq (add_halves ε))

theorem CommonLaw.after_limit (g : CommonLaw μ) (ε : ℝ) (he : 0 < ε) :
    ∃ B, ∀ N ≥ B, ∀ X ≥ B, ∀ R ≥ B, ∀ L,
      |sharedExitAfterLowFraction R X L N - μ Set.Infinite| ≤ ε := by
  obtain ⟨A,p⟩ := after_low_gap (ε/2) (half_pos he)
  obtain ⟨C,u⟩ := g.raw_limit (ε/2) (half_pos he)
  refine ⟨max A C,fun N hn X hx R hr L => ?_⟩
  obtain ⟨h,b⟩ := p R (by omega) N (by omega) X L
  have a := u N (by omega) X (by omega) L
  rw [abs_le] at a ⊢
  constructor <;> linarith [a.1,a.2]

end CollatzConjecture.Ceiling

/-!
# Two different entrances forced by a nontrivial cycle

At a least cycle value m > 1, the next odd state t is exactly (3m+1)/2.
For each u in {m,t}, the other predecessor of F u is 2(3u+1), a unit
outside the cycle. Every pair of predecessors from these different
entrances has a purely periodic intersection.
-/

namespace CollatzConjecture.Ceiling
open scoped Classical

variable {x y a b z u v : ℕ}

def Cyclic (x : ℕ) := ∃ p : ℕ, 0 < p ∧ collatzStep^[p] x = x

theorem Cyclic.forward (h : Cyclic x) (q : reachesTarget z x) : Cyclic z := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨j,rfl⟩ := q
  exact ⟨p,hp,by rw [← Function.iterate_add_apply, Nat.add_comm,
    Function.iterate_add_apply,e]⟩

theorem Cyclic.bounded (h : Cyclic x) : Bounded x := by
  obtain ⟨p,hp,e⟩ := h
  exact orbit_bounded_of_repeat (f:=collatzStep) (i:=0) (j:=p) (a:=x) hp e.symm

theorem Cyclic.injective (h : Cyclic x) (k : Cyclic y)
    (e : collatzStep x = collatzStep y) : x = y := by
  obtain ⟨p,hp,u⟩ := h
  obtain ⟨q,hq,v⟩ := k
  have a : Function.IsPeriodicPt collatzStep p x := u
  have b : Function.IsPeriodicPt collatzStep q y := v
  have c := (a.mul_const q).eq
  have d := (b.mul_const p).eq
  rw [Nat.mul_comm q p] at d
  have j : 0 < p*q := Nat.mul_pos hp hq
  have g : collatzStep^[p*q] x = collatzStep^[p*q] y := by
    obtain ⟨i,f⟩ := Nat.exists_eq_succ_of_ne_zero j.ne'
    rw [f,Function.iterate_succ_apply,Function.iterate_succ_apply,e]
  exact c.symm.trans (g.trans d)

theorem ordered_hits (p : reachesTarget a x) (q : reachesTarget b x) :
    reachesTarget b a ∨ reachesTarget a b := by
  obtain ⟨i,rfl⟩ := p
  obtain ⟨j,rfl⟩ := q
  rcases le_total i j with u | u
  · exact Or.inl ⟨j-i,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel u]⟩
  exact Or.inr ⟨i-j,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel u]⟩

def Door (a : ℕ) := ¬ Cyclic a ∧ Cyclic (collatzStep a)

theorem Door.next (p : Door a) (q : reachesTarget z a) (h : a ≠ z) : Cyclic z := by
  obtain ⟨i,rfl⟩ := q
  cases i with
  | zero => exact (h rfl).elim
  | succ i => exact p.2.forward ⟨i,(Function.iterate_succ_apply ..).symm⟩

theorem Door.before (p : Door a) (g : reachesTarget a x) (w : reachesTarget z x)
    (n : ¬ Cyclic z) : reachesTarget a z := by
  rcases ordered_hits g w with q | q
  · by_cases e : a = z
    · exact ⟨0,e.symm⟩
    exact (n (p.next q e)).elim
  exact q

theorem Door.common (p : Door a) (q : Door b) (e : a ≠ b)
    (g : reachesTarget a x) (h : reachesTarget b y) :
    ∀ z ∈ Common x y, Cyclic z := by
  intro z hz
  by_contra v
  rcases ordered_hits (p.before g hz.1 v) (q.before h hz.2 v) with f | f
  · exact q.1 (p.next f e)
  exact p.1 (q.next f e.symm)

def entrance (u : ℕ) := 2*(3*u+1)

theorem entrance_step (p : Odd u) : collatzStep (entrance u) = collatzStep u := by
  have h : Even (entrance u) := ⟨3*u+1,by unfold entrance;omega⟩
  rw [collatzStep,ite_eq_left h,collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr p)]
  unfold entrance
  omega

theorem Cyclic.door (h : Cyclic u) (p : Odd u) : Door (entrance u) := by
  have a := entrance_step p
  refine ⟨fun q => ?_,h.forward ⟨1,a.symm⟩⟩
  have e := q.injective h a
  unfold entrance at e
  omega

/-- Two consecutive odd states on the same putative nontrivial cycle. -/
theorem two_cycle_odds (h : ¬NoNontrivialCycle) :
    ∃ m t, 1 < m ∧ m < t ∧ Odd m ∧ Odd t ∧ Cyclic m ∧
      collatzStep^[2] m = t ∧ 2*t = 3*m+1 := by
  rw [← no_other_iff] at h
  push Not at h
  obtain ⟨n,hn,⟨_,f⟩,g⟩ := h
  obtain ⟨j,p,hp,u⟩ := exists_periodic_of_bounded f
  let r := collatzStep^[j] n
  have c : Cyclic r := ⟨p,hp,u⟩
  have s : ∃ a : ℕ, reachesTarget a r := ⟨r,0,rfl⟩
  let m := Nat.find s
  have w : reachesTarget m r := Nat.find_spec s
  have v : reachesTarget m n := follows ⟨j,rfl⟩ w
  have low {a} (z : reachesTarget a m) : m ≤ a := Nat.find_min' s (follows w z)
  have f1 : 1 < m := by
    obtain ⟨i,hi⟩ := v
    have e := iterate_collatzStep_pos hn i
    have no : collatzStep^[i] n ≠ 1 := fun t => g ⟨i,t⟩
    omega
  have o : Odd m := by
    rw [← Nat.not_even_iff_odd]
    intro ev
    have e : m ≤ collatzStep m := low ⟨1,rfl⟩
    rw [collatzStep,ite_eq_left ev] at e
    omega
  let t := collatzStep^[2] m
  have eq : 2*t = 3*m+1 := by
    change 2*collatzStep (collatzStep m) = _
    have ev := ((show Odd 3 by decide).mul o).add_one
    rw [show collatzStep m = 3*m+1 from ite_eq_right (Nat.not_even_iff_odd.mpr o),
      collatzStep,ite_eq_left ev,Nat.mul_div_cancel' (even_iff_two_dvd.mp ev)]
  have uo : Odd t := by
    rw [← Nat.not_even_iff_odd]
    intro ev
    have e : m ≤ collatzStep t := low ⟨3,rfl⟩
    rw [collatzStep,ite_eq_left ev] at e
    omega
  exact ⟨m,t,f1,by omega,o,uo,c.forward w,rfl,eq⟩

theorem two_doors (h : ¬NoNontrivialCycle) :
    ∃ a b, 0 < a ∧ ¬3 ∣ a ∧ 0 < b ∧ ¬3 ∣ b ∧
      Door a ∧ Door b ∧ a ≠ b ∧ Same a b := by
  obtain ⟨m,t,_,mt,o,d,p,q,_⟩ := two_cycle_odds h
  have u := p.door o
  have v := (p.forward ⟨2,q⟩).door d
  have x : Same (entrance m) m := Same.iff_paths.mpr ⟨1,1,entrance_step o⟩
  have y : Same t (entrance t) := Same.iff_paths.mpr ⟨1,1,(entrance_step d).symm⟩
  refine ⟨entrance m,entrance t,?_,?_,?_,?_,u,v,?_,
    x.trans ((same_ancestor ⟨2,q⟩).trans y)⟩ <;> unfold entrance <;> omega

end CollatzConjecture.Ceiling

/-!
# The sharp error in the whole-intersection matrix

One test attains the largest discrepancy. Every changed successful pair
moves into the set of whole tails generated by low odd states. A pair
already giving such a tail is unchanged. Failed landings are accounted
for even when the finite matrix has total mass strictly less than one.
-/

namespace CollatzConjecture.Ceiling
open Finset
open scoped Classical

variable {R x y a b z : ℕ} {Q : Set ℕ → Prop}

def Generated (R : ℕ) (s : Set ℕ) : Prop :=
  ∃ z, z ≤ R ∧ Odd z ∧ s = {v | reachesTarget v z}

def Unchanged (R x y : ℕ) := ∃ a b, Land R a x ∧ Land R b y ∧
  Common x y = Common a b

theorem land_before (l : z ≤ R) (o : Odd z) (p : reachesTarget z x) :
    ∃ a, Land R a x ∧ reachesTarget z a := by
  obtain ⟨i,rfl⟩ := p
  have t : ∃ j, collatzStep^[j] x ≤ R ∧ Odd (collatzStep^[j] x) := ⟨i,l,o⟩
  have h := Nat.find_min' t (show collatzStep^[i] x ≤ R ∧ Odd (collatzStep^[i] x) from ⟨l,o⟩)
  exact ⟨_,cell_iff.mpr ⟨Nat.find t,rfl,(Nat.find_spec t).1,(Nat.find_spec t).2,
    fun _ hj => Nat.find_min t hj⟩,i-Nat.find t,by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel h]⟩

theorem Land.unique (p : Land R a x) (q : Land R b x) : a = b :=
  Option.some.inj (Eq.trans (Eq.symm p) q)

theorem Land.sub (p : Land R a x) (q : Land R b y) : Common a b ⊆ Common x y :=
  fun _ h => ⟨follows (firstOddLanding_some_spec p).2.2 h.1,
    follows (firstOddLanding_some_spec q).2.2 h.2⟩

theorem Generated.fixed (h : Generated R (Common x y)) : Unchanged R x y := by
  obtain ⟨z,l,o,e⟩ := h
  have t : z ∈ Common x y := by rw [e];exact ⟨0,rfl⟩
  obtain ⟨a,p,u⟩ := land_before l o t.1
  obtain ⟨b,q,v⟩ := land_before l o t.2
  refine ⟨a,b,p,q,Set.Subset.antisymm ?_ (p.sub q)⟩
  rw [e]
  exact fun _ s => ⟨follows u s,follows v s⟩

theorem Land.lost (p : Land R a x) (q : Land R b y)
    (u : reachesTarget z x) (v : reachesTarget z y) (m : ¬ reachesTarget z a) :
    Generated R (Common a b) := by
  obtain ⟨l,o,k⟩ := firstOddLanding_some_spec p
  have s := (ordered_hits k u).resolve_left m
  obtain ⟨d,r,t⟩ := land_before l o (follows v s)
  have f : reachesTarget a b := (r.unique q) ▸ t
  exact ⟨a,l,o,Set.ext fun _ => ⟨fun h => h.1,fun h => ⟨h,follows f h⟩⟩⟩

theorem generated_after (p : Land R a x) (q : Land R b y) (h : ¬Unchanged R x y) :
    Generated R (Common a b) := by
  by_contra v
  refine h ⟨a,b,p,q,Set.Subset.antisymm ?_ (p.sub q)⟩
  intro z hz
  have g : ¬Generated R (Common b a) := by
    rw [show Common b a = Common a b from Set.ext fun _ => and_comm]
    exact v
  exact ⟨Classical.byContradiction fun m => v (p.lost q hz.1 hz.2 m),
    Classical.byContradiction fun m => g (q.lost p hz.2 hz.1 m)⟩

theorem test_through (p : Land R a x) (q : Land R b y) : Through R Q x y ↔ Q (Common a b) := by
  constructor
  · rintro ⟨⟨c,d⟩,e,u,v⟩
    have r : c = a := u.unique p
    have t : d = b := v.unique q
    subst c d
    exact (mem_filter.mp e).2
  intro h
  have l := (firstOddLanding_some_spec p).1
  have r := (firstOddLanding_some_spec q).1
  exact ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr l),
    mem_range.mpr (Nat.lt_succ_iff.mpr r)⟩,h⟩,p,q⟩

def sharpTest (R : ℕ) (s : Set ℕ) := ¬ Generated R s

theorem sharp_pointwise (R x y : ℕ) :
    bit (sharpTest R (Common x y)) - bit (Through R (sharpTest R) x y) =
      bit (¬Unchanged R x y) := by
  by_cases h : Unchanged R x y
  · obtain ⟨a,b,p,q,e⟩ := h
    have w : Unchanged R x y := ⟨a,b,p,q,e⟩
    rw [bit,bit,bit,ite_eq_right (not_not.mpr w),e]
    simp only [test_through p q,sub_self]
  have no : ¬Through R (sharpTest R) x y := by
    rintro ⟨⟨a,b⟩,e,p,q⟩
    exact (mem_filter.mp e).2 (generated_after p q h)
  have t : sharpTest R (Common x y) := fun j => h j.fixed
  simp only [bit,ite_eq_left t,ite_eq_right no,ite_eq_left h,sub_zero]

theorem test_pointwise (R x y : ℕ) (Q : Set ℕ → Prop) :
    |bit (Q (Common x y)) - bit (Through R Q x y)| ≤ bit (¬Unchanged R x y) := by
  by_cases h : Unchanged R x y
  · obtain ⟨a,b,p,q,e⟩ := h
    have u : Through R Q x y ↔ Q (Common x y) := by rw [test_through p q,e]
    simp only [bit,u,sub_self,abs_zero]
    split <;> norm_num
  rw [show bit (¬Unchanged R x y) = 1 from ite_eq_left h]
  unfold bit
  split_ifs <;> norm_num

theorem sharp_error (N R : ℕ) :
    observation N (sharpTest R) - readMatrix R (sharpTest R) (cell R N) =
      pairFraction (fun x y => ¬Unchanged R x y) N ∧
    ∀ Q : Set ℕ → Prop, |observation N Q - readMatrix R Q (cell R N)| ≤
      pairFraction (fun x y => ¬Unchanged R x y) N := by
  constructor
  · rw [observation,← through_exact,pair_sum,pair_sum,pair_sum,← sub_div,← sum_sub_distrib]
    exact congrArg (· / (N:ℝ)^2) (sum_congr rfl fun _ _ => sharp_pointwise ..)
  intro Q
  rw [observation,← through_exact,pair_sum,pair_sum,pair_sum,← sub_div,abs_div,
    abs_of_nonneg (sq_nonneg (N:ℝ)),← sum_sub_distrib]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun _ _ => test_pointwise ..)) (sq_nonneg _)

end CollatzConjecture.Ceiling

/-!
# Detecting the two open steps without naming the target in the event

On the entire shared set, test whether the ordinary successor is injective.
A nonempty finite injective intersection is a cycle. Two different entrances
into a wrong cycle force positive mass for this event. Conversely the
standard cycle has just one entrance from outside, through 8.
-/

namespace CollatzConjecture.Ceiling
open Filter Finset
open scoped Classical

variable {x y a b R S : ℕ} {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → Prop}

def NoFork (s : Set ℕ) := Set.InjOn collatzStep s

def BareCycle (s : Set ℕ) := s.Nonempty ∧ s.Finite ∧ NoFork s

theorem Door.bare (p : Door a) (q : Door b) (e : a ≠ b) (u : Same a b)
    (g : reachesTarget a x) (h : reachesTarget b y) : BareCycle (Common x y) := by
  have bounded : Bounded x := (ancestor_bounded (follows g ⟨1,rfl⟩)).mpr p.2.bounded
  have all := p.common q e g h
  exact ⟨common_nonempty.mpr ((same_cut g h).mpr u),
    Set.not_infinite.mp fun v => (common_infinite.mp v).2 bounded,
    fun _ i _ j => (all _ i).injective (all _ j)⟩

theorem CommonLaw.bad_cycle (h : CommonLaw μ) (bad : ¬NoNontrivialCycle) :
    0 < μ BareCycle := by
  obtain ⟨a,b,ha,ua,hb,ub,p,q,e,u⟩ := two_doors bad
  exact h.positive_rectangle ha ua hb ub (fun _ _ g k => p.bare q e u g k)

theorem CutPair.unrelated (p : CutPair R S x y) :
    ¬reachesTarget x y ∧ ¬reachesTarget y x := by
  obtain ⟨i,j,_,_,h⟩ := p
  constructor
  · rintro ⟨k,e⟩
    exact (Nat.not_lt_zero i) (h 0 k e.symm).1
  rintro ⟨k,e⟩
  exact (Nat.not_lt_zero j) (h k 0 e).2

/-- Comparable starts can be discarded. This bound uses the same
exceptional set as the stronger common-tail theorem. -/
theorem CommonLaw.null_off_chain (h : CommonLaw μ)
    (t : ∀ x y, 0 < x → 0 < y → ¬ reachesTarget x y → ¬ reachesTarget y x →
      ¬Q (Common x y)) : μ Q = 0 := by
  apply tendsto_nhds_unique (h.at_event Q)
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨B,hb⟩ := common_tails (ε/2) (half_pos he)
  refine ⟨B,fun N hn => ?_⟩
  obtain ⟨E,hE,w⟩ := hb N hn
  have zero : pairFraction (fun _ _ => False) N = 0 := by
    simp [pairFraction,positiveStartsFraction]
  rw [Real.dist_eq,← zero]
  refine lt_of_le_of_lt (pair_error (P:=fun x y => Q (Common x y))
    (Q:=fun _ _ => False) (half_pos he).le hE ?_) (half_lt_self he)
  intro x hx y hy k
  obtain ⟨f,g⟩ := (w x hx y hy k B le_rfl B le_rfl).unrelated
  exact iff_false_intro (t _ _ (mem_Icc.mp hx).1 (mem_Icc.mp hy).1 f g)

lemma predecessors_cycle {n : ℕ}
    (h : collatzStep n = 1 ∨ collatzStep n = 2 ∨ collatzStep n = 4) :
    n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
  by_cases p : Even n
  · have a : collatzStep n = n/2 := ite_eq_left p
    obtain ⟨k,d⟩ := p
    omega
  · have a : collatzStep n = 3*n+1 := ite_eq_right p
    obtain ⟨k,d⟩ := Nat.not_even_iff_odd.mp p
    omega

lemma path_eight (o : One x) : reachesTarget x 1 ∨ reachesTarget 8 x := by
  obtain ⟨i,hi⟩ := o
  induction i generalizing x with
  | zero => exact Or.inl ⟨0,hi.symm⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply] at hi
    rcases ih hi with ⟨j,e⟩ | b
    · have h : x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8 := by
        apply predecessors_cycle
        rw [← e]
        exact iterate_one_mem j
      rcases h with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨0,rfl⟩
      · exact Or.inl ⟨2,by decide⟩
      · exact Or.inl ⟨1,by decide⟩
      exact Or.inr ⟨0,rfl⟩
    exact Or.inr (follows ⟨1,rfl⟩ b)

theorem target_fork (p : One x) (q : One y)
    (u : ¬reachesTarget x y) (v : ¬reachesTarget y x) : ¬NoFork (Common x y) := by
  have a := (path_eight p).resolve_left (fun g => u (follows q g))
  have b := (path_eight q).resolve_left (fun g => v (follows p g))
  intro e
  exact (show (8:ℕ) ≠ 1 by decide) (e (show 8 ∈ Common x y from ⟨a,b⟩)
    (show 1 ∈ Common x y from ⟨p,q⟩) (by decide))

theorem CommonLaw.bare_zero (h : CommonLaw μ) :
    μ BareCycle = 0 ↔ NoNontrivialCycle := by
  refine ⟨fun z => Classical.byContradiction fun g => (h.bad_cycle g).ne' z,fun g => ?_⟩
  apply h.null_off_chain
  rintro x y hx _ u v ⟨a,b,t⟩
  have s := common_nonempty.mp a
  have k : Bounded x := Classical.byContradiction (fun n => (common_infinite.mpr ⟨s,n⟩) b)
  have f : One x := Classical.byContradiction fun n => no_other_iff.mpr g x hx ⟨k,n⟩
  exact target_fork f ((same_one s).mp f) u v t

theorem CommonLaw.monotone (h : CommonLaw μ) {A B : Set ℕ → Prop}
    (p : ∀ s, A s → B s) : μ A ≤ μ B := by
  refine le_of_tendsto_of_tendsto (h.at_event A) (h.at_event B) ?_
  filter_upwards with N
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact sum_le_sum (fun _ _ => positiveStartsFraction_mono (fun _ q => p _ q) _)

theorem CommonLaw.noFork_zero (h : CommonLaw μ) : μ NoFork = 0 ↔
    ∀ x : ℕ, 0 < x → ∃ k : ℕ, collatzStep^[k] x = 1 := by
  constructor
  · intro z
    apply h.empty_zero.mp
    have le : μ (· = ∅) ≤ μ NoFork := h.monotone (by
      rintro s (rfl : s = ∅)
      exact Set.injOn_empty _)
    have ge : μ (fun _ => False) ≤ μ (· = ∅) := h.monotone (fun _ g => g.elim)
    rw [h.null_event (fun _ _ _ _ => id)] at ge
    exact le_antisymm (le.trans_eq z) ge
  intro t
  exact h.null_off_chain fun x y hx hy => target_fork (t x hx) (t y hy)

end CollatzConjecture.Ceiling
