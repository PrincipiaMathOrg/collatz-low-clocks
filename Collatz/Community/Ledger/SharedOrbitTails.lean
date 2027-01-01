import Collatz.Community.Ledger.UniformOddTargetLimits
import Collatz.Community.Ledger.FiniteCeilingMeetings
import Collatz.Ledger.ExitSharedMass
import Collatz.Ledger.ExitLowLanding
import Collatz.Ledger.MazurPredecessorDensity

/-
Deleting both initial paths and taking the law of the whole intersection.

Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Built on Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
in the relevant sections. No assertion of either open step.
-/

/-!
# Large predecessor sets and pairs meeting high on the actual orbit

For every tolerance there is a finite list of orbits containing every
target of large predecessor mass, at every sample size. Above a further
cutoff all such targets are unbounded. The cutoff is not effective.
-/

namespace CollatzConjecture.Ceiling
open FirstExitPredecessors Finset
open scoped Classical

variable {x y z a i j N : ℕ}

theorem follows (h : reachesTarget z x) (g : reachesTarget y z) : reachesTarget y x := by
  obtain ⟨i,e⟩ := h
  obtain ⟨j,f⟩ := g
  exact ⟨j+i,by rwa [Function.iterate_add_apply,e]⟩

theorem ancestor_bounded (h : reachesTarget z x) : Bounded x ↔ Bounded z := by
  obtain ⟨i,e⟩ := h
  constructor
  · rintro ⟨K,b⟩
    exact ⟨K,fun j => by rw [← e,← Function.iterate_add_apply];apply b⟩
  rintro ⟨K,b⟩
  let m := (range i).sup (fun j => collatzStep^[j] x)
  refine ⟨max m K,fun j => ?_⟩
  rcases lt_or_ge j i with lt | ge
  · exact (le_sup (s:=range i) (f:=fun a => collatzStep^[a] x)
      (mem_range.mpr lt)).trans (le_max_left ..)
  have f := b (j-i)
  rw [← e,← Function.iterate_add_apply,Nat.sub_add_cancel ge] at f
  exact f.trans (le_max_right ..)

noncomputable def past (N z : ℕ) := (Icc 1 N).filter (reachesTarget z)

/-- The target, as well as the sample size, can be chosen after R. -/
theorem finite_origins (ε : ℝ) (he : 0 < ε) : ∃ R, ∀ N z,
    ε*N < ((past N z).card:ℝ) → ∃ a ≤ R, reachesTarget z a := by
  obtain ⟨R,b⟩ := guarded_all ε he
  refine ⟨R,fun N z h => ?_⟩
  by_contra! no
  have big : R < z := by
    by_contra! q
    exact no z q ⟨0,rfl⟩
  refine h.not_ge ((Nat.cast_le.mpr (card_le_card ?_)).trans (b R le_rfl z big N))
  intro x hx
  obtain ⟨m,i,e⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨m,i,e,fun j hj => ?_⟩
  by_contra! v
  exact no _ v ⟨i-j,by rwa [← Function.iterate_add_apply,Nat.sub_add_cancel hj]⟩

theorem bounded_high (ε : ℝ) (he : 0 < ε) : ∃ B, ∀ N z,
    B < z → Bounded z → ((past N z).card:ℝ) ≤ ε*N := by
  obtain ⟨R,p⟩ := finite_origins ε he
  obtain ⟨B,h⟩ := finite_decisions R
  refine ⟨B,fun N z bz b => ?_⟩
  by_contra! c
  obtain ⟨a,ha,u⟩ := p _ _ c
  have v := (h B le_rfl).2.1 a ha ((ancestor_bounded u).mpr b)
  obtain ⟨j,rfl⟩ := u
  exact bz.not_ge (v j)

def HighJoin (B x y : ℕ) : Prop :=
  ∃ z > B, reachesTarget z x ∧ reachesTarget z y

def ShareRay (x y : ℕ) : Prop := Same x y ∧ ¬ Bounded x

theorem HighJoin.same {B : ℕ} (h : HighJoin B x y) : Same x y := by
  obtain ⟨_,_,⟨i,hi⟩,j,hj⟩ := h
  exact Same.iff_paths.mpr ⟨i,j,hi.trans hj.symm⟩

theorem ShareRay.high (h : ShareRay x y) (B : ℕ) : HighJoin B x y := by
  obtain ⟨i,j,q⟩ := Same.iff_paths.mp h.1
  let a := collatzStep^[i] x
  have u : reachesTarget a x := ⟨i,rfl⟩
  have v : reachesTarget a y := ⟨j,q.symm⟩
  have l : ¬ Stays B a := fun g => h.2 ((ancestor_bounded u).mpr ⟨B,g⟩)
  unfold Stays at l
  push Not at l
  obtain ⟨k,m⟩ := l
  exact ⟨_,m,follows u ⟨k,rfl⟩,follows v ⟨k,rfl⟩⟩

/-- Select the last among finitely many witnessed meetings on the fixed
row. Every previously met partner reaches that same state. -/
theorem high_rows (ε : ℝ) (he : 0 < ε) : ∃ B, ∀ N x,
    (((Icc 1 N).filter (fun y => HighJoin B x y ∧ Bounded x)).card:ℝ) ≤ ε*N := by
  obtain ⟨B,h⟩ := bounded_high ε he
  refine ⟨B,fun N x => ?_⟩
  let A := (Icc 1 N).filter fun y => HighJoin B x y ∧ Bounded x
  change (A.card:ℝ) ≤ _
  rcases A.eq_empty_or_nonempty with q | q
  · rw [q,card_empty,Nat.cast_zero];positivity
  have s (y) (hy : y ∈ A) :
      ∃ i, B < collatzStep^[i] x ∧ Bounded x ∧ reachesTarget (collatzStep^[i] x) y := by
    obtain ⟨_,⟨z,hz,⟨i,rfl⟩,p⟩,b⟩ := mem_filter.mp hy
    exact ⟨i,hz,b,p⟩
  obtain ⟨i,⟨_,_,hi,b,_⟩,m⟩ := top_witness q _ s
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans
    (h N _ hi ((ancestor_bounded (x:=x) ⟨i,rfl⟩).mp b))
  intro y hy
  obtain ⟨j,hj,_,_,p⟩ := m _ hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).1,
    follows p ⟨i-j,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel hj]⟩⟩

/-- A common high state estimates true agreement on unbounded tails.
One exceptional list per row works for all larger cutoffs. -/
theorem high_relation (ε : ℝ) (he : 0 < ε) : ∃ B, ∀ N x,
    (((Icc 1 N).filter (fun y => ∃ M ≥ B, ¬ (HighJoin M x y ↔ ShareRay x y))).card:ℝ)
      ≤ ε*N := by
  obtain ⟨B,h⟩ := high_rows ε he
  refine ⟨B,fun N x => (Nat.cast_le.mpr (card_le_card ?_)).trans (h N x)⟩
  intro y hy
  obtain ⟨m,M,hm,v⟩ := mem_filter.mp hy
  have p : HighJoin M x y := by
    by_contra q
    exact v ⟨fun g => (q g).elim,fun g => g.high M⟩
  have b : Bounded x := by
    by_contra q
    exact v ⟨fun _ => ⟨p.same,q⟩,fun _ => p⟩
  obtain ⟨z,bz,u,r⟩ := p
  exact mem_filter.mpr ⟨m,⟨z,hm.trans_lt bz,u,r⟩,b⟩

end CollatzConjecture.Ceiling

/-!
# The community's shared exit candidates over all large heights and lookaheads

A true unbounded meeting gives a common last exit above every sufficiently
high cutoff. Occasional false positives on bounded orbits have small mass
even after union over cutoffs, independent of the number of starts.
-/

namespace CollatzConjecture.Ceiling
open FirstExitPredecessors Finset
open scoped Classical

variable {N B X L Y x y a b z : ℕ}

def ReturnsLow (Y x : ℕ) := ∃ i, collatzStep^[i] x ≤ Y

theorem share_last (hX : 0 < X) (hz : z ≤ X) (vx : reachesTarget z x)
    (vy : reachesTarget z y) (hu : ¬ Bounded x) (L : ℕ) :
    sharesExitCandidate X L x y := by
  have nb : ¬ Bounded z := mt (ancestor_bounded vx).mpr hu
  unfold Bounded Stays at nb
  push Not at nb
  obtain ⟨i,hi,last⟩ := exists_last_visit_of_unbounded hz nb
  have c := exitCandidate_of_lastExit hX hi (fun k => by
    rw [← Function.iterate_add_apply]
    apply last
    omega) L
  exact ⟨_,c,follows vx ⟨i,rfl⟩,follows vy ⟨i,rfl⟩⟩

theorem low_to_exit (hX : 0 < X) (h : ∀ a ≤ Y, ∀ b ≤ Y, Same a b → Join X a b)
    (q : ShareRay x y) (vx : ReturnsLow Y x) (vy : ReturnsLow Y y) (L : ℕ) :
    sharesExitCandidate X L x y := by
  obtain ⟨i,l⟩ := vx
  obtain ⟨j,r⟩ := vy
  have a : Same (collatzStep^[i] x) x := Same.iff_paths.mpr ⟨0,i,rfl⟩
  have b : Same y (collatzStep^[j] y) := Same.iff_paths.mpr ⟨j,0,rfl⟩
  obtain ⟨z,u,v⟩ := h _ l _ r (a.trans (q.1.trans b))
  have hz := inside_end u
  obtain ⟨t,et,_⟩ := u
  obtain ⟨s,es,_⟩ := v
  exact share_last hX hz (follows ⟨i,rfl⟩ ⟨t,et⟩) (follows ⟨j,rfl⟩ ⟨s,es⟩) q.2 L

theorem exit_high (c : sharesExitCandidate X L x y) (hx : 2*B+1 ≤ X) : HighJoin B x y := by
  obtain ⟨z,⟨_,_,p,_⟩,u,v⟩ := c
  exact ⟨z,by omega,u,v⟩

noncomputable def last_errors (N A : ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p => ∃ X ≥ A, ∃ L,
    ¬ (sharesExitCandidate X L p.1 p.2 ↔ ShareRay p.1 p.2)

/-- The graph cutoff can grow arbitrarily slowly or quickly relative to N.
A single exceptional set works even if the cutoff and test length are
chosen independently for every pair. -/
theorem last_exit_matrix (ε : ℝ) (he : 0 < ε) :
    ∃ A, ∀ N, ((last_errors N A).card:ℝ) ≤ ε*(N:ℝ)^2 := by
  let δ := ε/3
  have hd : 0 < δ := by dsimp [δ];positivity
  obtain ⟨B,h⟩ := high_rows δ hd
  obtain ⟨Y,f⟩ := TaoDensity.natural_density_min δ hd
  obtain ⟨C,c⟩ := finite_decisions Y
  let A := max C (2*B+1)
  refine ⟨A,fun N => ?_⟩
  let I := Icc 1 N
  let W := I.filter fun x => ∀ k, Y < collatzStep^[k] x
  let U := (I ×ˢ I).filter fun p => HighJoin B p.1 p.2 ∧ Bounded p.1
  have w : (W.card:ℝ) ≤ δ*N := f Y le_rfl N
  have ic : I.card = N := by simp [I,Nat.card_Icc]
  have u : (U.card:ℝ) ≤ δ*(N:ℝ)^2 := by
    have e : U.card = ∑ x ∈ I, (I.filter fun y => HighJoin B x y ∧ Bounded x).card := by
      simp only [U,card_filter,sum_product]
    rw [e,Nat.cast_sum]
    refine (sum_le_sum (g:=fun _ => δ*N) fun x _ => h N x).trans (le_of_eq ?_)
    rw [sum_const,ic,nsmul_eq_mul];ring
  have sub : last_errors N A ⊆ W ×ˢ I ∪ I ×ˢ W ∪ U := by
    rintro ⟨x,y⟩ e
    obtain ⟨m,X,hx,L,v⟩ := mem_filter.mp e
    obtain ⟨a,b⟩ := mem_product.mp m
    by_cases p : ReturnsLow Y x
    · by_cases s : ReturnsLow Y y
      · have rev : ShareRay x y → sharesExitCandidate X L x y :=
          fun t => low_to_exit (by dsimp [A] at hx;omega)
            (c X ((le_max_left ..).trans hx)).1 t p s L
        apply mem_union_right
        refine mem_filter.mpr ⟨m,?_⟩
        have g : sharesExitCandidate X L x y := by
          by_contra q
          exact v ⟨fun d => (q d).elim,rev⟩
        have high := exit_high g ((le_max_right ..).trans hx)
        refine ⟨high,?_⟩
        by_contra z
        exact v ⟨fun _ => ⟨high.same,z⟩,rev⟩
      unfold ReturnsLow at s
      push Not at s
      exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨a,mem_filter.mpr ⟨b,s⟩⟩))
    unfold ReturnsLow at p
    push Not at p
    exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨a,p⟩,b⟩))
  have z := (card_le_card sub).trans
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  rw [card_product,card_product,ic] at z
  have e : ((last_errors N A).card:ℝ) ≤ W.card*(N:ℝ) + N*(W.card:ℝ) + U.card := by
    exact_mod_cast z
  dsimp [δ] at w u
  linarith [mul_le_mul_of_nonneg_right w (Nat.cast_nonneg N)]

end CollatzConjecture.Ceiling

/-!
# A single orbit occupies a uniformly negligible fraction of every long initial interval

This is about the number of distinct visited states in the interval.
An orbit may spend an arbitrarily long time outside it.
-/

namespace CollatzConjecture.Ceiling
open FirstExitPredecessors Finset
open scoped Classical

noncomputable def traceSet (N y : ℕ) := (Icc 1 N).filter fun z => reachesTarget z y

theorem orbit_sparse (ε : ℝ) (he : 0 < ε) : ∃ M, ∀ N ≥ M, ∀ y : ℕ,
    ((traceSet N y).card:ℝ) ≤ ε*N := by
  let δ := ε/3
  have hd : 0 < δ := by dsimp [δ];positivity
  obtain ⟨R,g⟩ := finite_origins δ hd
  obtain ⟨Y,b⟩ := TaoDensity.natural_density_min δ hd
  let L := max R Y
  obtain ⟨B,h⟩ := finite_returns L
  obtain ⟨M,u⟩ := exists_nat_gt ((B:ℝ)/δ)
  refine ⟨M,fun N hN y => ?_⟩
  let W := (Icc 1 N).filter fun z => ∀ j, L < collatzStep^[j] z
  let A := (traceSet N y).filter fun z => B < z ∧ ∃ j, collatzStep^[j] z ≤ L
  have w : (W.card:ℝ) ≤ δ*N := b L (le_max_right ..) N
  have size : (A.card:ℝ) ≤ δ*N := by
    rcases A.eq_empty_or_nonempty with emp | ne
    · rw [emp,card_empty,Nat.cast_zero];positivity
    have t (z) (hz : z ∈ A) : ∃ i, collatzStep^[i] y = z :=
      (mem_filter.mp (mem_filter.mp hz).1).2
    obtain ⟨i,⟨z,hz,e⟩,m⟩ := top_witness ne _ t
    have sub : A ⊆ past N z := by
      intro a ha
      obtain ⟨j,hj,rfl⟩ := m a ha
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1,
        i-j,by rwa [← Function.iterate_add_apply,Nat.sub_add_cancel hj]⟩
    by_contra! p
    obtain ⟨x,hx,j,l⟩ := g N z (p.trans_le (Nat.cast_le.mpr (card_le_card sub)))
    obtain ⟨_,bz,k,r⟩ := mem_filter.mp hz
    have low : collatzStep^[k+j] x ≤ L := by rwa [Function.iterate_add_apply,l]
    have a := h B le_rfl x (hx.trans (le_max_left ..)) _ low j (by omega)
    rw [l] at a
    exact bz.not_ge a
  have sub : traceSet N y ⊆ Icc 1 B ∪ W ∪ A := by
    intro z hz
    have m := (mem_filter.mp hz).1
    by_cases q : z ≤ B
    · exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp m).1,q⟩))
    by_cases r : ∃ j, collatzStep^[j] z ≤ L
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,lt_of_not_ge q,r⟩)
    push Not at r
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨m,r⟩))
  have p := (card_le_card sub).trans
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have c : ((traceSet N y).card:ℝ) ≤ (B:ℝ)+W.card+A.card := by
    rw [show (Icc 1 B).card = B by simp [Nat.card_Icc]] at p
    exact_mod_cast p
  have t := (div_lt_iff₀ hd).mp (u.trans_le (Nat.cast_le.mpr hN))
  dsimp [δ] at w size t
  linarith

end CollatzConjecture.Ceiling

/-!
# Small sets in a dyadic interval carry small Syracuse weight

Take the resolution coarse enough to approximate in L¹. At that
fixed resolution the pointwise density is bounded. An interval from
R/2 to R meets at most two of the native ternary resolutions.
-/

namespace CollatzConjecture.Ceiling
open TaoDensity Finset
open scoped Classical

lemma slice_weight {m k R : ℕ} {S : Finset ℕ} {d : ℝ} (hd : 0 < d) (hr : 0 < R)
    (level : ∀ n ∈ S, R < 2*n ∧ kk n = k)
    (osc : ∑ n ∈ range (3^k), |h k n - h m n| ≤ (R:ℝ)*(d/8))
    (thin : (S.card:ℝ) ≤ d/(8*3^m)*R) : ∑ n ∈ S, H n ≤ d/2 := by
  have sub : S ⊆ range (3^k) := by
    intro n hn
    rw [← (level n hn).2]
    exact mem_range.mpr (Nat.lt_pow_succ_log_self (by decide) n)
  have size : (S.card:ℝ)*3^m ≤ d/8*R := by
    refine (mul_le_mul_of_nonneg_right thin (by positivity : 0 ≤ (3:ℝ)^m)).trans
      (le_of_eq ?_)
    field_simp
  have l : ∑ n ∈ S, |h k n - h m n| ≤ (R:ℝ)*(d/8) :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)).trans osc
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < R by exact_mod_cast hr)
  calc (R:ℝ) * ∑ n ∈ S, H n ≤ 2*(∑ n ∈ S, (3^m+|h k n-h m n|)) := by
         rw [mul_sum,mul_sum]
         refine sum_le_sum fun n hn => ?_
         obtain ⟨b,e⟩ := level n hn
         have v : (R:ℝ) ≤ 2*n := by exact_mod_cast b.le
         have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
         refine (mul_le_mul_of_nonneg_right v (H_nonneg n)).trans ?_
         rw [H,e,mul_assoc,mul_div_cancel₀ _ pn.ne']
         linarith [le_abs_self (h k n-h m n),h_le m n]
       _ ≤ (R:ℝ)*(d/2) := by
         rw [sum_add_distrib,sum_const,nsmul_eq_mul]
         linarith

theorem sparse_weights (d : ℝ) (hd : 0 < d) : ∃ η : ℝ, 0 < η ∧ ∃ M,
    ∀ R ≥ M, ∀ S : Finset ℕ, (∀ x ∈ S, R < 2*x ∧ x ≤ R) →
    (S.card:ℝ) ≤ η*R → ∑ n ∈ S, H n ≤ d := by
  obtain ⟨C,hC,osc⟩ := h_osc
  obtain ⟨m,hm⟩ := exists_nat_gt (24*C/d)
  have hm0 := (show 0 < 24*C/d by positivity).trans hm
  have hm1 : 1 ≤ m := by exact_mod_cast (show 0 < m by exact_mod_cast hm0)
  have cm : C/(m:ℝ)^6 ≤ d/24 := by
    rw [div_le_iff₀ (by positivity)]
    have ge : (m:ℝ) ≤ (m:ℝ)^6 := le_self_pow₀ (by exact_mod_cast hm1) (by decide)
    linarith [mul_le_mul_of_nonneg_right ge hd.le,(div_lt_iff₀ hd).mp hm]
  refine ⟨d/(8*3^m),by positivity,3^m,fun R hR S p q => ?_⟩
  let L := Nat.log 3 R
  have r : 0 < R := lt_of_lt_of_le (by positivity) hR
  have ml : m ≤ L := Nat.le_log_of_pow_le (by decide) hR
  have rl : 3^L ≤ R := Nat.pow_log_le_self _ r.ne'
  have aux (k : ℕ) (mk : m ≤ k) (kl : k ≤ L+1) (A : Finset ℕ)
      (sub : A ⊆ S) (level : ∀ n ∈ A, kk n = k) : ∑ n ∈ A, H n ≤ d/2 := by
    have e : (3:ℝ)^k ≤ 3*R := by
      have v : 3^k ≤ 3*R := (Nat.pow_le_pow_right (by decide : 0 < 3) kl).trans
        (by rw [pow_succ'];exact Nat.mul_le_mul_left _ rl)
      exact_mod_cast v
    refine slice_weight (m:=m) (k:=k) hd r
      (fun n hn => ⟨(p n (sub hn)).1,level n hn⟩) ?_
      ((Nat.cast_le.mpr (card_le_card sub)).trans q)
    exact (osc _ _ hm1 mk).trans ((mul_le_mul e cm (by positivity) (by positivity)).trans_eq (by ring))
  have a := aux L ml (by omega) (S.filter fun n => kk n = L) (filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2)
  have b : ∑ n ∈ S.filter (fun n => ¬ kk n = L), H n ≤ d/2 := by
    refine aux (L+1) (by omega) le_rfl _ (filter_subset ..) ?_
    intro n hn
    obtain ⟨v,u⟩ := mem_filter.mp hn
    obtain ⟨g,f⟩ := p _ v
    have l : Nat.log 3 n ≤ L := Nat.log_mono_right f
    have m' : 3^L < 3^(Nat.log 3 n+1+1) := by
      have x := Nat.lt_pow_succ_log_self (by decide : 1 < 3) n
      rw [pow_succ' _ (Nat.log 3 n+1)]
      omega
    have y := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp m'
    unfold kk at u ⊢
    omega
  rw [← sum_filter_add_sum_filter_not S (fun n => kk n = L) H]
  linarith

end CollatzConjecture.Ceiling

/-!
# First entry into (R/2,R] records the eventual first low odd value

The halving immediately after a large drop must be kept. Distinct states
in that interval have different odd parts, however many halvings remain.
-/

namespace CollatzConjecture.Ceiling
open TaoDensity Finset
open scoped Classical

variable {Q : ℕ → Prop} {R x a Y : ℕ}

def MissOr (R : ℕ) (Q : ℕ → Prop) (x : ℕ) :=
  match firstOddLanding R x with
  | none => True
  | some a => Q a

theorem landing_eq {x y : ℕ}
    (h : ∀ a, firstOddLanding R x = some a ↔ firstOddLanding R y = some a) :
    firstOddLanding R x = firstOddLanding R y := by
  cases e : firstOddLanding R x with
  | some a => exact ((h a).mp e).symm
  | none =>
    cases f : firstOddLanding R y with
    | none => rfl
    | some a =>
      have t := (h a).mpr f
      rw [e] at t
      contradiction

theorem miss_double (R : ℕ) (Q : ℕ → Prop) (x : ℕ) :
    MissOr R Q (2*x) ↔ MissOr R Q x := by
  unfold MissOr
  rw [landing_eq (R:=R) (x:=2*x) (y:=x) (fun _ => cell_double _)]

theorem miss_late (hx : R < x) : MissOr R Q (T x) ↔ MissOr R Q x := by
  unfold MissOr
  rw [landing_eq (R:=R) (x:=T x) (y:=x) (fun _ => cell_late hx)]

theorem odd_own (ho : Odd x) (h : x ≤ R) : firstOddLanding R x = some x :=
  cell_iff.mpr ⟨0,rfl,h,ho,fun _ hi => by omega⟩

theorem odd_core (hx : 0 < x) (h : x ≤ R) :
    ∃ a v : ℕ, Odd a ∧ a ≤ R ∧ x = 2^v*a ∧ firstOddLanding R x = some a := by
  obtain ⟨v,u,o,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  have hu : u ≤ R := (Nat.le_mul_of_pos_left u (by positivity)).trans h
  refine ⟨u,v,o,hu,rfl,?_⟩
  clear h hx
  induction v with
  | zero => rw [pow_zero,one_mul];exact odd_own o hu
  | succ i ih => rw [pow_succ',mul_assoc,cell_double];exact ih

noncomputable def entrySet (R : ℕ) (Q : ℕ → Prop) :=
  (Icc 1 R).filter fun z => R < 2*z ∧ MissOr R Q z

theorem entry_card (R : ℕ) (Q : ℕ → Prop) :
    (entrySet R Q).card ≤ ((Icc 1 R).filter Q).card := by
  let f := fun z => (firstOddLanding R z).getD 0
  have data (z : ℕ) (hz : z ∈ entrySet R Q) :
      0 < f z ∧ f z ≤ R ∧ Q (f z) ∧ R < 2*z ∧ z ≤ R ∧ ∃ v, z = 2^v*f z := by
    obtain ⟨m,l,p⟩ := mem_filter.mp hz
    obtain ⟨u,b⟩ := mem_Icc.mp m
    obtain ⟨a,v,o,h,q,t⟩ := odd_core u b
    have e : f z = a := by simp [f,t]
    rw [e]
    exact ⟨o.pos,h,by simpa only [MissOr,t] using p,l,b,v,q⟩
  refine card_le_card_of_injOn f ?_ ?_
  · intro z hz
    obtain ⟨a,b,c,_⟩ := data z hz
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨a,b⟩,c⟩
  intro z hz w hw e
  obtain ⟨_,_,_,l,b,i,r⟩ := data z hz
  obtain ⟨_,_,_,k,c,j,s⟩ := data w hw
  rw [e] at r
  generalize f w = a at r s
  rcases lt_trichotomy i j with u|u|u
  · have t : 2*z ≤ w := by
      rw [r,s,← mul_assoc,← pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) u)
    omega
  · rwa [u,← s] at r
  · have t : 2*w ≤ z := by
      rw [r,s,← mul_assoc,← pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) u)
    omega

/-- If the start is high, either it never visits the floor or it is
recorded in the sparse interval while all earlier visits stayed high. -/
theorem first_entry (hx : R < x) (h : MissOr R Q x) (hY : 2*Y ≤ R) :
    (∀ i, R < T^[i] x) ∨ TripOf (· ∈ entrySet R Q) Y x := by
  by_cases p : ∃ t, T^[t] x ≤ R
  · right
    let k := Nat.find p
    have low : T^[k] x ≤ R := Nat.find_spec p
    have high : ∀ i < k, R < T^[i] x := fun i hi => lt_of_not_ge (Nat.find_min p hi)
    have fit : ∀ i ≤ k, MissOr R Q (T^[i] x) := by
      intro i
      induction i with
      | zero => exact fun _ => h
      | succ i ih =>
        intro u
        rw [Function.iterate_succ_apply',miss_late (high i u)]
        exact ih (by omega)
    have kp : k ≠ 0 := by
      intro e
      rw [e,Function.iterate_zero_apply] at low
      omega
    have rise : R < 2*T^[k] x := by
      have g := high (k-1) (by omega)
      have e : T^[k] x = T (T^[k-1] x) := by
        rw [← Function.iterate_succ_apply' T, show (k-1).succ = k by omega]
      rw [e]
      rcases Nat.even_or_odd (T^[k-1] x) with ⟨a,h⟩ | o
      · rw [h,← two_mul,T_even];omega
      rw [T_odd o];omega
    refine ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,low⟩,rise,fit _ le_rfl⟩,fun i hi => ?_⟩
    rcases hi.eq_or_lt with rfl|u
    · omega
    · have r := high _ u
      omega
  exact Or.inl fun i => lt_of_not_ge fun q => p ⟨i,q⟩

end CollatzConjecture.Ceiling

/-!
# Uniformly sparse families remain sparse under first low odd landing

Count original positive starts, including failures to land. The size of
the sample and the landing floor go to infinity independently.
-/

namespace CollatzConjecture.Ceiling
open TaoDensity Finset
open scoped Classical

variable {ι : Type*}

def RareFamily (P : ι → ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M, ∀ N ≥ M, ∀ i,
    (((Icc 1 N).filter (P i)).card:ℝ) ≤ ε*N

noncomputable def oddRows (N : ℕ) (Q : ℕ → Prop) :=
  (Icc 1 N).filter fun x => Odd x ∧ Q x

theorem sparse_odd_landing {P : ι → ℕ → Prop} (hp : RareFamily P) (ε : ℝ) (he : 0 < ε) :
    ∃ B, ∀ R ≥ B, ∀ N ≥ B, ∀ i, ((oddRows N (MissOr R (P i))).card:ℝ) ≤ ε*N := by
  let δ := ε/5
  have hd : 0 < δ := by dsimp [δ];positivity
  obtain ⟨Y,d,pd,g⟩ := light_targets δ hd
  obtain ⟨η,pe,M,s⟩ := sparse_weights d pd
  obtain ⟨A,u⟩ := hp η pe
  obtain ⟨B,h⟩ := hp δ hd
  obtain ⟨C,c⟩ := all_rare δ hd
  refine ⟨max (max (2*Y) M) (max A (max B C)),fun R hR N hN i => ?_⟩
  let Q := P i
  have small : ∑ n ∈ entrySet R Q, H n ≤ d := by
    refine s R (by omega) _ ?_ ((Nat.cast_le.mpr (entry_card R Q)).trans (u R (by omega) i))
    intro n hn
    obtain ⟨m,l,_⟩ := mem_filter.mp hn
    exact ⟨l,(mem_Icc.mp m).2⟩
  let low := (Icc 1 N).filter Q
  let fail := (Icc 1 (2*N)).filter (Nev R)
  let hit := (Icc 1 (2*N)).filter fun x => ¬3 ∣ x ∧ TripOf (· ∈ entrySet R Q) Y x
  let f := fun y : ℕ => (2*y-1)/3
  have sub : oddRows N (MissOr R Q) ⊆ low ∪ (fail ∪ hit).image f := by
    intro x hx
    obtain ⟨m,o,q⟩ := mem_filter.mp hx
    by_cases b : x ≤ R
    · exact mem_union_left _ (mem_filter.mpr ⟨m,by simpa only [MissOr,odd_own o b] using q⟩)
    have v := T_odd o
    obtain ⟨l,t⟩ := mem_Icc.mp m
    have r : T x ∈ Icc 1 (2*N) := mem_Icc.mpr ⟨by omega,by omega⟩
    refine mem_union_right _ (mem_image.mpr ⟨T x,?_,by dsimp [f];omega⟩)
    have m' := (miss_late (R:=R) (by omega : R < x)).mpr q
    rcases first_entry (by omega : R < T x) m' (by omega : 2*Y ≤ R) with a|a
    · exact mem_union_left _ (mem_filter.mpr ⟨r,a⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨r,by omega,a⟩)
  have size := (card_le_card sub).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (card_image_le.trans (card_union_le ..)) _))
  have sz : ((oddRows N (MissOr R Q)).card:ℝ) ≤ low.card + ((fail.card:ℝ) + hit.card) := by
    exact_mod_cast size
  have l : (low.card:ℝ) ≤ δ*N := h N (by omega) i
  have p : (fail.card:ℝ) ≤ δ*(2*N:ℕ) := c R (by omega) _
  have t : (hit.card:ℝ) ≤ δ*(2*N:ℕ) := g _ small _
  push_cast at p t
  change ((oddRows N (MissOr R Q)).card:ℝ) ≤ _
  dsimp [δ] at l p t
  linarith

theorem doubles_bound {B : ℕ} {Q : ℕ → Prop} {δ : ℝ} (hd : 0 < δ)
    (even : ∀ x, Q (2*x) → Q x) (h : ∀ n ≥ B, ((oddRows n Q).card:ℝ) ≤ δ*n) (N : ℕ) :
    (((Icc 1 N).filter Q).card:ℝ) ≤ 2*δ*N + B := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have sz : (((Icc 1 N).filter Q).card:ℝ) ≤ N := by
      exact_mod_cast (card_filter_le _ _).trans (by simp [Nat.card_Icc])
    by_cases small : N ≤ B
    · exact sz.trans ((Nat.cast_le.mpr small).trans (le_add_of_nonneg_left (by positivity)))
    let E := (Icc 1 (N/2)).filter Q
    have sub : (Icc 1 N).filter Q ⊆ oddRows N Q ∪ E.image (2*·) := by
      intro x hx
      obtain ⟨m,q⟩ := mem_filter.mp hx
      rcases Nat.even_or_odd x with ⟨a,e⟩|o
      · obtain ⟨u,v⟩ := mem_Icc.mp m
        rw [← two_mul] at e
        refine mem_union_right _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,
          by omega⟩,even a (by rwa [← e])⟩,e.symm⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨m,o,q⟩)
    have c := (card_le_card sub).trans
      ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
    have s : (((Icc 1 N).filter Q).card:ℝ) ≤ (oddRows N Q).card + (E.card:ℝ) := by
      exact_mod_cast c
    have d : 2*((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N 2
    have l : (E.card:ℝ) ≤ 2*δ*((N/2:ℕ):ℝ) + B := ih _ (Nat.div_lt_self (by omega) (by decide))
    linarith [h N (by omega),mul_le_mul_of_nonneg_left d hd.le]

theorem sparse_landing {P : ι → ℕ → Prop} (hp : RareFamily P) (ε : ℝ) (he : 0 < ε) :
    ∃ B, ∀ R ≥ B, ∀ N ≥ B, ∀ i,
      (((Icc 1 N).filter (MissOr R (P i))).card:ℝ) ≤ ε*N := by
  obtain ⟨B,h⟩ := sparse_odd_landing hp (ε/4) (by positivity)
  obtain ⟨M,u⟩ := exists_nat_gt ((B:ℝ)/(ε/2))
  refine ⟨max B M,fun R hR N hN i => ?_⟩
  have b := (div_lt_iff₀ (by positivity : 0 < ε/2)).mp (u.trans_le (Nat.cast_le.mpr
    ((le_max_right ..).trans hN)))
  have o (n : ℕ) (hn : B ≤ n) := h R ((le_max_left ..).trans hR) n hn i
  exact (doubles_bound (by positivity : 0 < ε/4)
    (fun x => (miss_double R (P i) x).mp) o N).trans (by linarith)

end CollatzConjecture.Ceiling

/-!
# Deleting both initial paths in the shared-exit test

The landing-error hypothesis in ExitLowLanding follows from the
uniform sparse-family estimate. Only smallness of the shared mass
after the landings remains in that criterion.
-/

namespace CollatzConjecture.Ceiling
open Finset
open scoped Classical

lemma fraction_of_card {P : ℕ → Prop} {N : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    (h : (((Icc 1 N).filter P).card:ℝ) ≤ ε*N) : positiveStartsFraction P N ≤ ε := by
  rcases Nat.eq_zero_or_pos N with rfl | hn
  · simpa [positiveStartsFraction] using he
  unfold positiveStartsFraction
  rw [div_le_iff₀ (by exact_mod_cast hn)]
  refine (Nat.cast_le.mpr (card_le_card_of_injOn (·+1) ?_ ?_)).trans h
  · intro j hj
    obtain ⟨m,q⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp m⟩,q⟩
  · exact fun _ _ _ _ e => Nat.succ.inj e

/-- Uniform in the reference orbit, even an orbit chosen after seeing
the landing distribution. R and N grow independently. -/
theorem landing_uniform (ε : ℝ) (he : 0 < ε) : ∃ B, ∀ R ≥ B, ∀ N ≥ B, ∀ y : ℕ,
    positiveStartsFraction (landingFailsOrLiesOnOrbit R y) N ≤ ε := by
  have p : RareFamily (fun y z : ℕ => reachesTarget z y) := orbit_sparse
  obtain ⟨B,h⟩ := sparse_landing p ε he
  exact ⟨B,fun R hr N hn y => fraction_of_card he.le (h R hr N hn y)⟩

theorem after_sub {R X L x y : ℕ} (h : sharesExitAfterLow R X L x y) :
    sharesExitCandidate X L x y := by
  obtain ⟨a,b,u,v,z,hz,p,q⟩ := h
  exact ⟨z,hz,follows (firstOddLanding_some_spec u).2.2 p,
    follows (firstOddLanding_some_spec v).2.2 q⟩

theorem after_le (R X L N : ℕ) :
    sharedExitAfterLowFraction R X L N ≤ sharedExitFraction X L N := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact sum_le_sum fun _ _ => positiveStartsFraction_mono (fun _ q => after_sub q) _

/-- No relation among the four cutoffs is required. Only R and N
must be large for the deletion itself. -/
theorem after_low_gap (ε : ℝ) (he : 0 < ε) : ∃ B, ∀ R ≥ B, ∀ N ≥ B, ∀ X L : ℕ,
    sharedExitAfterLowFraction R X L N ≤ sharedExitFraction X L N ∧
    sharedExitFraction X L N ≤ sharedExitAfterLowFraction R X L N + ε := by
  obtain ⟨B,h⟩ := landing_uniform (ε/2) (half_pos he)
  refine ⟨B,fun R hr N hn X L => ⟨after_le ..,?_⟩⟩
  simpa only [two_mul,add_halves] using
    sharedExitFraction_le_afterLow_add (X:=X) (H:=L) (half_pos he).le (h R hr N hn)

/-- Under boundedness the full test decays as X grows, uniformly
in all sample sizes and all finite lookaheads. -/
theorem uniform_shared (h : NoDivergentOrbit) (ε : ℝ) (he : 0 < ε) :
    ∃ B, ∀ X ≥ B, ∀ L N, sharedExitFraction X L N ≤ ε := by
  obtain ⟨B,g⟩ := bounded_high ε he
  refine ⟨2*B+1,fun X hx L N => sharedExitFraction_le_of_predecessorFraction_le he.le ?_⟩
  intro z hz
  obtain ⟨_,_,p,_⟩ := hz
  exact fraction_of_card he.le (g _ z (by omega) (h z (by omega)))

/-- The project criterion now has just one asymptotic input. -/
theorem noDivergentOrbit_iff_after_low (L : ℕ → ℕ) : NoDivergentOrbit ↔
    ∀ ε : ℝ, 0 < ε → ∀ X₀ N₀ R₀ : ℕ, ∃ X ≥ X₀, ∃ N ≥ N₀, ∃ R ≥ R₀,
      sharedExitAfterLowFraction R X (L X) N < ε := by
  constructor
  · intro h ε he X₀ N₀ R₀
    obtain ⟨B,p⟩ := uniform_shared h (ε/2) (half_pos he)
    exact ⟨max X₀ B,le_max_left ..,N₀,le_rfl,R₀,le_rfl,
      ((after_le ..).trans (p _ (le_max_right ..) _ _)).trans_lt (half_lt_self he)⟩
  intro small
  refine noDivergentOrbit_of_smallSharedExitsAfterLow positiveUnitPredecessorMass_fromMazur L ?_
  intro ε he X₀ N₀
  obtain ⟨B,p⟩ := landing_uniform ε he
  obtain ⟨X,hx,N,hn,R,hr,m⟩ := small _ he X₀ (max N₀ B) B
  exact ⟨X,hx,N,(le_max_left ..).trans hn,R,m,p R hr N ((le_max_right ..).trans hn)⟩

end CollatzConjecture.Ceiling

/-!
# The complete intersection of two forward orbits

Off a small set of ordered pairs, both first low odd landings occur
strictly before any common state. The same exceptional set works for
independently chosen floors on the two arms.
-/

namespace CollatzConjecture.Ceiling
open Finset
open scoped Classical

lemma lost_symmetric (P : ℕ → ℕ → Prop) (N : ℕ) {δ : ℝ}
    (h : ∀ x, (((Icc 1 N).filter (P x)).card:ℝ) ≤ δ*N) :
    ∃ U : Finset (ℕ × ℕ), (U.card:ℝ) ≤ 2*δ*(N:ℝ)^2 ∧
      ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, (x,y) ∉ U → ¬P x y ∧ ¬P y x := by
  let I := Icc 1 N
  let A := (I ×ˢ I).filter fun p => P p.1 p.2
  let B := (I ×ˢ I).filter fun p => P p.2 p.1
  have c : (A.card:ℝ) ≤ δ*(N:ℝ)^2 := by
    have e : A.card = ∑ x ∈ I, (I.filter (P x)).card := by simp only [A,card_filter,sum_product]
    rw [e,Nat.cast_sum]
    refine (sum_le_sum (g:=fun _ => δ*N) fun x _ => h x).trans (le_of_eq ?_)
    rw [sum_const,show I.card = N by simp [I,Nat.card_Icc],nsmul_eq_mul];ring
  have q : B.card = A.card := by
    simp only [A,B,card_filter,sum_product]
    rw [sum_comm]
  refine ⟨A ∪ B,?_,fun x hx y hy g => ?_⟩
  · have l : ((A ∪ B).card:ℝ) ≤ (A.card:ℝ)+B.card := by exact_mod_cast card_union_le A B
    rw [q] at l
    linarith
  exact ⟨fun p => g (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,p⟩)),
    fun p => g (mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,p⟩))⟩

/-- Both initial arms end strictly before every common visit. -/
def CutPair (R S x y : ℕ) : Prop :=
  ∃ i j, firstOddLanding R x = some (collatzStep^[i] x) ∧
    firstOddLanding S y = some (collatzStep^[j] y) ∧
    (∀ p q, collatzStep^[p] x = collatzStep^[q] y → i < p ∧ j < q)

def Common (x y : ℕ) : Set ℕ := {z | reachesTarget z x ∧ reachesTarget z y}

variable {R S B x y : ℕ}

theorem arm_safe (h : ¬ landingFailsOrLiesOnOrbit B y x) (hb : B ≤ R) :
    ∃ i, firstOddLanding R x = some (collatzStep^[i] x) ∧
      ∀ p q, collatzStep^[p] x = collatzStep^[q] y → i < p := by
  have g : ∃ t, collatzStep^[t] x ≤ B ∧ Odd (collatzStep^[t] x) := by
    by_contra v
    exact h (by simp [landingFailsOrLiesOnOrbit,firstOddLanding,v])
  have low := Nat.find_spec g
  have k : ∃ t, collatzStep^[t] x ≤ R ∧ Odd (collatzStep^[t] x) :=
    ⟨_,low.1.trans hb,low.2⟩
  have l := Nat.find_min' k ⟨low.1.trans hb,low.2⟩
  refine ⟨Nat.find k,by simp [firstOddLanding,k],fun p q e => ?_⟩
  by_contra! a
  have m : p ≤ Nat.find g := a.trans l
  have v : reachesTarget (collatzStep^[Nat.find g] x) y :=
    ⟨Nat.find g - p + q,by rw [Function.iterate_add_apply,← e,
      ← Function.iterate_add_apply,Nat.sub_add_cancel m]⟩
  apply h
  simpa only [landingFailsOrLiesOnOrbit,firstOddLanding,dite_eq_left g] using v

theorem CutPair.tails (a : CutPair R S x y) :
    ∃ u v, firstOddLanding R x = some u ∧ firstOddLanding S y = some v ∧
      Common x y = Common u v := by
  obtain ⟨i,j,f,g,h⟩ := a
  refine ⟨_,_,f,g,?_⟩
  ext z
  constructor
  · rintro ⟨⟨p,hp⟩,q,hq⟩
    obtain ⟨r,s⟩ := h p q (hp.trans hq.symm)
    exact ⟨⟨p-i,by rwa [← Function.iterate_add_apply,Nat.sub_add_cancel r.le]⟩,
      ⟨q-j,by rwa [← Function.iterate_add_apply,Nat.sub_add_cancel s.le]⟩⟩
  · rintro ⟨u,v⟩
    exact ⟨follows ⟨i,rfl⟩ u,follows ⟨j,rfl⟩ v⟩

theorem CutPair.exit {X L : ℕ} (a : CutPair R R x y) :
    sharesExitAfterLow R X L x y ↔ sharesExitCandidate X L x y := by
  refine ⟨fun f => after_sub f,?_⟩
  obtain ⟨u,v,f,g,h⟩ := a.tails
  rintro ⟨z,c,p,q⟩
  have m : z ∈ Common x y := ⟨p,q⟩
  rw [h] at m
  exact ⟨u,v,f,g,z,c,m⟩

/-- A single exceptional set of ordered pairs suffices, even if the
two floors are chosen independently for each pair after inspection.
The result preserves every common state, with no restriction on height. -/
theorem common_tails (ε : ℝ) (he : 0 < ε) : ∃ B : ℕ, ∀ N ≥ B,
    ∃ E : Finset (ℕ × ℕ), (E.card:ℝ) ≤ ε*(N:ℝ)^2 ∧
    ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, (x,y) ∉ E → ∀ R ≥ B, ∀ S ≥ B, CutPair R S x y := by
  have p : RareFamily (fun y z : ℕ => reachesTarget z y) := orbit_sparse
  obtain ⟨B,h⟩ := sparse_landing p (ε/2) (half_pos he)
  refine ⟨B,fun N hN => ?_⟩
  obtain ⟨U,u,f⟩ := lost_symmetric (landingFailsOrLiesOnOrbit B) N
    (δ:=ε/2) (h B le_rfl N hN)
  refine ⟨U,u.trans_eq (by ring),fun x hx y hy m R hR S hS => ?_⟩
  obtain ⟨a,b⟩ := f x hx y hy m
  obtain ⟨i,j,g⟩ := arm_safe b hR
  obtain ⟨t,k,v⟩ := arm_safe a hS
  exact ⟨i,t,j,k,fun p q e => ⟨g p q e,v q p e.symm⟩⟩

end CollatzConjecture.Ceiling

/-!
# An exact finite matrix of questions about common forward states

The entries may be chosen by an arbitrary predicate on the complete
set of common states. Each row is weighted by its physical landing
frequency. The sample uses the project's pairFraction exactly.
-/

namespace CollatzConjecture.Ceiling
open Filter Topology Finset
open scoped Classical

noncomputable def bit (p : Prop) : ℝ := if p then 1 else 0

lemma pair_sum (P : ℕ → ℕ → Prop) (N : ℕ) : pairFraction P N =
    (∑ p ∈ range N ×ˢ range N, bit (P (p.1+1) (p.2+1)))/(N:ℝ)^2 := by
  rw [sum_product]
  simp only [bit,sum_boole,pairFraction,positiveStartsFraction,← sum_div]
  ring

lemma pair_error {P Q : ℕ → ℕ → Prop} {N : ℕ} {E : Finset (ℕ × ℕ)} {ε : ℝ}
    (he : 0 ≤ ε) (h : (E.card:ℝ) ≤ ε*(N:ℝ)^2)
    (matchup : ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, (x,y) ∉ E → (P x y ↔ Q x y)) :
    |pairFraction P N - pairFraction Q N| ≤ ε := by
  rcases Nat.eq_zero_or_pos N with rfl | hn
  · simpa [pairFraction] using he
  let I := range N ×ˢ range N
  let f := fun p : ℕ × ℕ => (p.1+1,p.2+1)
  have size : (I.filter fun p => f p ∈ E).card ≤ E.card := by
    refine card_le_card_of_injOn f (fun p hp => (mem_filter.mp hp).2) ?_
    rintro ⟨x,y⟩ _ ⟨u,v⟩ _ e
    simpa [f] using e
  rw [pair_sum,pair_sum,← sub_div,abs_div,abs_of_nonneg (sq_nonneg (N:ℝ)),div_le_iff₀ (by positivity),
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ ((Nat.cast_le.mpr size).trans h))
  rw [← sum_boole]
  refine sum_le_sum fun p mp => ?_
  obtain ⟨a,b⟩ := mem_product.mp mp
  by_cases v : f p ∈ E
  · rw [ite_eq_left v]
    unfold bit
    split_ifs <;> norm_num
  have g := matchup (p.1+1) (mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp a⟩)
    (p.2+1) (mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp b⟩) v
  rw [ite_eq_right v,show bit (P _ _) = bit (Q _ _) from if_congr g rfl rfl,sub_self,abs_zero]

def Land (R a x : ℕ) : Prop := firstOddLanding R x = some a

noncomputable def cell (R N a : ℕ) := positiveStartsFraction (Land R a) N

noncomputable def tests (R : ℕ) (Q : Set ℕ → Prop) :=
  (range (R+1) ×ˢ range (R+1)).filter fun p => Q (Common p.1 p.2)

def Through (R : ℕ) (Q : Set ℕ → Prop) (x y : ℕ) :=
  ∃ p ∈ tests R Q, Land R p.1 x ∧ Land R p.2 y

noncomputable def readMatrix (R : ℕ) (Q : Set ℕ → Prop) (v : ℕ → ℝ) :=
  ∑ p ∈ tests R Q, v p.1 * v p.2

lemma through_bit (R : ℕ) (Q : Set ℕ → Prop) (x y : ℕ) :
    bit (Through R Q x y) = ∑ p ∈ tests R Q, bit (Land R p.1 x ∧ Land R p.2 y) := by
  by_cases h : Through R Q x y
  · rw [bit,ite_eq_left h]
    obtain ⟨p,hp,u,v⟩ := h
    rw [sum_eq_single_of_mem p hp, bit,ite_eq_left ⟨u,v⟩]
    intro q _ ne
    apply ite_eq_right
    rintro ⟨a,b⟩
    exact ne (Prod.ext (Option.some.inj (a.symm.trans u)) (Option.some.inj (b.symm.trans v)))
  rw [bit,ite_eq_right h]
  exact (sum_eq_zero fun p hp => ite_eq_right fun q => h ⟨p,hp,q⟩).symm

theorem through_exact (R : ℕ) (Q : Set ℕ → Prop) (N : ℕ) :
    pairFraction (Through R Q) N = readMatrix R Q (cell R N) := by
  rw [pair_sum]
  simp only [through_bit]
  rw [sum_comm,sum_div,readMatrix]
  refine sum_congr rfl fun p _ => ?_
  rw [← pair_sum (fun x y => Land R p.1 x ∧ Land R p.2 y),pairFraction_rect]
  rfl

theorem CutPair.query {R x y : ℕ} (p : CutPair R R x y) (Q : Set ℕ → Prop) :
    Q (Common x y) ↔ Through R Q x y := by
  obtain ⟨u,v,f,g,h⟩ := p.tails
  rw [h]
  constructor
  · intro q
    have a := (firstOddLanding_some_spec f).1
    have b := (firstOddLanding_some_spec g).1
    exact ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr a),
      mem_range.mpr (Nat.lt_succ_iff.mpr b)⟩,q⟩,f,g⟩
  rintro ⟨p,hp,k,l⟩
  have a : p.1 = u := Option.some.inj (k.symm.trans f)
  have b : p.2 = v := Option.some.inj (l.symm.trans g)
  exact a ▸ b ▸ (mem_filter.mp hp).2

noncomputable def observation (N : ℕ) (Q : Set ℕ → Prop) :=
  pairFraction (fun x y => Q (Common x y)) N

/-- All predicates on the intersection have the same error bound. -/
theorem finite_matrix (ε : ℝ) (he : 0 < ε) : ∃ B, ∀ N ≥ B, ∀ R ≥ B,
    ∀ Q : Set ℕ → Prop, |observation N Q - readMatrix R Q (cell R N)| ≤ ε := by
  obtain ⟨B,h⟩ := common_tails ε he
  refine ⟨B,fun N hn R hr Q => ?_⟩
  obtain ⟨E,v,e⟩ := h N hn
  rw [← through_exact]
  exact pair_error he.le v (fun x a y b t => (e x a y b t R hr R hr).query Q)

end CollatzConjecture.Ceiling

/-!
# Uniform convergence over all questions about the common set

The limiting event probabilities are approximated uniformly by finite
matrices of landing masses. All limits use natural density. The floor R
is fixed while the sample size grows in each finite-matrix limit.
-/

namespace CollatzConjecture.Ceiling
open Filter Topology Finset
open scoped Classical

def CellLaw (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ R a, Tendsto (fun N => cell R N a) atTop (𝓝 (w R a))

theorem has_cell_law : ∃ w, CellLaw w := by
  have h (R a : ℕ) := odd_limit (P:=fun x => firstOddLanding R x = some a)
    cell_double R (fun _ hx => cell_late hx)
  choose d u _ using h
  exact ⟨d,u⟩

/-- Uniform in the predicate, since only finitely many landing pairs remain. -/
theorem finite_test_limit {w : ℕ → ℕ → ℝ} (f : CellLaw w) (R : ℕ)
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ N in atTop, ∀ Q : Set ℕ → Prop,
      |readMatrix R Q (cell R N) - readMatrix R Q (w R)| ≤ ε := by
  let D := range (R+1) ×ˢ range (R+1)
  let err := fun p : ℕ × ℕ => fun N : ℕ =>
    |cell R N p.1 * cell R N p.2 - w R p.1 * w R p.2|
  have t (p : ℕ × ℕ) : Tendsto (err p) atTop (𝓝 0) := by
    have q := (((f R p.1).mul (f R p.2)).sub_const (w R p.1 * w R p.2)).abs
    rwa [sub_self,abs_zero] at q
  have a := tendsto_finsetSum (f:=err) (a:=fun _ => 0) D (fun p _ => t p)
  rw [sum_const_zero] at a
  filter_upwards [(tendsto_order.mp a).2 _ he] with N h Q
  unfold readMatrix
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum_of_subset_of_nonneg
    (filter_subset _ D) (fun _ _ _ => abs_nonneg _)).trans h.le)

def CommonLaw (μ : (Set ℕ → Prop) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N ≥ M, ∀ Q : Set ℕ → Prop,
    |observation N Q - μ Q| ≤ ε

theorem CommonLaw.at_event {μ} (h : CommonLaw μ) (Q : Set ℕ → Prop) :
    Tendsto (fun N => observation N Q) atTop (𝓝 (μ Q)) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨M,p⟩ := h (ε/2) (half_pos he)
  exact ⟨M,fun N hn => by rw [Real.dist_eq];exact (p N hn Q).trans_lt (half_lt_self he)⟩

lemma all_tests_cauchy (ε : ℝ) (he : 0 < ε) : ∃ K : ℕ,
    ∀ m ≥ K, ∀ n ≥ K, ∀ Q : Set ℕ → Prop,
    |observation m Q - observation n Q| ≤ ε := by
  let δ := ε/4
  have hd : 0 < δ := by dsimp [δ];positivity
  obtain ⟨w,f⟩ := has_cell_law
  obtain ⟨R,t⟩ := finite_matrix δ hd
  obtain ⟨B,h⟩ := eventually_atTop.mp (finite_test_limit f R δ hd)
  refine ⟨max R B,fun m hm n hn Q => ?_⟩
  have a (k : ℕ) (hk : max R B ≤ k) :
      |observation k Q - readMatrix R Q (w R)| ≤ ε/2 := by
    refine (abs_sub_le _ (readMatrix R Q (cell R k)) _).trans ?_
    exact (add_le_add (t k (by omega) R le_rfl Q) (h k (by omega) Q)).trans_eq (by dsimp [δ];ring)
  refine (abs_sub_le _ (readMatrix R Q (w R)) _).trans ?_
  rw [abs_sub_comm _ (observation n Q)]
  exact (add_le_add (a m hm) (a n hn)).trans_eq (add_halves ε)

/-- The empirical law of the whole intersection converges uniformly
over every predicate on subsets of the positive integers. -/
theorem common_law : ∃ μ, CommonLaw μ := by
  have conv (Q : Set ℕ → Prop) : ∃ x, Tendsto (fun N => observation N Q) atTop (𝓝 x) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨M,h⟩ := all_tests_cauchy (ε/2) (half_pos he)
    exact ⟨M,fun m hm n hn => by
      rw [Real.dist_eq]
      exact (h m hm n hn Q).trans_lt (half_lt_self he)⟩
  choose μ p using conv
  refine ⟨μ,fun ε he => ?_⟩
  obtain ⟨M,h⟩ := all_tests_cauchy ε he
  refine ⟨M,fun m hm Q => le_of_tendsto
    ((tendsto_const_nhds.sub (p Q)).abs) ?_⟩
  filter_upwards [eventually_ge_atTop M] with n hn
  exact h m hm n hn Q

theorem matrix_limit {w μ} (f : CellLaw w) (g : CommonLaw μ) (ε : ℝ) (he : 0 < ε) :
    ∃ B, ∀ R ≥ B, ∀ Q : Set ℕ → Prop, |μ Q - readMatrix R Q (w R)| ≤ ε := by
  obtain ⟨B,b⟩ := finite_matrix (ε/3) (by positivity)
  obtain ⟨A,a⟩ := g (ε/3) (by positivity)
  refine ⟨B,fun R hr Q => ?_⟩
  obtain ⟨N,hn,u⟩ := ((eventually_ge_atTop (max A B)).and
    (finite_test_limit f R (ε/3) (by positivity))).exists
  have p := a N (by omega) Q
  have v := b N (by omega) R hr Q
  have q := u Q
  rw [abs_le] at p v q ⊢
  constructor <;> linarith [p.1,p.2,v.1,v.2,q.1,q.2]

end CollatzConjecture.Ceiling
