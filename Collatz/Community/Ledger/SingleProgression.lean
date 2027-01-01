import Collatz.Community.Ledger.WholeOctaveBlocks

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
below. No assertion of either open Collatz step.
-/

/-!
# The full signed target as one count on a fresh clock

For Anton Shakov n-a9bd8a5d1a section 3, Eric Hou n-a8a4989b01,
Anton n-aaa1584b19 and mali n-6afe26e238. Uses the pointwise
row estimate and exception bound in WholeOctaveBlocks.

* signed_eights_iff: select any O(Q) original inputs with first B
  landings v. Count one row per n. A failed second clock gets zero
  score as in the brief. The original signed upper target O(Q log k)
  holds iff the following nonnegative count is O(Q log k).
* Ignore v after selection. On x=3n+2 go directly to the first value
  below 2^(lowBits k), using the value at 150*(k+3) if absent.
  From there count inputs >8 congruent to 8 mod 9 at dates 0 to M-1,
  for every row, with multiplicity. There is no stopping test.
* Two odd inputs force an output in 8 mod 9. Paying for the boundary
  yields lag <= 5*eights + 6*heightBits + 15. After entering 1..15
  there are at most three such visits.
* The bracket of two dyadic records pays for the move from the
  original restart. The total price is O(log k) per row plus O(Q)
  for all exceptions, even after charging all M dates on each one.

No law of the pair or marked landing is assumed. The O(Q) bound
on sample size is an explicit hypothesis. The count is open.
-/

namespace CollatzConjecture.Ceiling.SingleProgression
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

/-- A fixed first crossing orders all previous and subsequent records. -/
lemma DropsBelow.no_later (w : DropsBelow K t x y) (l : T^[j] x < K) : t ≤ j :=
  not_lt.mp fun r => l.not_ge (w.2.2 _ r)

lemma DropsBelow.ordered (w : DropsBelow K t x y) (g : DropsBelow H i x z)
    (l : H ≤ K) : t ≤ i := by
  apply DropsBelow.no_later w
  rw [g.1]
  exact g.2.1.trans_le l

lemma DropsBelow.chain (w : DropsBelow K t x y) (g : DropsBelow H i y z)
    (l : H ≤ K) : DropsBelow H (i+t) x z := by
  refine ⟨by rw [Function.iterate_add_apply,w.1,g.1],g.2.1,fun j u => ?_⟩
  rcases lt_or_ge j t with a|a
  · exact l.trans (w.2.2 _ a)
  have f := g.2.2 (j-t) (by omega)
  rwa [← w.1,← Function.iterate_add_apply,Nat.sub_add_cancel a] at f

lemma DropsBelow.split (w : DropsBelow K t x y) (g : DropsBelow H i x z)
    (l : H ≤ K) : DropsBelow H (i-t) y z := by
  have b := DropsBelow.ordered w g l
  refine ⟨by rw [← w.1,← Function.iterate_add_apply,Nat.sub_add_cancel b,g.1],
    g.2.1,fun j c => ?_⟩
  rw [← w.1,← Function.iterate_add_apply]
  exact g.2.2 _ (by omega)

/-- On every good row, measure the time between crossings from
the *nearest chosen upper dyadic record*, whatever the absolute date. -/
lemma DropsBelow.close (w : DropsBelow (2^V) t x y) (g : DropsBelow (2^h) i x z)
    (l : 2^h ≤ 2^V) (a : ¬ SlowRestart h x) : i-t ≤ 150*V := by
  by_contra! p
  exact a ⟨V,t,y,w,fun j v => (DropsBelow.split w g l).2.2 _ (v.trans_lt p)⟩

end CollatzConjecture.Ceiling.SingleProgression

namespace CollatzConjecture.Ceiling.SingleProgression
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

structure CutTriple (k U V h M : ℕ) : Prop where
  lower : 16 ≤ 2^h
  middle : 2^h ≤ k^100
  outer : k^100 < 2^V
  order : 2^V ≤ 2^U
  room : 150*U ≤ M/2

lemma CutTriple.inner (q : CutTriple k U V h M) : 2^h ≤ 2^U :=
  q.middle.trans (q.outer.le.trans q.order)

lemma direct_hit (a : ¬ armDelay k h h x) : launch k h x < 2^h :=
  (no_delay a).1

lemma upper_wait (q : CutTriple k U V h M) (g : DropsBelow (2^U) t x v)
    (a : ¬ armDelay k h h x) : restartAt k M v ≤ k^100 := by
  have b : ¬ LateThrough h U v := fun f => a (Or.inr ⟨U,_,_,g,f⟩)
  unfold LateThrough at b
  push Not at b
  obtain ⟨i,r,e⟩ := b
  exact (wait_enough q.middle (r.trans q.room) e).2

/-- The non-dyadic restart lies between the dyadic records at
V and h. The middle clock need not be paid again on each row. -/
theorem record_wait (q : CutTriple k U V h M) (g : DropsBelow (2^U) t x v)
    (a : ¬ armDelay k h h x) :
    restartAt k M v ≤ k^100 ∧
    ∃ i ≤ 150*V, DropsBelow (2^h) i (restartAt k M v) (launch k h x) := by
  have b := upper_wait q g a
  refine ⟨b,?_⟩
  have p := lag_drops (L:=150*(k+3)) (direct_hit a)
  have f : DropsBelow (k^100+1) (waitTime k M v) v (restartAt k M v) :=
    lag_drops (Nat.lt_succ_of_le b)
  have r := DropsBelow.chain g f ((Nat.succ_le_of_lt q.outer).trans q.order)
  have e : launch k V x < 2^V := by
    refine lt_of_not_ge fun d => ?_
    have l := lag_none (L:=150*(k+3)) (H:=2^V) (x:=x) d _ (lag_bounds (2^h) (150*(k+3)) x).1
    exact (p.2.1.trans_le (q.middle.trans q.outer.le)).not_ge l
  have w := lag_drops (L:=150*(k+3)) e
  have u := DropsBelow.ordered w r (Nat.succ_le_of_lt q.outer)
  have o := DropsBelow.close w p (q.middle.trans q.outer.le) (fun d => a (Or.inr d))
  exact ⟨_,(Nat.sub_le_sub_left u _).trans o,DropsBelow.split r p (q.middle.trans (Nat.le_succ _))⟩

end CollatzConjecture.Ceiling.SingleProgression

namespace CollatzConjecture.Ceiling.SingleProgression
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

/-- Compare the original remaining budget with a fresh clock at a
lower record, even when the new landing happens after the old horizon. -/
theorem compare_clocks (g : DropsBelow H i r y) (l : 16 ≤ H)
    (u : N ≤ M) (b : M ≤ 2*N) :
    lag 16 N r ≤ i + lag 16 M y ∧ lag 16 M y ≤ 2*lag 16 N r := by
  obtain ⟨p,_,q⟩ := lag_bounds 16 N r
  obtain ⟨a,_,d⟩ := lag_bounds 16 M y
  constructor
  · rcases lt_or_eq_of_le a with c|c
    · have e : T^[lag 16 M y + i] r < 16 := by
        rw [Function.iterate_add_apply,g.1];exact d c
      rw [Nat.add_comm]
      exact lag_short e
    omega
  rcases lt_or_eq_of_le p with c|c
  · have e := q c
    have f := DropsBelow.no_later g (lt_of_lt_of_le e l)
    have w : T^[lag 16 N r - i] y < 16 := by
      rw [← g.1,← Function.iterate_add_apply,Nat.sub_add_cancel f];exact e
    have v := lag_short (L:=M) w
    omega
  omega

theorem compare_blocks (g : DropsBelow H i (restartAt k M v) y) (l : 16 ≤ H) :
    64*blockLength k M v ≤ i + lag 16 M y ∧
    lag 16 M y ≤ 128*blockLength k M v + 126 := by
  have b : waitTime k M v ≤ M/2 := (lag_bounds ..).1
  obtain ⟨u,w⟩ := compare_clocks g l (Nat.sub_le M (waitTime k M v)) (by omega)
  unfold blockLength
  omega

end CollatzConjecture.Ceiling.SingleProgression

namespace CollatzConjecture.Ceiling.SingleProgression
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

/-!
## A single residue class, with the point 8 itself omitted

Two successive odd inputs above 15 force the output into 8 mod 9,
strictly above 8. Count every occurrence in a fixed time interval.
-/

def eightFee (x : ℕ) := if x % 9 = 8 ∧ 8 < x then 1 else 0

def eights (x t : ℕ) := ∑ i ∈ range t, eightFee (T^[i] x)

lemma eight_pair (l : 15 < x) :
    x%2 + (T x)%2 ≤ 1 + eightFee (T (T x)) := by
  by_cases a : x%2=1
  · by_cases b : (T x)%2=1
    · have r := T_odd (Nat.odd_iff.mpr a)
      have s := T_odd (Nat.odd_iff.mpr b)
      have v : T (T x)%9=8 ∧ 8 < T (T x) := by omega
      rw [eightFee,ite_eq_left v]
      omega
    omega
  omega

lemma eights_add (x i j : ℕ) :
    eights x (i+j) = eights x i + eights (T^[i] x) j := by
  rw [eights,sum_range_add,eights,eights]
  refine congrArg (_ + ·) (sum_congr rfl fun n _ => ?_)
  rw [Nat.add_comm i,Function.iterate_add_apply]

lemma eights_bound (x t : ℕ) : eights x t ≤ t := by
  refine (sum_le_sum (g:=fun _ => 1) fun _ _ => ?_).trans_eq ?_
  · unfold eightFee
    split <;> omega
  simp

lemma eights_mono (x : ℕ) (u : i ≤ j) : eights x i ≤ eights x j :=
  sum_le_sum_of_subset (range_mono u)

lemma eights_shift (x t : ℕ) :
    eights (T (T x)) t ≤ eights x t + 2 := by
  have g : eights x (t+2) ≤ eights x t + 2 := by
    rw [eights_add]
    exact Nat.add_le_add_left (eights_bound ..) _
  rw [Nat.add_comm t,eights_add] at g
  exact (Nat.le_add_left _ _).trans g

lemma eights_succ (x t : ℕ) : eights x (t+1) = eightFee x + eights (T x) t := by
  rw [Nat.add_comm,eights_add]
  simp [eights]

end CollatzConjecture.Ceiling.SingleProgression

namespace CollatzConjecture.Ceiling.SingleProgression
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

lemma paid_prefix (p : ∀ i < t, 15 < T^[i] x) :
    2*shortcutOddCount t x + (T^[t] x)%2 ≤ t + eights (T (T x)) t + x%2 := by
  induction t generalizing x with
  | zero => simp [show shortcutOddCount 0 x = 0 from rfl,eights]
  | succ t ih =>
    have u := ih (x:=T x) (fun i r => by
      rw [← Function.iterate_succ_apply];exact p _ (by omega))
    have v := eight_pair (x:=x) (p 0 (Nat.succ_pos t))
    rw [shortcutOddCount_succ_mod,Function.iterate_succ_apply T,eights_succ]
    change 2*(shortcutOddCount t (T x) + x%2) + _ ≤ _
    omega

theorem eights_required (v : 0 < x) (l : x ≤ 2^d)
    (p : ∀ i < t, 15 < T^[i] x) :
    t ≤ 5*eights x t + 6*d + 15 := by
  have a := cubic_bias v l p
  have b := paid_prefix p
  have c := eights_shift x t
  omega

lemma eights_force (v : 0 < x) (l : x ≤ 2^d) (t : ℕ) :
    lag 16 t x ≤ 5*eights x t + 6*d + 15 := by
  obtain ⟨a,b,_⟩ := lag_bounds 16 t x
  have f := eights_required v l (t:=lag 16 t x) (fun i r => b i r)
  have g := eights_mono x a
  omega

end CollatzConjecture.Ceiling.SingleProgression

namespace CollatzConjecture.Ceiling.SingleProgression
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

/-- Once a path enters [1,15] it can visit the charged residue at
most three more times. This bound is attained starting at 15. -/
lemma eights_cycle (g : x=1 ∨ x=2) (t : ℕ) : eights x t = 0 := by
  induction t generalizing x with
  | zero => simp [eights]
  | succ t ih =>
    have u : T x = 1 ∨ T x = 2 := by rcases g with rfl|rfl <;> decide
    rw [eights_succ,ih u]
    rcases g with rfl|rfl <;> decide

lemma eights_bottom (l : 0 < x) (q : x < 16) (t : ℕ) : eights x t ≤ 3 := by
  have b : ∀ x ≤ 15, 0 < x → eights x 32 ≤ 3 ∧ (T^[32] x = 1 ∨ T^[32] x = 2) := by
    decide +kernel
  obtain ⟨r,s⟩ := b x (by omega) l
  rcases le_or_gt t 32 with u|u
  · exact (eights_mono x u).trans r
  calc
    _ = eights x (32+(t-32)) := by rw [Nat.add_sub_of_le u.le]
    _ ≤ 3 := by rw [eights_add,eights_cycle s];omega

theorem eights_charge (v : 0 < x) (t : ℕ) :
    eights x t ≤ lag 16 t x + 3 := by
  obtain ⟨a,_,b⟩ := lag_bounds 16 t x
  rcases lt_or_eq_of_le a with c|c
  · have l := eights_bottom (shortcutIterate_pos v _) (b c) (t-lag 16 t x)
    refine le_trans (le_of_eq ?_) (Nat.add_le_add (eights_bound x (lag 16 t x)) l)
    change _ = _ + eights (T^[lag 16 t x] x) (t-lag 16 t x)
    rw [← eights_add,Nat.add_sub_of_le a]
  rw [c];exact (eights_bound x t).trans (Nat.le_add_right ..)

end CollatzConjecture.Ceiling.SingleProgression

namespace CollatzConjecture.Ceiling.SingleProgression
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

/-- Actual selected-row score from the given first B landing.
The upper clock no longer has a cap. A missed second clock contributes
zero, as in the definition of the good subfamily of selected inputs. -/
def paidBlocks (k M v : ℕ) :=
  if restartAt k M v ≤ k^100 then blockLength k M v else 0

noncomputable def paidScore (k M v : ℕ) :=
  blockScore (restartAt k M v) (paidBlocks k M v)

lemma paid_bound (k M v : ℕ) : 64*paidBlocks k M v ≤ M := by
  unfold paidBlocks
  split
  · exact (length_bounds ..).1.trans (Nat.sub_le ..)
  simp

lemma paid_tally (q : CutTriple k U V h M) (l : 0 < v) :
    28*(paidBlocks k M v:ℝ) - 24*V ≤ paidScore k M v ∧
    paidScore k M v ≤ 3968*paidBlocks k M v := by
  unfold paidScore paidBlocks
  split
  · rename_i r
    exact signed_blocks (armed k M l) (r.trans q.outer.le) (length_bounds ..).2
  simp [blockScore]

/-- Every input has exactly M observations after a direct lower
crossing. When the clock for that crossing fails we still read
the path from the deadline. The whole row can be billed as an error. -/
def directEights (k h M x : ℕ) := eights (launch k h x) M

lemma direct_bound (k h M x : ℕ) : directEights k h M x ≤ M := eights_bound ..

end CollatzConjecture.Ceiling.SingleProgression

namespace CollatzConjecture.Ceiling.SingleProgression
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

theorem compare_eights (q : CutTriple k U V h M) (l : 0 < x)
    (g : DropsBelow (2^U) t x v) (a : ¬ armDelay k h h x) :
    64*paidBlocks k M v ≤ 5*directEights k h M x + 150*V + 6*h + 15 ∧
    directEights k h M x ≤ 128*paidBlocks k M v + 129 := by
  obtain ⟨b,i,j,e⟩ := record_wait q g a
  have y := launched k h l
  obtain ⟨u,w⟩ := compare_blocks e q.lower
  have r := eights_charge y M
  have p := eights_force y (direct_hit a).le M
  unfold paidBlocks directEights
  rw [ite_eq_left b]
  constructor <;> omega

/-- Two-sided comparison including censored rows.
The same nonnegative toll is used in each direction. -/
noncomputable def rowToll (k V h M x : ℕ) :=
  150*V + 6*h + 129 + if armDelay k h h x then M else 0

lemma eights_and_blocks (q : CutTriple k U V h M) (l : 0 < x)
    (g : DropsBelow (2^U) t x v) :
    64*paidBlocks k M v ≤ 5*directEights k h M x + rowToll k V h M x ∧
    directEights k h M x ≤ 128*paidBlocks k M v + rowToll k V h M x := by
  unfold rowToll
  split
  · have a := paid_bound k M v
    have b := direct_bound k h M x
    constructor <;> omega
  rename_i a
  obtain ⟨p,r⟩ := compare_eights q l g a
  constructor <;> omega

end CollatzConjecture.Ceiling.SingleProgression

namespace CollatzConjecture.Ceiling.SingleProgression
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

/-- The factor on the error absorbs the entire per-row logarithmic
height cost, even if the signed score is negative. -/
theorem signed_eights_row (q : CutTriple k U V h M) (l : 0 < x)
    (g : DropsBelow (2^U) t x v) :
    paidScore k M v ≤ 310*(directEights k h M x:ℝ) + 62*rowToll k V h M x ∧
    7*(directEights k h M x:ℝ) ≤ 32*paidScore k M v + 13*rowToll k V h M x := by
  have v0 : 0 < v := g.1 ▸ shortcutIterate_pos l t
  obtain ⟨p,r⟩ := paid_tally q v0
  obtain ⟨a,b⟩ := eights_and_blocks q l g
  have c : 64*(paidBlocks k M v:ℝ) ≤ 5*directEights k h M x + (rowToll k V h M x:ℝ) :=
    by exact_mod_cast a
  have d : (directEights k h M x:ℝ) ≤ 128*paidBlocks k M v + (rowToll k V h M x:ℝ) :=
    by exact_mod_cast b
  have e : 128*(V:ℝ) ≤ rowToll k V h M x := by
    exact_mod_cast (show 128*V ≤ rowToll k V h M x by unfold rowToll;omega)
  constructor
  · linarith only [c,r]
  linarith only [d,p,e]

def MarkedB (k U : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) :=
  S ⊆ inputRow k ∧ ∀ n ∈ S, ∃ t, DropsBelow (2^U) t (3*n+2) (f n)

noncomputable def selectedScore (k M : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) :=
  ∑ n ∈ S, paidScore k M (f n)

noncomputable def selectedEights (k h M : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ n ∈ S, (directEights k h M (3*n+2):ℝ)

noncomputable def selectedToll (k V h M : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ n ∈ S, (rowToll k V h M (3*n+2):ℝ)

end CollatzConjecture.Ceiling.SingleProgression

namespace CollatzConjecture.Ceiling.SingleProgression
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

/-- This comparison is for each complete sample, with no absolute
value or positive part before taking the signed sum. -/
theorem signed_eights (q : CutTriple k U V h M) (g : MarkedB k U S f) :
    selectedScore k M S f ≤ 310*selectedEights k h M S + 62*selectedToll k V h M S ∧
    7*selectedEights k h M S ≤ 32*selectedScore k M S f + 13*selectedToll k V h M S := by
  unfold selectedScore selectedEights selectedToll
  simp only [mul_sum,← sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro n e
    obtain ⟨t,a⟩ := g.2 n e
    exact (signed_eights_row q (by omega) a).1
  apply sum_le_sum
  intro n e
  obtain ⟨t,a⟩ := g.2 n e
  exact (signed_eights_row q (by omega) a).2

lemma toll_spread (k V h M : ℕ) (g : S ⊆ inputRow k) :
    selectedToll k V h M S ≤
      S.card*(150*(V:ℝ) + 6*h + 129) + (exceptionalArms k h h).card*(M:ℝ) := by
  unfold selectedToll rowToll
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ite,Nat.cast_zero]
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ g))) (by positivity))

end CollatzConjecture.Ceiling.SingleProgression

namespace CollatzConjecture.Ceiling.SingleProgression
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

/-- Round the logarithm in chunks of six bits. The exceptional
*observation* budget, even after charging all M dates, is O(Q). -/
def lowBits (k : ℕ) := 350*(Nat.log 2 k/6+1)
def midBits (k : ℕ) := 100*(Nat.log 2 k+1)
noncomputable def targetQ (k : ℕ) := (2:ℝ)^k / Real.sqrt k

lemma low_room (d : ℕ) (u : 96 ≤ d) : (100*(d+1))^4 ≤ 2^d := by
  induction d,u using Nat.le_induction with
  | base => decide
  | succ d u ih =>
    have l : 10*(100*(d+1+1)) ≤ 11*(100*(d+1)) := by omega
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (10:ℕ)^4)
    calc
      _ = (10*(100*(d+1+1)))^4 := (mul_pow ..).symm
      _ ≤ (11*(100*(d+1)))^4 := Nat.pow_le_pow_left l _
      _ = 11^4*(100*(d+1))^4 := mul_pow ..
      _ ≤ (10^4*2)*2^d := Nat.mul_le_mul (by decide) ih
      _ = _ := by rw [pow_succ' (2:ℕ) d, mul_assoc]

lemma cuts_fit (a : 300^12 ≤ k) (p : U^4 ≤ k) (q : k < (U+1)^4)
    (b : k < (M+1)^3) : CutTriple k U (midBits k) (lowBits k) M := by
  have k0 : 0 < k := lt_of_lt_of_le (by decide) a
  have d : 96 ≤ Nat.log 2 k :=
    (Nat.le_log_iff_pow_le (by decide) k0.ne').mpr ((by decide : 2^96 ≤ 300^12).trans a)
  have f := Nat.pow_log_le_self 2 k0.ne'
  have r : midBits k ≤ U := by
    have e : (midBits k)^4 < (U+1)^4 := (low_room _ d).trans_lt (f.trans_lt q)
    exact Nat.le_of_lt_succ (lt_of_not_ge fun g => e.not_ge (Nat.pow_le_pow_left g 4))
  refine ⟨?_,?_,?_,Nat.pow_le_pow_right (by decide) r,late_enough a p b⟩
  · exact Nat.pow_le_pow_right (n:=2) (i:=4) (by decide) (by unfold lowBits;omega)
  · refine le_trans ?_ (Nat.pow_le_pow_left f 100)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold lowBits;omega)
  rw [midBits,Nat.mul_comm 100,pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) k) (by decide)

end CollatzConjecture.Ceiling.SingleProgression

namespace CollatzConjecture.Ceiling.SingleProgression
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

lemma budget_power (a : (M-1)^3 ≤ k) (p : 0 < k) : M^3 ≤ 8*k := by
  by_cases r : 2 ≤ M
  · have f := Nat.pow_le_pow_left (show M ≤ 2*(M-1) by omega) 3
    rw [mul_pow] at f
    exact f.trans (Nat.mul_le_mul_left _ a)
  have f := Nat.pow_le_pow_left (show M ≤ 1 by omega) 3
  omega

lemma scale_power (k : ℕ) :
    k^5 ≤ ((2:ℕ)^(5*(lowBits k/350)))^6 := by
  have v := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le 5
  rw [← pow_mul] at v ⊢
  exact v.trans (Nat.pow_le_pow_right (by decide) (by unfold lowBits;omega))

lemma dates_budget (a : (M-1)^3 ≤ k) (p : 0 < k) :
    M * Real.sqrt k ≤ 2*(2:ℝ)^(5*(lowBits k/350)) := by
  have g : (M:ℝ)^3 ≤ 8*k := by exact_mod_cast budget_power a p
  have l : (k:ℝ)^5 ≤ ((2:ℝ)^(5*(lowBits k/350)))^6 := by exact_mod_cast scale_power k
  apply le_of_not_gt
  intro t
  apply (pow_lt_pow_left₀ t (by positivity) (show (6:ℕ) ≠ 0 by decide)).not_ge
  calc
    _ = ((M:ℝ)^3)^2 * ((Real.sqrt k)^2)^3 := by ring
    _ ≤ (8*(k:ℝ))^2 * (k:ℝ)^3 := by
      rw [Real.sq_sqrt (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) g 2) (by positivity)
    _ = (2:ℝ)^6 * (k:ℝ)^5 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (2:ℝ)^6)).trans_eq (mul_pow ..).symm

end CollatzConjecture.Ceiling.SingleProgression

namespace CollatzConjecture.Ceiling.SingleProgression
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

lemma budget_all :
    ∃ B : ℝ, 0 < B ∧ ∀ k M : ℕ, 0 < k → (M-1)^3 ≤ k →
      ((exceptionalArms k (lowBits k) (lowBits k)).card:ℝ)*M ≤ B*targetQ k := by
  obtain ⟨A,t,g⟩ := exceptional_power
  refine ⟨2*A,by positivity,fun k M p r => ?_⟩
  let d := 5*(lowBits k/350)
  have f : ((exceptionalArms k (lowBits k) (lowBits k)).card:ℝ)*2^d ≤ A*2^k := by
    have q := g k (lowBits k) (lowBits k) le_rfl
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at q
    exact q
  have b := dates_budget r p
  have u := Nat.cast_nonneg (α:=ℝ) (exceptionalArms k (lowBits k) (lowBits k)).card
  rw [targetQ,← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc]
  refine (mul_le_mul_of_nonneg_left b u).trans ?_
  unfold d at f
  linarith only [f]

noncomputable def targetBudget (k : ℕ) := targetQ k * ((Nat.log 2 k:ℝ)+1)

theorem eights_budget :
    ∃ B : ℝ, 0 < B ∧ ∀ k M : ℕ, 0 < k → (M-1)^3 ≤ k →
      ∀ S : Finset ℕ, S ⊆ inputRow k →
      selectedToll k (midBits k) (lowBits k) M S ≤
        18000*S.card*((Nat.log 2 k:ℝ)+1) + B*targetQ k := by
  obtain ⟨B,t,g⟩ := budget_all
  refine ⟨B,t,fun k M p r S u => (toll_spread k (midBits k) (lowBits k) M u).trans ?_⟩
  refine add_le_add ?_ (g _ _ p r)
  have h : 150*(midBits k:ℝ) + 6*lowBits k + 129 ≤ 18000*((Nat.log 2 k:ℝ)+1) := by
    exact_mod_cast (show 150*midBits k+6*lowBits k+129 ≤ 18000*(Nat.log 2 k+1) by
      unfold midBits lowBits;omega)
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) S.card)).trans_eq (by ring)

end CollatzConjecture.Ceiling.SingleProgression

namespace CollatzConjecture.Ceiling.SingleProgression
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

structure WindowFit (k U M : ℕ) : Prop where
  degree : U^4 ≤ k
  head : k < (U+1)^4
  bottom : (M-1)^3 ≤ k
  top : k < (M+1)^3

/-- All estimates have the original input multiplicities. There is
no hypothesis on the selected sample other than its size and its
upper record data. -/
theorem signed_row_set {A : ℝ} (a : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ k U M : ℕ, 300^12 ≤ k → WindowFit k U M →
      ∀ S : Finset ℕ, (S.card:ℝ) ≤ A*targetQ k → ∀ f : ℕ → ℕ, MarkedB k U S f →
        selectedScore k M S f ≤ 310*selectedEights k (lowBits k) M S + B*targetBudget k ∧
        7*selectedEights k (lowBits k) M S ≤ 32*selectedScore k M S f + B*targetBudget k := by
  obtain ⟨C,c,g⟩ := eights_budget
  refine ⟨62*(18000*A+C),by positivity,fun k U M l q S s f u => ?_⟩
  have p : 0 < k := lt_of_lt_of_le (by decide) l
  have e := g k M p q.bottom _ u.1
  have t := mul_le_mul_of_nonneg_right s
    (by positivity : 0 ≤ (Nat.log 2 k:ℝ)+1)
  have z : 0 ≤ C*targetQ k*(Nat.log 2 k:ℝ) := by unfold targetQ;positivity
  have r : 62*selectedToll k (midBits k) (lowBits k) M S ≤
      62*(18000*A+C)*targetBudget k := by
    unfold targetBudget
    linarith only [e,t,z]
  obtain ⟨v,w⟩ := signed_eights (cuts_fit l q.degree q.head q.top) u
  have j : 0 ≤ selectedToll k (midBits k) (lowBits k) M S :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  constructor <;> linarith only [v,w,r,j]

end CollatzConjecture.Ceiling.SingleProgression

namespace CollatzConjecture.Ceiling.SingleProgression
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

/-- Only an eventual upper bound. In particular this is a one-sided
assertion for a signed input. -/
def WithinBrief (F : ℕ → ℝ) :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ k in atTop, F k ≤ A*targetBudget k

/-- For either rounding of the lower time budget, every selection
of O(Q) rows with B landings, and no hypothesis on their frequencies
at any target or after any landing. This is a reduction. The bound
on either side, for the selection in the brief, is still open. -/
theorem signed_eights_iff (U M : ℕ → ℕ) (S : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ)
    (w : ∀ᶠ k in atTop, WindowFit k (U k) (M k))
    (p : ∀ᶠ k in atTop, MarkedB k (U k) (S k) (f k))
    (q : ∃ A : ℝ, 0 < A ∧ ∀ᶠ k in atTop, ((S k).card:ℝ) ≤ A*targetQ k) :
    WithinBrief (fun k => selectedScore k (M k) (S k) (f k)) ↔
      WithinBrief (fun k => selectedEights k (lowBits k) (M k) (S k)) := by
  obtain ⟨A,a,l⟩ := q
  obtain ⟨B,b,r⟩ := signed_row_set a
  constructor
  · rintro ⟨C,c,d⟩
    refine ⟨(32*C+B)/7,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop (300^12),w,p,l,d] with k v e g i y
    linarith only [y,(r k _ _ v e _ i _ g).2]
  rintro ⟨C,c,d⟩
  refine ⟨310*C+B,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (300^12),w,p,l,d] with k v e g i y
  linarith only [y,(r k _ _ v e _ i _ g).1]

end CollatzConjecture.Ceiling.SingleProgression
