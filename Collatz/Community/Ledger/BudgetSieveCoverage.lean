import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-!
The excess counter used by the B02 shortcut search. `true` denotes the
odd shortcut branch, and `false` the even branch. The first even letter
after an odd letter is free; each further consecutive even letter costs
one unit. A partially read last block is therefore charged only for the
excess already read, rather than for its entire Syracuse exponent.

This file proves only the parity-word budget bridge. It does not verify
the C++ enumerator or assert that the still-incomplete census excludes
any interval of actual cycle minima.
-/

namespace CollatzConjecture.B02ShortcutPrefix

def scan : Bool → List Bool → ℕ
  | _, [] => 0
  | _, true :: w => scan false w
  | p, false :: w => (if p then 1 else 0) + scan true w

def cost (w : List Bool) : ℕ := scan false w

def block (e : ℕ) : List Bool := true :: List.replicate (e - 1) false

def expand (es : List ℕ) : List Bool := es.flatMap block

def B (es : List ℕ) : ℕ := (es.map (fun e => e - 2)).sum

def F (es : List ℕ) (I : ℕ) : ℕ := cost ((expand es).take I)

theorem scan_replicate_true (n : ℕ) : scan true (List.replicate n false) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, scan, ih, Nat.add_comm]

theorem scan_replicate_false (n : ℕ) : scan false (List.replicate n false) = n - 1 := by
  cases n with
  | zero => rfl
  | succ n => simp [List.replicate_succ, scan, scan_replicate_true]

/-- An odd next letter resets the counter, so there is no cross-boundary
charge when a full Syracuse block is followed by another block. -/
theorem scan_append_odd (p : Bool) (a b : List Bool) :
    scan p (a ++ true :: b) = scan p a + scan false b := by
  induction a generalizing p with
  | nil => simp [scan]
  | cons q a ih =>
    cases q <;> simp [scan, ih, Nat.add_assoc]

theorem cost_block (e : ℕ) : cost (block e) = e - 2 := by
  simp only [cost, block, scan, scan_replicate_false]
  omega

theorem expand_append (a b : List ℕ) : expand (a ++ b) = expand a ++ expand b := by
  simp [expand]

theorem B_append (a b : List ℕ) : B (a ++ b) = B a + B b := by
  simp [B]

/-- Every complete odd transition contributes exactly `(e-2)_+`, even
when adjacent odd transitions have exponent one. -/
theorem cost_expand (es : List ℕ) : cost (expand es) = B es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases es with
    | nil => simpa [expand, B] using cost_block e
    | cons f es =>
      have h : expand (e :: f :: es) =
          block e ++ true :: (List.replicate (f-1) false ++ expand es) := by
        simp [expand, block]
      rw [h]
      change scan false (block e ++ true :: _) = _
      rw [scan_append_odd]
      have hi : scan false (List.replicate (f-1) false ++ expand es) = B (f :: es) := by
        simpa [cost, expand, block, scan] using ih
      rw [hi]
      simpa [cost, B] using congrArg (fun x => x + B (f :: es)) (cost_block e)

/-- Reading a prefix cannot add more charge than reading the whole word,
for either possible incoming zero-run status. -/
theorem scan_take_le (p : Bool) (w : List Bool) (I : ℕ) :
    scan p (w.take I) ≤ scan p w := by
  induction w generalizing p I with
  | nil => simp [scan]
  | cons q w ih =>
    cases I with
    | zero => simp [scan]
    | succ I =>
      cases q with
      | false => simpa [scan] using Nat.add_le_add_left (ih true I) (if p then 1 else 0)
      | true => simpa [scan] using ih false I

theorem cost_take_le (w : List Bool) (I : ℕ) : cost (w.take I) ≤ cost w :=
  scan_take_le false w I

theorem length_expand (es : List ℕ) : es.length ≤ (expand es).length := by
  induction es with
  | nil => simp [expand]
  | cons e es ih =>
    simp only [expand, List.flatMap_cons, block, List.length_append,
      List.length_cons, List.length_replicate, List.length_flatMap] at *
    omega

/-- The first `I` shortcut letters touch at most `I` odd transitions. -/
theorem take_expand_take (es : List ℕ) (I : ℕ) :
    (expand es).take I = (expand (es.take I)).take I := by
  by_cases hi : I ≤ es.length
  · have hl : I ≤ (expand (es.take I)).length := by
      have h := length_expand (es.take I)
      simpa [List.length_take, Nat.min_eq_left hi] using h
    conv_lhs => rw [← List.take_append_drop I es, expand_append]
    exact List.take_append_of_le_length hl
  · rw [List.take_of_length_le (by omega : es.length ≤ I)]

/-- The precise common-window bridge used by B02: an unfinished final
zero run never spends the excess of an odd transition not yet touched. -/
theorem F_le_take (es : List ℕ) (I : ℕ) : F es I ≤ B (es.take I) := by
  unfold F
  rw [take_expand_take]
  exact (cost_take_le _ I).trans_eq (cost_expand _)

theorem F_mono (es : List ℕ) {I J : ℕ} (h : I ≤ J) : F es I ≤ F es J := by
  have ht : ((expand es).take J).take I = (expand es).take I := by
    simp [List.take_take, Nat.min_eq_left h]
  unfold F
  rw [← ht]
  exact cost_take_le _ I

/-- The scalar counter with the zero-run capped at three, as in `bud.h`.
The uncapped forward generator has the same positive-zero-run predicate. -/
def zeroRunScan : ℕ → List Bool → ℕ
  | _, [] => 0
  | _, true :: w => zeroRunScan 0 w
  | zs, false :: w => (if 1 ≤ zs then 1 else 0) + zeroRunScan (min 3 (zs+1)) w

theorem zeroRunScan_eq (zs : ℕ) (w : List Bool) :
    zeroRunScan zs w = scan (decide (1 ≤ zs)) w := by
  induction w generalizing zs with
  | nil => rfl
  | cons q w ih =>
    cases q with
    | false =>
      have hm : 1 ≤ min 3 (zs+1) := by omega
      simp [zeroRunScan, scan, ih, hm]
    | true => simp [zeroRunScan, scan, ih]

/-- A parity-labelled walk for the project's canonical shortcut map. -/
inductive ShortcutWalk : List Bool → ℕ → ℕ → Prop
  | nil (x : ℕ) : ShortcutWalk [] x x
  | odd {w : List Bool} {x z y : ℕ} (hx : Odd x)
      (hs : 2*z = 3*x+1) (tail : ShortcutWalk w z y) : ShortcutWalk (true::w) x y
  | even {w : List Bool} {x z y : ℕ} (hx : Even x)
      (hs : 2*z = x) (tail : ShortcutWalk w z y) : ShortcutWalk (false::w) x y

theorem ShortcutWalk.append {a b : List Bool} {x z y : ℕ}
    (ha : ShortcutWalk a x z) (hb : ShortcutWalk b z y) : ShortcutWalk (a++b) x y := by
  induction ha with
  | nil => exact hb
  | odd hx hs _ ih => exact .odd hx hs (ih hb)
  | even hx hs _ ih => exact .even hx hs (ih hb)

/-- The relational branch equations follow the actual canonical map;
this is not merely a rational affine word. -/
theorem ShortcutWalk.iterate {w : List Bool} {x y : ℕ} (h : ShortcutWalk w x y) :
    shortcutStep^[w.length] x = y := by
  induction h with
  | nil => rfl
  | @odd w x z y hx hs _ ih =>
    have hn : ¬Even x := Nat.not_even_iff_odd.mpr hx
    have hstep : shortcutStep x = z := by simp only [shortcutStep, ite_eq_right hn]; omega
    simpa only [List.length_cons, Function.iterate_succ_apply, hstep] using ih
  | @even w x z y hx hs _ ih =>
    have hstep : shortcutStep x = z := by simp only [shortcutStep, ite_eq_left hx]; omega
    simpa only [List.length_cons, Function.iterate_succ_apply, hstep] using ih

theorem halve_walk (n y : ℕ) : ShortcutWalk (List.replicate n false) (2^n*y) y := by
  induction n with
  | zero => simpa using ShortcutWalk.nil y
  | succ n ih =>
    have he : Even (2^(n+1)*y) := ⟨2^n*y, by rw [pow_succ]; ring⟩
    have hs : 2*(2^n*y) = 2^(n+1)*y := by rw [pow_succ]; ring
    simpa only [List.replicate_succ] using ShortcutWalk.even he hs ih

/-- One exact positive Syracuse exponent expands to its actual shortcut
parity block. The odd endpoint rules out reading too many even letters. -/
theorem block_walk {e x y : ℕ} (he : 0<e) (hx : Odd x) (_hy : Odd y)
    (hs : 3*x+1 = 2^e*y) : ShortcutWalk (block e) x y := by
  cases e with
  | zero => omega
  | succ n =>
    have ht : 2*(2^n*y) = 3*x+1 := by rw [hs,pow_succ]; ring
    simpa [block] using ShortcutWalk.odd hx ht (halve_walk n y)

/-- An actual odd transition path, retaining exact positive exponents
and odd endpoints rather than only its composed affine equation. -/
inductive SyracuseWalk : List ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) (hx : Odd x) : SyracuseWalk [] x x
  | cons {e : ℕ} {es : List ℕ} {x z y : ℕ} (he : 0<e) (hx : Odd x) (hz : Odd z)
      (hs : 3*x+1 = 2^e*z) (tail : SyracuseWalk es z y) : SyracuseWalk (e::es) x y

theorem SyracuseWalk.toShortcut {es : List ℕ} {x y : ℕ} (h : SyracuseWalk es x y) :
    ShortcutWalk (expand es) x y := by
  induction h with
  | nil => exact ShortcutWalk.nil _
  | cons he hx hz hs _ ih =>
    simpa [expand] using ShortcutWalk.append (block_walk he hx hz hs) ih

theorem SyracuseWalk.iterate {es : List ℕ} {x y : ℕ} (h : SyracuseWalk es x y) :
    shortcutStep^[(expand es).length] x = y := h.toShortcut.iterate

/-- Budget soundness for the actual shortcut itinerary of any finite
positive-exponent odd path. -/
theorem SyracuseWalk.prefix_budget {es : List ℕ} {x y : ℕ}
    (h : SyracuseWalk es x y) (I : ℕ) :
    ShortcutWalk (expand es) x y ∧
      zeroRunScan 0 ((expand es).take I) ≤ B (es.take I) := by
  refine ⟨h.toShortcut,?_⟩
  simpa [zeroRunScan_eq, F, cost] using F_le_take es I

#print axioms cost_expand
#print axioms F_le_take
#print axioms F_mono
#print axioms zeroRunScan_eq
#print axioms block_walk
#print axioms SyracuseWalk.iterate
#print axioms SyracuseWalk.prefix_budget

end CollatzConjecture.B02ShortcutPrefix


/-!
The common-window selector for the existing B02 search. This proves the
combinatorial coverage bridge, not the correctness or completion of its C++
join/replay implementations. The odd-index disjoint-window observation is
the one already proved in BudgetSieve.window_budget; the new application
uses the exact partial-block shortcut budget from B02ShortcutPrefix.
-/
namespace CollatzConjecture.B02WindowCoverage
open B02ShortcutPrefix

/-- Budget in the backward history: read the last exponents in reverse. -/
def R (es : List ℕ) (J : ℕ) : ℕ := B (es.reverse.take J)

theorem B_append (xs ys : List ℕ) : B (xs++ys)=B xs+B ys := by
  simp [B,List.map_append,List.sum_append]

theorem B_reverse (es : List ℕ) : B es.reverse=B es := by
  simp [B,List.map_reverse,List.sum_reverse]

theorem B_take_add_drop (es : List ℕ) (I : ℕ) :
    B (es.take I)+B (es.drop I)=B es := by
  rw [←B_append,List.take_append_drop]

theorem B_drop_le (es : List ℕ) (I : ℕ) : B (es.drop I)≤B es := by
  have h:=B_take_add_drop es I
  omega

theorem B_take_mono (es : List ℕ) {I J : ℕ} (h : I≤J) :
    B (es.take I)≤B (es.take J) := by
  have heq : (es.take J).take I=es.take I := by
    rw [List.take_take,Nat.min_eq_left h]
  have hh:=B_take_add_drop (es.take J) I
  rw [heq] at hh
  omega

theorem R_mono (es : List ℕ) {I J : ℕ} (h : I≤J) : R es I≤R es J :=
  B_take_mono es.reverse h

/-- Prefix and reversed suffix have disjoint odd-transition indices. -/
theorem take_suffix_budget (es : List ℕ) (a b : ℕ)
    (hlen : a+b≤es.length) : B (es.take a)+R es b≤B es := by
  have ha : a≤es.length-b := by omega
  have hsplit:=B_take_add_drop es a
  have htail:=B_drop_le (es.drop a) (es.length-b-a)
  have heq : (es.drop a).drop (es.length-b-a)=es.drop (es.length-b) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [heq] at htail
  have hr : R es b=B (es.drop (es.length-b)) := by
    simp [R,List.take_reverse,B_reverse]
  rw [hr]
  omega

/-- A partly read final halving block cannot overcharge its full exponent. -/
theorem common_window_budget (es : List ℕ) (a b : ℕ)
    (hlen : a+b≤es.length) : F es a+R es b≤B es := by
  exact (Nat.add_le_add_right (F_le_take es a) _).trans
    (take_suffix_budget es a b hlen)

/-- One common selector covers ALL smaller forward/backward windows.
The forward cost is allowed to be STRICTLY below f at a shorter window. -/
theorem common_selector (es : List ℕ) (a b budget : ℕ)
    (hlen : a+b≤es.length) (hbudget : B es≤budget) :
    ∃ f≤budget, (∀ I≤a,F es I≤f) ∧ (∀ J≤b,R es J≤budget-f) := by
  have hsum : F es a+R es b≤budget :=
    (common_window_budget es a b hlen).trans hbudget
  refine ⟨F es a,by omega,?_,?_⟩
  · intro I hI
    exact F_mono es hI
  · intro J hJ
    have hm:=R_mono es hJ
    omega

def I2 (f : ℕ) : ℕ := if f=0 then 56 else if f=1 then 51 else 46
def J2 (f : ℕ) : ℕ := if f=0 then 28 else if f=1 then 31 else 36
def I1 (f : ℕ) : ℕ := if f=0 then 47 else if f=1 then 43 else 40
def J1 (f : ℕ) : ℕ := if f=0 then 35 else if f=1 then 37 else 38

/-- Both original designs use the SAME f, despite their different depths. -/
theorem both_original_designs_cover (es : List ℕ)
    (hlen : 100≤es.length) (hbudget : B es≤2) :
    ∃ f≤2, F es (I2 f)≤f ∧ R es (J2 f)≤2-f ∧
      F es (I1 f)≤f ∧ R es (J1 f)≤2-f := by
  obtain ⟨f,hf,hF,hR⟩:=common_selector es 56 44 2 hlen hbudget
  have hI2 : I2 f≤56 := by unfold I2;split_ifs <;> omega
  have hJ2 : J2 f≤44 := by unfold J2;split_ifs <;> omega
  have hI1 : I1 f≤56 := by unfold I1;split_ifs <;> omega
  have hJ1 : J1 f≤44 := by unfold J1;split_ifs <;> omega
  exact ⟨f,hf,hF _ hI2,hR _ hJ2,hF _ hI1,hR _ hJ1⟩

/-- The C++ eight-letter table clamps its *block increment* to 3.
This preserves the budget-2 rejection threshold, not unrestricted equality
of accumulated counter values. No claim about table generation is made. -/
theorem capped_block_threshold (E q : ℕ) :
    3≤E+min q 3 ↔ 3≤E+q := by omega

theorem capped_block_exact_on_valid_budget (E q : ℕ) (h : E+q≤2) :
    E+min q 3=E+q := by omega

/-- An actual backward odd history, with the incoming exponents in the
order used by the frozen backward tree. -/
inductive BackwardWalk : List ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) (hx : Odd x) : BackwardWalk [] x x
  | cons {e : ℕ} {es : List ℕ} {x z y : ℕ}
      (he : 0<e) (hx : Odd x) (hz : Odd z)
      (hs : 3*z+1=2^e*x) (tail : BackwardWalk es z y) : BackwardWalk (e::es) x y

theorem BackwardWalk.append {a b : List ℕ} {x z y : ℕ}
    (ha : BackwardWalk a x z) (hb : BackwardWalk b z y) :
    BackwardWalk (a++b) x y := by
  induction ha with
  | nil => exact hb
  | cons he hx hz hs _ ih => exact .cons he hx hz hs (ih hb)

theorem actual_backward_reversal {es : List ℕ} {x y : ℕ}
    (h : SyracuseWalk es x y) : BackwardWalk es.reverse y x := by
  induction h with
  | nil x hx => exact .nil x hx
  | @cons e es x z y he hx hz hs _ ih =>
    simpa only [List.reverse_cons] using
      ih.append (.cons he hz hx hs (.nil x hx))

theorem BackwardWalk.take {es : List ℕ} {x y : ℕ}
    (h : BackwardWalk es x y) (J : ℕ) :
    ∃ z,BackwardWalk (es.take J) x z := by
  induction h generalizing J with
  | nil x hx => exact ⟨x,by simpa using BackwardWalk.nil x hx⟩
  | @cons e es x z y he hx hz hs _ ih =>
    cases J with
    | zero => exact ⟨x,by simpa using BackwardWalk.nil x hx⟩
    | succ J =>
      obtain ⟨q,hq⟩:=ih J
      exact ⟨q,by simpa only [List.take_succ_cons] using BackwardWalk.cons he hx hz hs hq⟩

theorem shortcut_take {w : List Bool} {x y : ℕ}
    (h : ShortcutWalk w x y) (I : ℕ) :
    ∃ z,ShortcutWalk (w.take I) x z := by
  induction h generalizing I with
  | nil x => exact ⟨x,by simpa using ShortcutWalk.nil x⟩
  | @odd w x z y hx hs _ ih =>
    cases I with
    | zero => exact ⟨x,by simpa using ShortcutWalk.nil x⟩
    | succ I =>
      obtain ⟨q,hq⟩:=ih I
      exact ⟨q,by simpa only [List.take_succ_cons] using ShortcutWalk.odd hx hs hq⟩
  | @even w x z y hx hs _ ih =>
    cases I with
    | zero => exact ⟨x,by simpa using ShortcutWalk.nil x⟩
    | succ I =>
      obtain ⟨q,hq⟩:=ih I
      exact ⟨q,by simpa only [List.take_succ_cons] using ShortcutWalk.even hx hs hq⟩

/-- The actual path and both budget guards of one frozen search split.
This does not assert that the C++ enumerator implements these guards
without a bug; its complete finite verification is a separate boundary. -/
def Captured (es : List ℕ) (x I J f : ℕ) : Prop :=
  (∃ z,ShortcutWalk ((expand es).take I) x z) ∧
  (∃ y,BackwardWalk (es.reverse.take J) x y) ∧
  zeroRunScan 0 ((expand es).take I)≤f ∧ B (es.reverse.take J)≤2-f

/-- Every long closed actual odd lap with total excess at most two
satisfies a split in EACH original design, with the SAME selector f.
The existing BudgetSieve.short_cycle supplies the long-lap premise
when all its states are at least 2^71. No finite census is assumed here. -/
theorem actual_closed_lap_covered {es : List ℕ} {x : ℕ}
    (h : SyracuseWalk es x x) (hlen : 200<es.length) (hbudget : B es≤2) :
    ∃ f≤2,Captured es x (I2 f) (J2 f) f ∧ Captured es x (I1 f) (J1 f) f := by
  obtain ⟨f,hf,hF2,hR2,hF1,hR1⟩:=both_original_designs_cover es (by omega) hbudget
  have hforward:=h.toShortcut
  have hbackward:=actual_backward_reversal h
  have hc (I : ℕ) : zeroRunScan 0 ((expand es).take I)=F es I := by
    simp [zeroRunScan_eq,F,cost]
  refine ⟨f,hf,?_,?_⟩
  · exact ⟨shortcut_take hforward _,hbackward.take _,(hc _).trans_le hF2,hR2⟩
  · exact ⟨shortcut_take hforward _,hbackward.take _,(hc _).trans_le hF1,hR1⟩

/-- A valid budget-2 valuation word on which the tempting equality
selector misses every split. It is a coverage control, not a cycle. -/
def equalityControl2 : List ℕ :=
  List.replicate 51 1 ++ [3] ++ List.replicate 48 1 ++ [3] ++
    List.replicate 56 1 ++ List.replicate 44 2

theorem equality_selector_is_unsound :
    equalityControl2.length=201 ∧ B equalityControl2=2 ∧
    F equalityControl2 56=1 ∧
    (∀ f<3,F equalityControl2 (I2 f)≠f) := by
  decide +kernel

#print axioms common_window_budget
#print axioms common_selector
#print axioms both_original_designs_cover
#print axioms capped_block_threshold
#print axioms capped_block_exact_on_valid_budget
#print axioms actual_backward_reversal
#print axioms actual_closed_lap_covered
#print axioms equality_selector_is_unsound
end CollatzConjecture.B02WindowCoverage
