import Collatz.Community.Ledger.OddFourLengths

/-!
# An oversized companion recovered by replacing an output prefix

Exponent words as in `OddBlockDescent.Graph`: `RunsWord u x y` is an exact odd trajectory from `x`
to `y` with halving counts `u`. Put `A = 12`, `B = 112`, `C = 1112`.

This module formalizes anton's paper theorem n-0b4fed8432. Suppose the odd itinerary of `m` is an
infinite concatenation of the words `B A^j` and `C A^j` (`j ≥ 1` in each word, any order), and
either it begins `B A C`, `C A C` or `B A A C`, or it begins with `B` and `m ≡ 25 mod 27`, or with
`C` and `m ≡ 24 mod 27`. Then some `0 < z < m` never reaches `1` and is bounded exactly when `m`
is.

The companion at the start `x` of a word is `F_B(x) = (73x + 33)/64` before `B A^j` and
`F_C(x) = (73x + 25)/64` before `C A^j`; inside a word it passes through `(73x + 29)/48`. These
companions are larger than `x`, so the new start is taken from a replaced prefix of the companion's
output: in Lean the replacement is just a different affine state at the first cut with an `Edge`
to the companion at the second cut (`eZ1`, `eZ2`, `eZ3`), or one odd step of inverse `112` before
the first companion (`entryB27`, `entryC27`). The new starts are `(219m + 35)/256`,
`(219m + 11)/256`, `(1971m + 1083)/2048`, `(73m - 43)/108` and `(73m - 51)/108`.

Main results: `descent`, `must_exit_divergent`, `must_exit_cycle`.
-/

namespace CollatzConjecture.OddPrefixReplace

open CollatzConjecture.OddBlockDescent.Graph
open CollatzConjecture.OddCompanionGraph (F phi Edge check_iff good_append good_of_list)
open CollatzConjecture.OddTranslation (off_cons off_nil)
open CollatzConjecture.OddRunCompanions (exit_divergent exit_cycle)
open CollatzConjecture.OddNextLabel (reach_next)
open CollatzConjecture.OddFourLengths (split stop As Bs As_comm good_Bs)

variable {x y z m : ℕ}

/-! ## Words and states -/

/-- `B` (`false`) or `C` (`true`). -/
def pre : Bool → List ℕ
  | false => [1, 1, 2]
  | true => [1, 1, 1, 2]

/-- The word `B A^(j+1)` or `C A^(j+1)`. -/
def word (c : Bool) (j : ℕ) : List ℕ := pre c ++ As j ++ [1, 2]

/-- `F_B(x) = (73x + 33)/64`. -/
def SB : State := ⟨73, 33, 0, 64, by decide, by decide⟩
/-- `F_C(x) = (73x + 25)/64`. -/
def SC : State := ⟨73, 25, 0, 64, by decide, by decide⟩
/-- `F_A(x) = (73x + 29)/48`. -/
def SA : State := ⟨73, 29, 0, 48, by decide, by decide⟩
/-- The replaced start after `B A C`. -/
def Z1 : State := ⟨219, 35, 0, 256, by decide, by decide⟩
/-- The replaced start after `C A C`. -/
def Z2 : State := ⟨219, 11, 0, 256, by decide, by decide⟩
/-- The replaced start after `B A A C`. -/
def Z3 : State := ⟨1971, 1083, 0, 2048, by decide, by decide⟩

def sta : Bool → State
  | false => SB
  | true => SC

def opre : Bool → List ℕ
  | false => [1, 1]
  | true => [1, 1, 1]

def olast : Bool → List ℕ
  | false => [1, 2, 2]
  | true => [1, 1, 3]

/-- The companion value at the start of a word. -/
def val : Bool → ℕ → ℕ
  | false, x => (73 * x + 33) / 64
  | true, x => (73 * x + 25) / 64

/-! ## Edges -/

theorem eB : Edge SB SA [1, 1, 2] [1, 1] := by
  intro q
  simp only [phi, F, SB, SA, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eC : Edge SC SA [1, 1, 1, 2] [1, 1, 1] := by
  intro q
  simp only [phi, F, SC, SA, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eAA : Edge SA SA [1, 2] [2, 1] := by
  intro q
  simp only [phi, F, SA, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eAB : Edge SA SB [1, 2] [1, 2, 2] := by
  intro q
  simp only [phi, F, SA, SB, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eAC : Edge SA SC [1, 2] [1, 1, 3] := by
  intro q
  simp only [phi, F, SA, SC, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eZ1 : Edge Z1 SC [1, 1, 2, 1, 2] [1, 1, 2, 1] := by
  intro q
  simp only [phi, F, Z1, SC, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eZ2 : Edge Z2 SC [1, 1, 1, 2, 1, 2] [1, 1, 1, 2, 1] := by
  intro q
  simp only [phi, F, Z2, SC, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eZ3 : Edge Z3 SC [1, 1, 2, 1, 2, 1, 2] [1, 1, 2, 1] := by
  intro q
  simp only [phi, F, Z3, SC, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem loopA : ∀ n, Edge SA SA (As n) (Bs n)
  | 0 => Edge.nil SA
  | n + 1 => eAA.trans (loopA n)

theorem edge_in : ∀ c, Edge (sta c) SA (pre c) (opre c)
  | false => eB
  | true => eC

theorem edge_out : ∀ c', Edge SA (sta c') [1, 2] (olast c')
  | false => eAB
  | true => eAC

theorem edge (c : Bool) (j : ℕ) (c' : Bool) :
    Edge (sta c) (sta c') (word c j) (opre c ++ Bs j ++ olast c') :=
  ((edge_in c).trans (loopA j)).trans (edge_out c')

theorem good_opre : ∀ c, Good (opre c)
  | false => good_of_list _ (by decide)
  | true => good_of_list _ (by decide)

theorem good_olast : ∀ c, Good (olast c)
  | false => good_of_list _ (by decide)
  | true => good_of_list _ (by decide)

theorem pair {c : Bool} {j : ℕ} (h : RunsWord (word c j) x y) (c' : Bool) :
    Pair (sta c) (sta c') x y := by
  refine ⟨word c j, opre c ++ Bs j ++ olast c', by simp [word], ?_, h,
    good_append (good_append (good_opre c) (good_Bs j)) (good_olast c'),
    check_iff.mpr (edge c j c')⟩
  cases c <;> simp [opre]

/-! ## The companion at a word start -/

theorem wordB (j : ℕ) : word false j = [1, 1, 2, 1, 2] ++ As j := by
  show [1, 1, 2] ++ As j ++ [1, 2] = [1, 1, 2, 1, 2] ++ As j
  rw [List.append_assoc, As_comm]
  rfl

theorem wordC (j : ℕ) : word true j = [1, 1, 1, 2, 1, 2] ++ As j := by
  show [1, 1, 1, 2] ++ As j ++ [1, 2] = [1, 1, 1, 2, 1, 2] ++ As j
  rw [List.append_assoc, As_comm]
  rfl

theorem resB {j : ℕ} (h : RunsWord (word false j) x y) : x % 256 = 167 := by
  rw [wordB] at h
  obtain ⟨t, r, -⟩ := split _ h
  have e := r.eqn
  have o := stop _ r
  simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil] at e
  norm_num at e
  omega

theorem resC {j : ℕ} (h : RunsWord (word true j) x y) : x % 512 = 111 := by
  rw [wordC] at h
  obtain ⟨t, r, -⟩ := split _ h
  have e := r.eqn
  have o := stop _ r
  simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil] at e
  norm_num at e
  omega

/-- A `C` word starts at `x ≡ 15 mod 16`, a `B` word at `x ≡ 7 mod 32`. -/
theorem headC {j : ℕ} (h : RunsWord (word true j) x y) : x % 16 = 15 := by
  have := resC h
  omega

theorem headB {j : ℕ} (h : RunsWord (word false j) x y) : x % 32 = 7 := by
  have := resB h
  omega

/-- The kind of a word is determined by its start. -/
theorem kind_eq {c c' : Bool} {j j' y' : ℕ} (h : RunsWord (word c j) x y)
    (h' : RunsWord (word c' j') x y') : c = c' := by
  cases c <;> cases c'
  · rfl
  · have := headB h
    have := headC h'
    omega
  · have := headC h
    have := headB h'
    omega
  · rfl

theorem cut (c : Bool) {j : ℕ} (h : RunsWord (word c j) x y) :
    Rel (sta c) x (val c x) ∧ val c x % 2 = 1 ∧ 4 < val c x := by
  cases c
  · have r := resB h
    refine ⟨?_, ?_, ?_⟩
    · show 64 * ((73 * x + 33) / 64) + 0 = 73 * x + 33
      omega
    · show (73 * x + 33) / 64 % 2 = 1
      omega
    · show 4 < (73 * x + 33) / 64
      omega
  · have r := resC h
    refine ⟨?_, ?_, ?_⟩
    · show 64 * ((73 * x + 25) / 64) + 0 = 73 * x + 25
      omega
    · show (73 * x + 25) / 64 % 2 = 1
      omega
    · show 4 < (73 * x + 25) / 64
      omega

theorem small : ∀ c, Small 73 (sta c)
  | false => by show _ ∧ _ ∧ _ ∧ _; decide
  | true => by show _ ∧ _ ∧ _ ∧ _; decide

/-! ## Propagation from a chosen cut -/

theorem from_cut (s : ℕ) {X : ℕ → ℕ} {c : ℕ → Bool} {j : ℕ → ℕ}
    (hk : ∀ i, RunsWord (word (c i) (j i)) (X i) (X (i + 1)))
    (hm : OddBlockDescent.Reaches m (X s)) (z0 : 0 < z) (zm : z < m)
    (hz : OddBlockDescent.Reaches z (val (c s) (X s))) : Descent m := by
  refine ⟨z, z0, zm, ?_⟩
  exact propagate (X := fun i => X (s + i)) (Y := fun i => val (c (s + i)) (X (s + i)))
    (s := fun i => sta (c (s + i))) (K := 73) hm hz (fun i => small (c (s + i)))
    (fun i => (cut _ (hk (s + i))).1) (fun i => (cut _ (hk (s + i))).2.1)
    (fun i => (cut _ (hk (s + i))).2.2) (fun i => pair (hk (s + i)) (c (s + i + 1)))

/-! ## The five openings -/

theorem entryBAC {j : ℕ} (h0 : RunsWord (word false 0) m x) (h1 : RunsWord (word true j) x y) :
    ∃ z, 0 < z ∧ z < m ∧ OddBlockDescent.Reaches z (val true x) := by
  obtain ⟨c1, c2, -⟩ := cut true h1
  have hx := headC h1
  have r0 : RunsWord [1, 1, 2, 1, 2] m x := h0
  have e := r0.eqn
  simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil] at e
  norm_num at e
  have hm : m % 2048 = 167 := by omega
  clear e hx
  have q : Rel Z1 m ((219 * m + 35) / 256) := by
    show 256 * ((219 * m + 35) / 256) + 0 = 219 * m + 35
    omega
  have p : Pair Z1 (sta true) m x :=
    ⟨word false 0, [1, 1, 2, 1], by simp [word], by simp, h0, good_of_list _ (by decide),
      check_iff.mpr eZ1⟩
  exact ⟨(219 * m + 35) / 256, by omega, by omega, reach_next q p c1 c2⟩

theorem entryCAC {j : ℕ} (h0 : RunsWord (word true 0) m x) (h1 : RunsWord (word true j) x y) :
    ∃ z, 0 < z ∧ z < m ∧ OddBlockDescent.Reaches z (val true x) := by
  obtain ⟨c1, c2, -⟩ := cut true h1
  have hx := headC h1
  have r0 : RunsWord [1, 1, 1, 2, 1, 2] m x := h0
  have e := r0.eqn
  simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil] at e
  norm_num at e
  have hm : m % 4096 = 111 := by omega
  clear e hx
  have q : Rel Z2 m ((219 * m + 11) / 256) := by
    show 256 * ((219 * m + 11) / 256) + 0 = 219 * m + 11
    omega
  have p : Pair Z2 (sta true) m x :=
    ⟨word true 0, [1, 1, 1, 2, 1], by simp [word], by simp, h0, good_of_list _ (by decide),
      check_iff.mpr eZ2⟩
  exact ⟨(219 * m + 11) / 256, by omega, by omega, reach_next q p c1 c2⟩

theorem entryBAAC {j : ℕ} (h0 : RunsWord (word false 1) m x) (h1 : RunsWord (word true j) x y) :
    ∃ z, 0 < z ∧ z < m ∧ OddBlockDescent.Reaches z (val true x) := by
  obtain ⟨c1, c2, -⟩ := cut true h1
  have hx := headC h1
  have r0 : RunsWord [1, 1, 2, 1, 2, 1, 2] m x := h0
  have e := r0.eqn
  simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil] at e
  norm_num at e
  have hm : m % 16384 = 6823 := by omega
  clear e hx
  have q : Rel Z3 m ((1971 * m + 1083) / 2048) := by
    show 2048 * ((1971 * m + 1083) / 2048) + 0 = 1971 * m + 1083
    omega
  have p : Pair Z3 (sta true) m x :=
    ⟨word false 1, [1, 1, 2, 1], by simp [word], by simp, h0, good_of_list _ (by decide),
      check_iff.mpr eZ3⟩
  exact ⟨(1971 * m + 1083) / 2048, by omega, by omega, reach_next q p c1 c2⟩

theorem entryB27 {j : ℕ} (h0 : RunsWord (word false j) m x) (h27 : m % 27 = 25) :
    ∃ z, 0 < z ∧ z < m ∧ OddBlockDescent.Reaches z (val false m) := by
  obtain ⟨c1, c2, -⟩ := cut false h0
  have hm := resB h0
  have r : RunsWord [1, 1, 2] ((73 * m - 43) / 108) (val false m) := by
    apply of_eqn (good_of_list _ (by decide)) c2
    have c1' : 64 * ((73 * m + 33) / 64) + 0 = 73 * m + 33 := c1
    unfold Eqn
    simp only [val, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
      List.sum_nil]
    norm_num
    omega
  exact ⟨(73 * m - 43) / 108, by omega, by omega, (r.moves (by simp)).reaches⟩

theorem entryC27 {j : ℕ} (h0 : RunsWord (word true j) m x) (h27 : m % 27 = 24) :
    ∃ z, 0 < z ∧ z < m ∧ OddBlockDescent.Reaches z (val true m) := by
  obtain ⟨c1, c2, -⟩ := cut true h0
  have hm := resC h0
  have r : RunsWord [1, 1, 2] ((73 * m - 51) / 108) (val true m) := by
    apply of_eqn (good_of_list _ (by decide)) c2
    have c1' : 64 * ((73 * m + 25) / 64) + 0 = 73 * m + 25 := c1
    unfold Eqn
    simp only [val, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
      List.sum_nil]
    norm_num
    omega
  exact ⟨(73 * m - 51) / 108, by omega, by omega, (r.moves (by simp)).reaches⟩

/-! ## The theorem -/

/-- One word `B A^j` or `C A^j` with `j ≥ 1`. -/
def Hop (x y : ℕ) : Prop := ∃ c j, RunsWord (word c j) x y

/-- The five openings of n-0b4fed8432. -/
def Start (X : ℕ → ℕ) : Prop :=
  (RunsWord (word false 0) (X 0) (X 1) ∧ ∃ j y, RunsWord (word true j) (X 1) y) ∨
  (RunsWord (word true 0) (X 0) (X 1) ∧ ∃ j y, RunsWord (word true j) (X 1) y) ∨
  (RunsWord (word false 1) (X 0) (X 1) ∧ ∃ j y, RunsWord (word true j) (X 1) y) ∨
  ((∃ j y, RunsWord (word false j) (X 0) y) ∧ X 0 % 27 = 25) ∨
  ((∃ j y, RunsWord (word true j) (X 0) y) ∧ X 0 % 27 = 24)

/-- An infinite concatenation of the words with one of the five openings. -/
def Walk (m : ℕ) : Prop := ∃ X : ℕ → ℕ, X 0 = m ∧ (∀ i, Hop (X i) (X (i + 1))) ∧ Start X

theorem descent (g : Walk m) : Descent m := by
  obtain ⟨X, rfl, hX, st⟩ := g
  have hX' : ∀ i, ∃ c j, RunsWord (word c j) (X i) (X (i + 1)) := hX
  choose c j hk using hX'
  have m1 : OddBlockDescent.Reaches (X 0) (X 1) := ((hk 0).moves (by simp [word])).reaches
  rcases st with ⟨h0, j1, y1, h1⟩ | ⟨h0, j1, y1, h1⟩ | ⟨h0, j1, y1, h1⟩ | ⟨⟨j0, y0, h0⟩, h27⟩ |
    ⟨⟨j0, y0, h0⟩, h27⟩
  · obtain ⟨z, z0, zm, rz⟩ := entryBAC h0 h1
    rw [← kind_eq (hk 1) h1] at rz
    exact from_cut 1 hk m1 z0 zm rz
  · obtain ⟨z, z0, zm, rz⟩ := entryCAC h0 h1
    rw [← kind_eq (hk 1) h1] at rz
    exact from_cut 1 hk m1 z0 zm rz
  · obtain ⟨z, z0, zm, rz⟩ := entryBAAC h0 h1
    rw [← kind_eq (hk 1) h1] at rz
    exact from_cut 1 hk m1 z0 zm rz
  · obtain ⟨z, z0, zm, rz⟩ := entryB27 h0 h27
    rw [← kind_eq (hk 0) h0] at rz
    exact from_cut 0 hk ⟨0, rfl⟩ z0 zm rz
  · obtain ⟨z, z0, zm, rz⟩ := entryC27 h0 h27
    rw [← kind_eq (hk 0) h0] at rz
    exact from_cut 0 hk ⟨0, rfl⟩ z0 zm rz

theorem must_exit_divergent (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z)
    (bad : ¬ OddBlockDescent.HasBound m) : ¬ Walk m :=
  fun g => bad (exit_divergent (descent g) below)

theorem must_exit_cycle
    (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z → OddBlockDescent.Reaches z 1)
    (b : OddBlockDescent.HasBound m) : ¬ Walk m :=
  fun g => exit_cycle (descent g) below b

#print axioms edge
#print axioms pair
#print axioms kind_eq
#print axioms cut
#print axioms from_cut
#print axioms entryBAC
#print axioms entryB27
#print axioms descent
#print axioms must_exit_divergent
#print axioms must_exit_cycle

end CollatzConjecture.OddPrefixReplace
