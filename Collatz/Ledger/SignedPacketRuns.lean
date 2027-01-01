import Collatz.Ledger.SignedPacketSwitch

/-!
# Independent lengths of 110 and 101 packet runs

At a packet boundary write the shortcut value as 2*v - 5. Packet b = 0
means 110 and b = 1 means 101. The only recurrence is 8*v' = 9*v + b.

The input assumptions contain no output or visitor trajectory. A finite
invariant is checked for every permitted next digit. The code in
collatz/code/hart_leen_runs.py independently constructs the lists.
-/

namespace CollatzConjecture.SignedPacketRuns

open SignedPacketSwitch Function

/-- After a digit change the new symbol must last for the stated minimum.
There is no condition on the length of the first, possibly partial run. -/
def Runs (z o : ℕ) (b : ℕ → ℕ) : Prop :=
  (∀ i, b i ≤ 1) ∧
  ∀ i, b i ≠ b (i+1) → ∀ j < (if b (i+1) = 0 then z else o),
    b (i+1+j) = b (i+1)

def Stream (x : ℕ) (b v : ℕ → ℕ) : Prop :=
  v 0 = x ∧ ∀ i, 8 * v (i+1) = 9 * v i + b i

structure State where
  f : Chart
  last : ℕ
  wait : ℕ
  deriving DecidableEq

def Next (s t : State) (z o b : ℕ) : Prop :=
  t.last = b ∧
  t.wait = (if s.last = b then s.wait-1 else (if b = 0 then z else o) - 1) ∧
  (Edge.mk s.f t.f 8 9 b 3 ((8 - (s.f.a*b + s.f.d) % 8) * s.f.q % 8)).valid

instance (s t : State) (z o b : ℕ) : Decidable (Next s t z o b) := by
  unfold Next
  infer_instance

/-- The last two constants are just common bounds for the three lists. -/
def Closed (L : List State) (z o : ℕ) : Prop :=
  ∀ s ∈ L, 0 < s.f.a ∧ s.f.q ≤ 2187 ∧ s.f.d ≤ 20000 ∧
    ∀ b ∈ [0,1], (s.wait = 0 ∨ s.last = b) → ∃ t ∈ L, Next s t z o b

instance (L : List State) (z o : ℕ) : Decidable (Closed L z o) := by
  unfold Closed
  infer_instance

/-- A state has just consumed the digit at position i. -/
private def Ready (s : State) (b : ℕ → ℕ) (i : ℕ) : Prop :=
  s.last = b i ∧ ∀ j < s.wait, b (i+1+j) = s.last

/-- The finite invariant proves existence of the comparison along any
admissible infinite input. The visitor can start at any output clock. -/
theorem visitor {L : List State} {z o x y k : ℕ} {b v : ℕ → ℕ} {s₀ : State}
    (hc : Closed L z o) (hs : s₀ ∈ L) (hx : 0 < x)
    (hv : Stream x b v) (hr : Runs z o b) (hb : s₀.last = b 0)
    (hh : ∀ j < s₀.wait, b (1+j) = s₀.last)
    (hy : s₀.f.atValue (v 1) (shortcutStep^[k] y)) : HasUnboundedOrbit y := by
  have walk (i : ℕ) : ∃ s ∈ L, Ready s b i ∧
      ∃ l : ℕ, s.f.atValue (v (i+1)) (shortcutStep^[l] y) := by
    induction i with
    | zero => exact ⟨s₀,hs,⟨hb,hh⟩,k,hy⟩
    | succ i ih =>
      obtain ⟨s,hmem,⟨hl,hw⟩,l,hlv⟩ := ih
      have legal : s.wait = 0 ∨ s.last = b (i+1) := by
        by_cases h : s.wait = 0
        · exact Or.inl h
        · exact Or.inr (hw 0 (by omega)).symm
      have hd : b (i+1) ∈ ([0,1] : List ℕ) := by
        have := hr.1 (i+1)
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      obtain ⟨t,ht,htl,htw,he⟩ := (hc s hmem).2.2.2 _ hd legal
      refine ⟨t,ht,⟨htl,?_⟩,3+l,?_⟩
      · intro j hj
        rw [htw] at hj
        by_cases ha : s.last = b (i+1)
        · rw [ite_eq_left ha] at hj
          rw [htl, ← ha, show i.succ+1+j = i+1+(j+1) by omega]
          exact hw (j+1) (by omega)
        · rw [ite_eq_right ha] at hj
          rw [htl, show i.succ+1+j = i+1+(j+1) by omega]
          exact hr.2 i (by rwa [hl] at ha) (j+1) (by omega)
      · rw [iterate_add_apply]
        exact Edge.advance he (hv.2 (i+1)) hlv
  have grow (i : ℕ) : i < v i := by
    induction i with
    | zero => simpa [hv.1] using hx
    | succ i ih =>
      have hi := hv.2 i
      omega
  intro M
  let i := 2187*M+20000
  obtain ⟨s,hm,_,l,hl⟩ := walk i
  obtain ⟨ha,hq,hd,_⟩ := hc s hm
  obtain ⟨n,hn⟩ := exists_collatzIterate_eq_shortcutIterate l y
  refine ⟨n, ?_⟩
  rw [hn]
  by_contra! hyM
  have upper : s.f.q*shortcutStep^[l] y + s.f.d ≤ i :=
    Nat.add_le_add (Nat.mul_le_mul hq hyM) hd
  unfold Chart.atValue at hl
  rw [hl] at upper
  have hlower := Nat.le_mul_of_pos_left (v (i+1)) ha
  have := grow (i+1)
  omega

def wide : List State := [
  ⟨⟨1693,729,7290,0⟩, 0, 0⟩,
  ⟨⟨1693,729,7775,0⟩, 1, 3⟩,
  ⟨⟨1693,2187,7865,0⟩, 1, 2⟩,
  ⟨⟨1693,2187,6326,0⟩, 1, 1⟩,
  ⟨⟨1693,729,5597,0⟩, 1, 0⟩,
  ⟨⟨1693,729,5841,0⟩, 0, 1⟩,
  ⟨⟨1693,243,5994,0⟩, 0, 0⟩,
  ⟨⟨1693,729,6561,0⟩, 0, 0⟩,
  ⟨⟨1693,243,6803,0⟩, 1, 3⟩,
  ⟨⟨1693,243,6804,0⟩, 0, 0⟩,
  ⟨⟨1693,2187,7046,0⟩, 1, 3⟩,
  ⟨⟨1693,729,6407,0⟩, 1, 2⟩]
def short : List State := [
  ⟨⟨73,27,188,0⟩, 1, 1⟩,
  ⟨⟨73,27,197,0⟩, 1, 0⟩,
  ⟨⟨73,27,198,0⟩, 0, 1⟩,
  ⟨⟨73,27,189,0⟩, 0, 0⟩]
def freeZero : List State := [
  ⟨⟨365,243,562,0⟩, 1, 2⟩,
  ⟨⟨365,243,526,0⟩, 1, 1⟩,
  ⟨⟨365,81,445,0⟩, 1, 0⟩,
  ⟨⟨365,81,450,0⟩, 0, 0⟩,
  ⟨⟨365,81,405,0⟩, 0, 0⟩,
  ⟨⟨365,81,481,0⟩, 1, 2⟩,
  ⟨⟨365,81,400,0⟩, 1, 2⟩,
  ⟨⟨365,81,445,0⟩, 1, 1⟩]

set_option maxHeartbeats 2500000 in
private theorem tables : Closed wide 2 4 ∧ Closed short 2 2 ∧ Closed freeZero 1 3 := by
  decide +kernel

private def firstWide : Edge :=
  ⟨⟨1693,2,10,0⟩, ⟨1693,729,7290,0⟩, 8,6561,0,2,3⟩
private def firstShort : Edge :=
  ⟨⟨1971,2,7,0⟩, ⟨73,27,188,0⟩, 8,6561,1,2,3⟩
private def firstFree : Edge :=
  ⟨⟨365,2,3,0⟩, ⟨365,243,562,0⟩, 8,2187,1,2,3⟩

private theorem starts : firstWide.valid ∧ firstShort.valid ∧ firstFree.valid := by
  decide +kernel

/-- Opening with at least four zero packets. Subsequent one runs have
length at least four and the other zero runs have length at least two. -/
theorem wide_descent {w : ℕ} {b v : ℕ → ℕ} (hw : 0 < w)
    (hv : Stream (729*w) b v) (h : b 0 = 0) (hr : Runs 2 4 b) :
    ∃ y, 0 < y ∧ y < 1024*w-5 ∧ HasUnboundedOrbit y := by
  have he : 8 * v 1 = 9 * v 0 + b 0 := hv.2 0
  rw [hv.1,h] at he
  let y := (1693*w-10)/2
  have eq : firstWide.src.atValue w y := by
    change 2*y+10 = 1693*w+0
    dsimp only [y]
    omega
  refine ⟨y, by dsimp only [y]; omega, by dsimp only [y]; omega, ?_⟩
  apply visitor (s₀ := ⟨firstWide.dst,0,0⟩) (k := 2) tables.1
    (by decide) (by positivity) hv hr h.symm (by intro j hj; exact False.elim (Nat.not_lt_zero j hj))
  apply Edge.advance starts.1 _ eq
  change 8 * v 1 = 6561*w+0
  omega

/-- Exactly three opening zeros. Both run minima in the remainder may
be reduced to two, including the first pair of ones. -/
theorem short_descent {w : ℕ} {b v : ℕ → ℕ} (hw : 0 < w)
    (hv : Stream (729*w) b v) (h : b 0 = 1) (h1 : b 1 = 1) (hr : Runs 2 2 b) :
    ∃ y, 0 < y ∧ y < 1024*w-5 ∧ HasUnboundedOrbit y := by
  have he : 8 * v 1 = 9 * v 0 + b 0 := hv.2 0
  rw [hv.1,h] at he
  let y := (1971*w-7)/2
  have eq : firstShort.src.atValue w y := by
    change 2*y+7 = 1971*w+0
    dsimp only [y]
    omega
  refine ⟨y, by dsimp only [y]; omega, by dsimp only [y]; omega, ?_⟩
  apply visitor (s₀ := ⟨firstShort.dst,1,1⟩) (k := 2) tables.2.1
    (by decide) (by positivity) hv hr h.symm
  · intro j hj
    change j < 1 at hj
    rw [show j = 0 by omega]
    exact h1
  · apply Edge.advance starts.2.1 _ eq
    change 8 * v 1 = 6561*w+1
    omega

/-- A unified family. The start is 2*(8^3*w)-5. No length upper
bound, no periodicity assumption and no extra trit condition. -/
theorem independent_runs {w : ℕ} {b v : ℕ → ℕ} (hw : 0 < w)
    (hv : Stream (729*w) b v) (hr : Runs 2 4 b)
    (h1 : b 0 = 1 → b 1 = 1) :
    ∃ y, 0 < y ∧ y < 1024*w-5 ∧ HasUnboundedOrbit y := by
  by_cases h : b 0 = 0
  · exact wide_descent hw hv h hr
  have h' : b 0 = 1 := by have := hr.1 0; omega
  apply short_descent hw hv h' (h1 h')
  refine ⟨hr.1, fun i hi j hj => hr.2 i hi j ?_⟩
  have hj2 : j < 2 := by simpa using hj
  split <;> omega

/-- Use any price which dominates the third comparison. -/
theorem free_zero_transfer {m u : ℕ} {b v : ℕ → ℕ} (hu : 0 < u)
    (hv : Stream (243*u) b v) (h : b 0 = 1) (h1 : b 1 = 1) (h2 : b 2 = 1)
    (hr : Runs 1 3 b) (price : 365*u < 2*m+3) :
    ∃ y, 0 < y ∧ y < m ∧ HasUnboundedOrbit y := by
  have he : 8 * v 1 = 9 * v 0 + b 0 := hv.2 0
  rw [hv.1,h] at he
  let y := (365*u-3)/2
  have eq : firstFree.src.atValue u y := by
    change 2*y+3 = 365*u+0
    dsimp only [y]
    omega
  refine ⟨y, by dsimp only [y]; omega, by dsimp only [y]; omega, ?_⟩
  apply visitor (s₀ := ⟨firstFree.dst,1,2⟩) (k := 2) tables.2.2
    (by decide) (by positivity) hv hr h.symm
  · intro j hj
    change j < 2 at hj
    rcases (show j = 0 ∨ j = 1 by omega) with h0|h0 <;> rw [h0]
    · exact h1
    · exact h2
  · apply Edge.advance starts.2.2 _ eq
    change 8 * v 1 = 2187*u+1
    omega

/-- The first zero run can be any length from 3 to 8. No restriction
at all on subsequent positive zero-run lengths. -/
theorem free_zero_descent {n w : ℕ} {b v : ℕ → ℕ} (hw : 0 < w)
    (hlo : 3 ≤ n) (hhi : n ≤ 8)
    (hv : Stream (9^n*w) b v) (h : b 0 = 1) (h1 : b 1 = 1) (h2 : b 2 = 1)
    (hr : Runs 1 3 b) :
    ∃ y, 0 < y ∧ y < 2*8^n*w-5 ∧ HasUnboundedOrbit y := by
  have he : 9^n*w = 243 * (3^(2*n-5)*w) := by
    interval_cases n <;> norm_num <;> ring
  rw [he] at hv
  apply free_zero_transfer (by positivity) hv h h1 h2 hr
  interval_cases n <;> norm_num <;> omega

theorem must_break_run_rule {w : ℕ} {b v : ℕ → ℕ} (hw : 0 < w)
    (hv : Stream (729*w) b v) (h1 : b 0 = 1 → b 1 = 1)
    (hmin : ∀ y, 0 < y → y < 1024*w-5 → HasBoundedOrbit y) : ¬ Runs 2 4 b := by
  intro hr
  obtain ⟨y,hp,hl,hu⟩ := independent_runs hw hv hr h1
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp hu (hmin y hp hl)

#print axioms visitor
#print axioms wide_descent
#print axioms short_descent
#print axioms independent_runs
#print axioms free_zero_transfer
#print axioms free_zero_descent
#print axioms must_break_run_rule

end CollatzConjecture.SignedPacketRuns
