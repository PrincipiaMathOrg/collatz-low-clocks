import Collatz.Ledger.OddBlockPin

/-! # Equally spaced columns and the first block with a different count -/

namespace CollatzConjecture.OddBlock
open Function Finset
noncomputable section
set_option maxHeartbeats 3000000

/-- The state after t shortcuts and the odd count through these steps. -/
def atTime (x t : ℕ) : ℕ := shortcutStep^[t] x
def odds (x t : ℕ) : ℕ := shortcutOddCount t x

theorem time_add (x u v : ℕ) : atTime x (u+v) = atTime (atTime x u) v := by
  unfold atTime
  rw [Nat.add_comm, iterate_add_apply]

theorem odds_add (x u v : ℕ) :
    odds x (u+v) = odds x u + odds (atTime x u) v :=
  shortcutOddCount_add u v x

/-- All the first K length-s blocks have count c. -/
def Run (x s c K : ℕ) : Prop :=
  ∀ i < K, odds (atTime x (i*s)) s = c

/-- A marked date is a starting point where at least one block disagrees. -/
def Mark (x s c q t : ℕ) : Prop := ¬Run (atTime x t) s c (q-1)

variable {x s c q N K t i : ℕ}

theorem Run.mono (r : Run x s c K) (hi : i ≤ K) : Run x s c i :=
  fun j hj => r j (lt_of_lt_of_le hj hi)

theorem Run.prefix (r : Run x s c K) (hi : i ≤ K) : odds x (i*s) = i*c := by
  induction i with
  | zero => simp [odds,shortcutOddCount]
  | succ i ih =>
    rw [Nat.succ_mul, odds_add, ih (by omega), r i (by omega), Nat.succ_mul]

theorem Run.compare (r : Run x s c (q-1)) (hi : i < q) (t : ℕ) :
    i*c + odds (atTime x (i*s)) t = odds x t + odds (atTime x t) (i*s) := by
  rw [← r.prefix (i:=i) (by omega), ← odds_add, ← odds_add, Nat.add_comm (i*s)]

theorem Run.flat (r : Run x s c (q-1)) (t : ℕ) :
    (∀ i < q, odds (atTime x (i*s)) t = odds (atTime x (0*s)) t) ↔
      ¬Mark x s c q t := by
  have zero : atTime x (0*s) = x := by simp [atTime]
  rw [zero]
  constructor
  · intro h hm
    apply hm
    intro i hi
    have g (j : ℕ) (hj : j < q) : odds (atTime x t) (j*s) = j*c := by
      have k := r.compare hj t
      rw [h j hj] at k
      omega
    have a := g (i+1) (by omega)
    rw [Nat.succ_mul, odds_add, g i (by omega), Nat.succ_mul] at a
    omega
  · intro h i hi
    have p : Run (atTime x t) s c (q-1) := by
      by_contra bad
      exact h bad
    have k := r.compare hi t
    rw [p.prefix (i:=i) (by omega)] at k
    omega

def Apart (x s c q N : ℕ) : Prop :=
  ∀ t < N, ¬Mark x s c q t ∨ ¬Mark x s c q (t+1)

def table (r : Run x s c (q-1)) (sep : Apart x s c q N) : Rows q N where
  x i := atTime x (i*s)
  separate := fun t ht => (sep t ht).imp (r.flat t).mpr (r.flat (t+1)).mpr

theorem table_flat (r : Run x s c (q-1)) (sep : Apart x s c q N) (t : ℕ) :
    (table r sep).flat t ↔ ¬Mark x s c q t :=
  r.flat t

theorem first (r : Run x s c (q-1)) (sep : Apart x s c q N)
    (h : Run x s c K) (miss : odds (atTime x (K*s)) s ≠ c)
    (hi : i ≤ K) (pos : 0 < i) :
    (table r sep).jump ((K+1-i)*s) i := by
  let n := K+1-i
  have low (j : ℕ) (hj : j < i) : odds (atTime x (j*s)) (n*s) = n*c := by
    have a := h.prefix (i:=j+n) (by unfold n; omega)
    rw [Nat.add_mul, odds_add, h.prefix (i:=j) (by omega), Nat.add_mul] at a
    omega
  have diff : odds (atTime x (i*s)) (n*s) ≠ n*c := by
    intro e
    have a := odds_add x (i*s) (n*s)
    rw [h.prefix hi,e, ← Nat.add_mul, ← Nat.add_mul,
        show i+n=K+1 by unfold n; omega, Nat.succ_mul, Nat.succ_mul,
        odds_add, h.prefix (le_refl K)] at a
    omega
  change odds (atTime x (i*s)) (n*s) ≠ odds (atTime x (0*s)) (n*s) ∧
    ∀ j < i, odds (atTime x (j*s)) (n*s) = odds (atTime x (0*s)) (n*s)
  rw [low 0 pos]
  exact ⟨diff, low⟩

def Triple (x s c q t : ℕ) : Prop :=
  2 ≤ t ∧ Mark x s c q (t-2) ∧ Mark x s c q t ∧ Mark x s c q (t+2)

theorem table_cluster (r : Run x s c (q-1)) (sep : Apart x s c q N) (t : ℕ) :
    (table r sep).cluster t ↔ Triple x s c q t := by
  simp only [Rows.cluster, table_flat, not_not, Triple]

/-- Count the exceptional positions whose own centers are missing a neighbor. -/
theorem stride_count {S : Finset ℕ} {M : ℕ}
    (sep : Apart x s c q N)
    (h : Run x s c K) (miss : odds (atTime x (K*s)) s ≠ c)
    (hK : q-1 ≤ K) (hn : K*s+2 ≤ N)
    (hs : ∀ i ∈ S, i < q)
    (size : ∀ i ∈ S, 0 < atTime x (i*s) ∧ atTime x (i*s) ≤ M)
    (hx : ∀ i ∈ S, 0 < i → ¬Triple x s c q ((K+1-i)*s)) :
    S.card.choose 4 ≤ 4*M := by
  have r := h.mono hK
  apply (table r sep).count hs size
  intro i hi pi
  have l := hs i hi
  have a : (K+1-i)*s ≤ K*s := Nat.mul_le_mul_right _ (by omega)
  exact ⟨(K+1-i)*s, by omega,
    first r sep h miss (by omega) pi, fun g => hx i hi pi ((table_cluster r sep _).mp g)⟩

end

#print axioms Run.flat
#print axioms first
#print axioms stride_count

end CollatzConjecture.OddBlock
