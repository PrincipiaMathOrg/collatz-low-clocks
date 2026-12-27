import Collatz.Ledger.HLRatioStep

/-!
# Large gaps require cofinal affine jumps

The phases are indexed by the number of odd steps. No bound on
a difference of absolute shortcut dates is assumed.
-/

namespace CollatzConjecture.HLRatio

open Function Erdos1135.Tao HLPhaseBudget

variable {a x y i j k t n : ℕ} {b : ℤ} {X Y : Seq}

structure Chain (a : ℕ) (b : ℤ) (X : Seq) : Prop where
  escape : HasUnboundedOrbit a
  best : ∀ i : ℕ, Best a (b+i) (X i)

theorem exists_chain (p : Point a b x) (u : HasUnboundedOrbit a) :
    ∃ X, Chain a b X := by
  have v : Point a (b+↑(0:ℕ)) x := by simpa using p
  choose X h using fun i : ℕ => exists_best (v.iter i) u
  exact ⟨X,u,by simpa using h⟩

theorem Chain.unique (h : Chain a b X) (w : Chain a b Y) : X=Y := by
  funext i
  exact HLRatio.unique (h.best i) (w.best i) h.escape

theorem Chain.succ (h : Chain a b X) (i : ℕ) :
    Best a ((b+i)+1) (X (i+1)) := by
  simpa only [Nat.cast_add,Nat.cast_one,← add_assoc] using h.best (i+1)

theorem Chain.rise (h : Chain a b X) :
    StrictMono (fun i => pos (X i)) := by
  apply strictMono_nat_of_lt_succ
  exact fun i => (window (h.best i) (h.succ i) h.escape).1

theorem Chain.rule (h : Chain a b X) (i : ℕ) :
    syracuse (X i)=X (i+1) ∨ Jump (X i) (X (i+1)) :=
  HLRatio.rule (h.best i) (h.succ i) h.escape

theorem Chain.follows (h : Chain a b X)
    (ok : ∀ j, i ≤ j → j < i+k → ¬ Jump (X j) (X (j+1))) :
    syracuse^[k] (X i)=X (i+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',ih (fun j lo hi => ok j lo (by omega)),← Nat.add_assoc]
    exact (h.rule (i+k)).resolve_right (ok _ (by omega) (by omega))

theorem Chain.interval (h : Chain a b X) (p : Point a (b+i) y) :
    ∃ M, ∀ k ≥ M, 4 < syracuseExponent (syracuse^[k] y) →
      ∃ j, i ≤ j ∧ j < i+k ∧ Jump (X j) (X (j+1)) := by
  have z := (h.best i).point
  obtain ⟨M,c⟩ := exists_syracuse_common_hit_of_same_oddOffset p.odd z.odd p.phase z.phase
  refine ⟨M,fun k l v => ?_⟩
  by_contra! no
  have eq : syracuse^[k] y=syracuse^[k] (X i) := by
    rw [← Nat.sub_add_cancel l,iterate_add_apply,iterate_add_apply,c]
  rw [eq,h.follows no] at v
  exact (not_lt_of_ge ((h.best _).cap h.escape).2) v

theorem Chain.often (h : Chain a b X) (p : Point a b x)
    (big : ∀ M, ∃ k ≥ M, 4 < syracuseExponent (syracuse^[k] x)) :
    ∀ i, ∃ j ≥ i, Jump (X j) (X (j+1)) := by
  intro i
  have v : Point a (b+↑i) (syracuse^[i] x) := by
    simpa using (show Point a (b+↑(0:ℕ)) x by simpa using p).iter i
  obtain ⟨M,t⟩ := h.interval v
  obtain ⟨k,w,u⟩ := big (M+i)
  rw [← Nat.sub_add_cancel (show i ≤ k by omega),iterate_add_apply] at u
  obtain ⟨j,l,_,f⟩ := t (k-i) (by omega) u
  exact ⟨j,l,f⟩

#print axioms exists_chain
#print axioms Chain.unique
#print axioms Chain.rise
#print axioms Chain.rule
#print axioms Chain.follows
#print axioms Chain.interval
#print axioms Chain.often

end CollatzConjecture.HLRatio
