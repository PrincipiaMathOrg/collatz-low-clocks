import Collatz.Ledger.HLScopeLagScore

/-!
# Signed schedules from interlacing integer dates

For any d and L, an interval begins at the current mark plus L+1 and
ends at the next mark plus L. These intervals are disjoint. When the
d-th following mark equals either endpoint, keep the other. For binary
gaps this only requires the mark to belong to the interval.
-/

namespace CollatzConjecture.HLScopeInterlace

open HLScopeFilter HLScopeLagScore

def Interlace (e : ℕ → ℕ) (d L : ℕ) : Prop :=
  ∀ i, date e i + L + 1 ≤ date e (i+d) ∧ date e (i+d) ≤ date e (i+1) + L

def Switch (e : ℕ → ℕ) (d L : ℕ) : Prop :=
  ∀ i, date e (i+d) = date e i + L + 1 ∨ date e (i+d) = date e (i+1) + L

def p (L : ℕ) : Terms := [(0,2^(L+1)),(1,2^L)]
def q (d : ℕ) : Terms := [(d,1)]
def w (e : ℕ → ℕ) (d L i : ℕ) :=
  if date e (i+d) = date e i + L + 1 then date e (i+1) + L else date e i + L + 1

variable {x e : ℕ → ℕ} {d L : ℕ}

theorem leading_p (L : ℕ) : leading (p L) = 5*2^L := by
  simp only [p,leading,pow_zero,pow_succ]
  ring

theorem leading_q (d : ℕ) : leading (q d) = 3^d := by simp [q,leading]

theorem Interlace.switch (l : Interlace e d L) (bin : ∀ i, e i ≤ 2) : Switch e d L := by
  intro i
  have := l i
  rw [date] at this ⊢
  have := bin i
  omega

theorem interval (h : Marks x e) (d L i : ℕ) :
    date e i + L + 1 ≤ w e d L i ∧ w e d L i ≤ date e (i+1) + L := by
  have : date e i < date e (i+1) := h.inc (Nat.lt_succ_self i)
  unfold w
  split <;> omega

theorem w_lower (h : Marks x e) (_l : Interlace e d L) (i : ℕ) :
    date e i + L + 1 ≤ w e d L i := (interval h d L i).1

theorem w_inc (h : Marks x e) (d L : ℕ) : StrictMono (w e d L) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have b := (interval h d L i).2
  exact Nat.lt_of_succ_le (le_trans (Nat.succ_le_succ b) (interval h d L (i+1)).1)

theorem powers (l : Switch e d L) (i : ℕ) :
    dot (p L) (power e) i = dot (q d) (power e) i + 1*2^(w e d L i) := by
  simp only [p,q,power,dot,one_mul,Nat.add_zero]
  unfold w
  split
  next a =>
    rw [a, Nat.add_assoc (date e i) L 1,pow_add (2:ℕ) (date e i),
      pow_add (2:ℕ) (date e (i+1))]
    ring
  next a =>
    rw [(l i).resolve_left a,Nat.add_assoc (date e i) L 1,pow_add (2:ℕ) (date e i),
      pow_add (2:ℕ) (date e (i+1))]
    ring

theorem switch_schedule (h : Marks x e) (l : Switch e d L) (hi : 3^d < 5*2^L) :
    Schedule x e (p L) (q d) d 1 (w e d L) := by
  have hd : 1 ≤ d := by
    by_contra! bad
    have v := l 0
    have u : date e 0 < date e (0+1) := h.inc (Nat.lt_succ_self 0)
    rw [show d=0 by omega,Nat.add_zero] at v
    omega
  refine ⟨h,?_,?_,?_,by decide,w_inc h d L,powers l,?_⟩
  · simp [Fits,p,hd]
  · simp [Fits,q]
  · rwa [leading_p,leading_q]
  · simp [Nat.ModEq,Nat.mod_one]

theorem schedule (h : Marks x e) (bin : ∀ i, e i ≤ 2) (l : Interlace e d L)
    (hi : 3^d < 5*2^L) : Schedule x e (p L) (q d) d 1 (w e d L) :=
  switch_schedule h (l.switch bin) hi

theorem switch_cheap (h : Marks x e) (lo : 3*2^L < 3^d) :
    leading (p L) < leading (q d) + 1*2^(w e d L 0) := by
  have v : L+1 ≤ w e d L 0 := by simpa [date] using (interval h d L 0).1
  have b := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) v
  rw [pow_succ] at b
  rw [leading_p,leading_q]
  omega

theorem cheap (h : Marks x e) (_l : Interlace e d L) (lo : 3*2^L < 3^d) :
    leading (p L) < leading (q d) + 1*2^(w e d L 0) := switch_cheap h lo

/-- A sufficient condition on any minimum which prices signed schedules. -/
def Protected (x e : ℕ → ℕ) : Prop :=
  ∀ {p q : Terms} {d D : ℕ} {w : ℕ → ℕ}, Schedule x e p q d D w →
    leading q + D*2^(w 0) ≤ leading p

theorem no_switch (h : Marks x e) (m : Protected x e)
    (lo : 3*2^L < 3^d) (hi : 3^d < 5*2^L) : ¬Switch e d L :=
  fun l => (not_lt_of_ge (m (switch_schedule h l hi))) (switch_cheap h lo)

theorem no_interlace (h : Marks x e) (m : Protected x e) (bin : ∀ i, e i ≤ 2)
    (lo : 3*2^L < 3^d) (hi : 3^d < 5*2^L) : ¬Interlace e d L :=
  fun l => no_switch h m lo hi (l.switch bin)

theorem no_short_runs (h : Marks x e) (m : Protected x e)
    (bin : ∀ i, e i ≤ 2) (fast : ∀ i, e i + e (i+1) + e (i+2) ≥ 4)
    (slow : ∀ i, e (i+1) + e (i+2) ≤ 3) : False := by
  apply no_interlace (d:=3) (L:=3) h m bin (by decide) (by decide)
  intro i
  have := fast i
  have := slow i
  rw [date,date,date]
  omega

theorem protected_least (hm : HLScopeScore.Least (x 0)) : Protected x e :=
  fun s => s.obstruction hm

#print axioms switch_schedule
#print axioms schedule
#print axioms cheap
#print axioms no_switch
#print axioms no_interlace
#print axioms no_short_runs

end CollatzConjecture.HLScopeInterlace
