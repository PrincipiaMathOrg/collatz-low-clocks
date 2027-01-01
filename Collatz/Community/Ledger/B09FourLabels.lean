import Collatz.Community.Ledger.B09ForkGraph

/-! A uniform separation test for progressions. The witnesses use only
unconditional paths and pairs of opposite-parity links. -/
namespace CollatzConjecture.B09FourLabels
open AdjacentSmoothTransport B09BottomDescent B09ForkGraph
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

abbrev Seq := ℕ → ℕ

inductive Join (H : Seq) : Seq → Seq → Prop where
  | refl (x : Seq) : Join H x x
  | step (x : Seq) : Join H x (fun t => shortcutStep (x t))
  | row (x : Seq) (earlier : ∀ t, 0 < x t ∧ Bottom (x t) ∧ x t < H t) :
    Join H x (fun t => 9*x t-1)
  | symm {x y : Seq} : Join H x y → Join H y x
  | trans {x y z : Seq} : Join H x y → Join H y z → Join H x z

def run (s : Seq) (i : ℕ) : Seq := fun t => 3^i*s t-1

inductive Place where
  | a | b | c | d

def paint (c d : Bool) : Place → Bool
  | .a => false
  | .b => true
  | .c => c
  | .d => d

def Cross (H : Seq) (v : Place → Seq) (f : Place → Bool) (s : Seq) (i : ℕ) : Prop :=
  ∃ x y, Join H (v x) (run s i) ∧ Join H (v y) (run s (i+1)) ∧ f x ≠ f y

def Blocked (H : Seq) (v : Place → Seq) (f : Place → Bool) : Prop :=
  ∃ s : Seq, (∀ t, 0 < s t) ∧ ∃ i j : ℕ, i%2 ≠ j%2 ∧
    Cross H v f s i ∧ Cross H v f s j

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem joined {H x y : Seq} (h : Join H x y) (t : ℕ) (paid : Paid P (H t)) :
    P (x t) ↔ P (y t) := by
  induction h with
  | refl _ => rfl
  | step x => exact inv _
  | row x earlier => exact paid _ (earlier t).1 (earlier t).2.1 (earlier t).2.2
  | symm _ ih => exact ih.symm
  | trans _ _ ih ig => exact ih.trans ig

theorem opposite (s : Seq) (t i j : ℕ) (pos : 0 < s t) (par : i%2 ≠ j%2) :
    (P (run s i t) ↔ P (run s (i+1) t)) ∨
    (P (run s j t) ↔ P (run s (j+1) t)) := by
  obtain ⟨r,odd,h⟩ := coupled inv (s t) 0 0 pos
  have e (k : ℕ) : 3^k%4 = 3^(k%2)%4 := by
    conv => lhs; rw [← Nat.mod_add_div k 2, pow_add, pow_mul, Nat.mul_mod]
    have h4 (l : ℕ) : (3^2)^l%4=1 := by
      induction l with
      | zero => decide
      | succ l ih => rw [pow_succ,Nat.mul_mod,ih];decide
    rw [h4,mul_one,Nat.mod_mod]
  have g (k : ℕ) (h3 : 3^(k%2)*(r%4)%4=3) : P (run s k t) ↔ P (run s (k+1) t) := by
    have hh : 3^k*r%4=3 := by
      rw [Nat.mul_mod,e,←Nat.mul_mod, Nat.mul_mod (3^(k%2)) r]
      simpa only [Nat.mul_mod, Nat.mod_mod] using h3
    simpa [value,jet,run] using h k hh
  have u : i%2=0 ∧ j%2=1 ∨ i%2=1 ∧ j%2=0 := by omega
  have z : r%4=1 ∨ r%4=3 := by omega
  rcases u with ⟨hi,hj⟩|⟨hi,hj⟩ <;> rcases z with hr|hr
  · right; apply g;rw [hj,hr];decide
  · left; apply g;rw [hi,hr];decide
  · left; apply g;rw [hi,hr];decide
  · right; apply g;rw [hj,hr];decide

/-- Reflection across two matching pairs. The distance j-i can be arbitrarily large. -/
theorem reflect (s : Seq) (t i j : ℕ) (pos : 0 < s t) (par : i%2 ≠ j%2)
    (outer : P (run s i t) ↔ P (run s (j+2) t))
    (inner : P (run s (i+2) t) ↔ P (run s j t)) :
    P (run s (i+1) t) ↔ P (run s (j+1) t) := by
  have h := opposite inv s t i j pos par
  have e := opposite inv s t (i+1) (j+1) pos (by omega)
  have f := opposite inv s t i (i+1) pos (by omega)
  have g := opposite inv s t j (j+1) pos (by omega)
  by_cases a : P (run s i t) ↔ P (run s (i+1) t)
  · by_cases b : P (run s (j+1) t) ↔ P (run s (j+2) t)
    · exact a.symm.trans (outer.trans b.symm)
    · exact (e.resolve_right b).trans (inner.trans (g.resolve_right b))
  · exact (f.resolve_left a).trans (inner.trans (h.resolve_left a))

theorem four {H : Seq} {v : Place → Seq} (cover : ∀ c d, Blocked H v (paint c d))
    (t : ℕ) (paid : Paid P (H t)) : P (v .a t) ↔ P (v .b t) := by
  classical
  by_contra bad
  let f (x : Place) : Bool := decide (¬ (P (v .a t) ↔ P (v x t)))
  have f0 : f = paint (f .c) (f .d) := by
    funext x
    cases x with
    | a => simp [f,paint]
    | b => simp [f,paint,bad]
    | c => rfl
    | d => rfl
  have block : Blocked H v f := f0.symm ▸ cover (f .c) (f .d)
  obtain ⟨s,pos,i,j,par,hi,hj⟩ := block
  have deny (k : ℕ) (cross : Cross H v f s k)
      (same : P (run s k t) ↔ P (run s (k+1) t)) : False := by
    obtain ⟨lhs,rhs,u,w,ne⟩ := cross
    have h := (joined inv u t paid).trans (same.trans (joined inv w t paid).symm)
    apply ne
    unfold f
    simp only [h]
  exact (opposite inv s t i j (pos t) par).elim (deny i hi) (deny j hj)

theorem b09 {j : Seq} {v : Place → Seq}
    (ha : v .a = fun t => 48340+59049*j t)
    (hb : v .b = fun t => 48341+59049*j t)
    (cover : ∀ c d, Blocked (fun t => b9 (j t)) v (paint c d))
    (t : ℕ) (paid : Paid P (b9 (j t))) : Q P (b9 (j t)) := by
  have h := four inv cover t paid
  rw [ha,hb] at h
  rw [nine inv]
  unfold Near
  simpa only [← Nat.add_assoc] using h

/-- No list of branches or depth bound is an input to this criterion. -/
theorem criterion (j : Seq)
    (test : Join (fun t => b9 (j t)) (fun t => 48340+59049*j t) (fun t => 48341+59049*j t) ∨
      ∃ v : Place → Seq, v .a = (fun t => 48340+59049*j t) ∧
        v .b = (fun t => 48341+59049*j t) ∧
        ∀ c d, Blocked (fun t => b9 (j t)) v (paint c d))
    (t : ℕ) (paid : Paid P (b9 (j t))) : Q P (b9 (j t)) := by
  rcases test with h|⟨v,ha,hb,blocked⟩
  · have e := joined inv h t paid
    rw [nine inv]
    unfold Near
    simpa only [← Nat.add_assoc] using e
  exact b09 inv ha hb blocked t paid

end CollatzConjecture.B09FourLabels
