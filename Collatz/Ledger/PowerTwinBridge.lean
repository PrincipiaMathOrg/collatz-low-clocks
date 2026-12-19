import Collatz.Ledger.PowerTwinPrice

/-!
# Cutting the two purchases at one corner

Each of the two extra steps supplies both an input and a way home.
Every other step is in the strict rectangle. The diagonal subproblems
even have smaller diagonal cost.
-/
namespace CollatzConjecture.PowerTwinPrice
set_option maxHeartbeats 3700000
set_option maxRecDepth 65000
variable {d b a k l x y z : ℕ} {P : ℕ → Prop}

theorem cut_up (w : Reach d b a (k+1) l y) :
    Reach d b a k l y ∨
    ((k+1)%2=1 ∧ Reach d b a k l (9*(k+1)) ∧ Reach d b (27*(k+1)) k l y) := by
  induction w with
  | one => exact .inl .one
  | seed => exact .inl .seed
  | hop _ ih => exact ih.imp Reach.hop (fun h => ⟨h.1,h.2.1,.hop h.2.2⟩)
  | back _ ih => exact ih.imp Reach.back (fun h => ⟨h.1,h.2.1,.back h.2.2⟩)
  | left f _ ih => exact ih.imp (Reach.left f) (fun h => ⟨h.1,h.2.1,.left f h.2.2⟩)
  | right f _ ih => exact ih.imp (Reach.right f) (fun h => ⟨h.1,h.2.1,.right f h.2.2⟩)
  | down o h _ ih => exact ih.imp (Reach.down o h) (fun g => ⟨g.1,g.2.1,.down o h g.2.2⟩)
  | @up t o e _ ih =>
    by_cases lt : t ≤ k
    · exact ih.imp (Reach.up o lt) (fun h => ⟨h.1,h.2.1,.up o lt h.2.2⟩)
    have r : t=k+1 := by omega
    subst t
    exact .inr ⟨o,ih.elim id (fun h => h.2.1),.seed⟩

theorem cut_down (w : Reach d b a l (k+1) y) :
    Reach d b a l k y ∨
    ((k+1)%2=1 ∧ Reach d b a l k (27*(k+1)) ∧ Reach d b (9*(k+1)) l k y) := by
  induction w with
  | one => exact .inl .one
  | seed => exact .inl .seed
  | hop _ ih => exact ih.imp Reach.hop (fun h => ⟨h.1,h.2.1,.hop h.2.2⟩)
  | back _ ih => exact ih.imp Reach.back (fun h => ⟨h.1,h.2.1,.back h.2.2⟩)
  | left f _ ih => exact ih.imp (Reach.left f) (fun h => ⟨h.1,h.2.1,.left f h.2.2⟩)
  | right f _ ih => exact ih.imp (Reach.right f) (fun h => ⟨h.1,h.2.1,.right f h.2.2⟩)
  | up o h _ ih => exact ih.imp (Reach.up o h) (fun g => ⟨g.1,g.2.1,.up o h g.2.2⟩)
  | @down t o e _ ih =>
    by_cases lt : t ≤ k
    · exact ih.imp (Reach.down o lt) (fun h => ⟨h.1,h.2.1,.down o lt h.2.2⟩)
    have r : t=k+1 := by omega
    subst t
    exact .inr ⟨o,ih.elim id (fun h => h.2.1),.seed⟩

structure Legs (d b a y x z : ℕ) : Prop where
  up_odd : x%2=1
  down_odd : z%2=1
  up_in : Reach d b a (x-1) (z-1) (9*x)
  down_in : Reach d b a (x-1) (z-1) (27*z)
  up_out : Reach d b (27*x) (x-1) (z-1) y
  down_out : Reach d b (9*z) (x-1) (z-1) y

def Cross (d b x z : ℕ) :=
  Reach d b (9*x) (x-1) (z-1) (27*x) ∨ Reach d b (27*z) (x-1) (z-1) (9*z) ∨
  Reach d b (9*x) (x-1) (z-1) (9*z) ∨ Reach d b (27*z) (x-1) (z-1) (27*x)

theorem Legs.pay (t : Legs d b a y x z) (u : Cross d b x z) :
    Reach d b a (x-1) (z-1) y := by
  rcases u with h|h|h|h
  · exact (t.up_in.trans h).trans t.up_out
  · exact (t.down_in.trans h).trans t.down_out
  · exact (t.up_in.trans h).trans t.down_out
  exact (t.down_in.trans h).trans t.up_out

theorem Corner.legs (c : Corner d b a y x z) : Legs d b a y x z := by
  have hx:=c.xpos
  have hz:=c.zpos
  obtain ⟨i,rfl⟩ : ∃ i, x=i+1 := ⟨x-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, z=j+1 := ⟨z-1,by omega⟩
  obtain ⟨o,h,t⟩:=(cut_up c.add_up).resolve_left c.out
  obtain ⟨u,g,q⟩:=(cut_down c.add_down).resolve_left c.out
  exact ⟨o,u,h,g,t,q⟩

theorem Corner.blocked (c : Corner d b a y x z) : ¬Cross d b x z :=
  fun w => c.out (c.legs.pay w)

abbrev Label (d b a x z : ℕ) := Reach d b a (x-1) (z-1)

theorem Corner.up (c : Corner d b a y x z) : PowerTritFirst.Gap (Label d b a x z) x ∧
    PowerTritFirst.Prior (Label d b a x z) x :=
  ⟨⟨c.legs.up_odd,c.legs.up_in,fun h => c.out (h.trans c.legs.up_out)⟩,
    fun _ h o => .up o (by omega)⟩

theorem Corner.down (c : Corner d b a y x z) : PowerReverseFirst.Gap (Label d b a x z) z ∧
    PowerReverseFirst.Prior (Label d b a x z) z :=
  ⟨⟨c.legs.down_odd,c.legs.down_in,fun h => c.out (h.trans c.legs.down_out)⟩,
    fun _ h o => .down o (by omega)⟩

theorem Corner.ne (c : Corner d b a y x z) : x≠z :=
  PowerReverseFirst.distinct c.down.1 c.up.1

theorem Corner.early_up (c : Corner d b a y x z) (e : x<z) :
    Reach d b a (x-1) (x-1) (9*x) ∧ Reach d b (27*x) (x-1) (x-1) y := by
  have p:=c.xpos
  obtain ⟨i,rfl⟩ : ∃ i, x=i+1 := ⟨x-1,by omega⟩
  have w:=c.diagonal
  rw [min_eq_left e.le] at w
  obtain ⟨_,h,t⟩:=(cut_up w).resolve_left (fun q => c.out (q.mono le_rfl (by omega)))
  constructor
  · exact (cut_down h).resolve_right (fun u => c.up.1.2.2 (u.2.1.mono le_rfl (by omega)))
  exact (cut_down t).resolve_right
    (fun u => c.out (c.legs.up_in.trans (u.2.2.mono le_rfl (by omega))))

theorem Corner.early_down (c : Corner d b a y x z) (e : z<x) :
    Reach d b a (z-1) (z-1) (27*z) ∧ Reach d b (9*z) (z-1) (z-1) y := by
  have p:=c.zpos
  obtain ⟨i,rfl⟩ : ∃ i, z=i+1 := ⟨z-1,by omega⟩
  have w:=c.diagonal
  rw [min_eq_right e.le] at w
  obtain ⟨_,h,t⟩:=(cut_down w).resolve_left (fun q => c.out (q.mono (by omega) le_rfl))
  constructor
  · exact (cut_up h).resolve_right (fun u => c.down.1.2.2 (u.2.1.mono (by omega) le_rfl))
  exact (cut_up t).resolve_right
    (fun u => c.out (c.legs.down_in.trans (u.2.2.mono (by omega) le_rfl)))

/-- The two directions can be proved together. Even when x and z differ
greatly, it suffices to recurse strictly below the smaller index. -/
theorem by_price (d b : ℕ) (F : ℕ → ℕ → Prop)
    (base : ∀ a y, 0<y → Reach d b a 0 0 y → F a y)
    (up : ∀ a y x z, 0<y → Corner d b a y x z → x<z → F a (9*x) → F (27*x) y → F a y)
    (down : ∀ a y x z, 0<y → Corner d b a y x z → z<x → F a (27*z) → F (9*z) y → F a y)
    (a y : ℕ) (p : 0<y) : F a y := by
  suffices ∀ k a y, 0<y → Reach d b a k k y → F a y from
    this _ a y p (up_total _ _ _ (203*y) p)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a y g w
    by_cases t : Reach d b a 0 0 y
    · exact base a y g t
    obtain ⟨x,z,c⟩:=corner g t
    have r:=c.earliest k w
    have e:=c.ne
    have u:=c.xpos
    have v:=c.zpos
    rcases lt_or_gt_of_ne e with q|q
    · obtain ⟨h,t⟩:=c.early_up q
      exact up _ _ _ _ g c q (ih (x-1) (by omega) _ _ (by omega) h)
        (ih (x-1) (by omega) _ _ g t)
    obtain ⟨h,t⟩:=c.early_down q
    exact down _ _ _ _ g c q (ih (z-1) (by omega) _ _ (by omega) h)
      (ih (z-1) (by omega) _ _ g t)

#print axioms cut_up
#print axioms cut_down
#print axioms Legs.pay
#print axioms Corner.legs
#print axioms Corner.blocked
#print axioms Corner.up
#print axioms Corner.down
#print axioms Corner.ne
#print axioms Corner.early_up
#print axioms Corner.early_down
#print axioms by_price
end CollatzConjecture.PowerTwinPrice
