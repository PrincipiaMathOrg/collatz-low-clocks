import Collatz.Community.Ledger.SparseProfile214AffineRigidity

namespace CollatzConjecture.TernaryCofinality

def run : Nat → Nat → Nat
  | 0, x => x
  | t+1, x => 262144 * run t x + 19418

private theorem run_add (s t x : Nat) : run (s+t) x = run t (run s x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change 262144 * run (s+t) x + 19418 = 262144 * run t (run s x) + 19418
    rw [ih]

/-- A jump has a ternary-unit multiplier at every depth. -/
theorem jump (n : Nat) : ∃ v, ∀ x,
    run (3^n) x = x + 3^n * (3*v+1) * (27*x+2) := by
  induction n with
  | zero =>
    refine ⟨3236, ?_⟩
    intro x
    simp only [Nat.pow_zero, run]
    omega
  | succ n ih =>
    obtain ⟨v, h⟩ := ih
    let d := 3^n * (3*v+1)
    let w := 9*d
    refine ⟨v+(3*v+1)*(w+w*w), ?_⟩
    intro x
    rw [Nat.pow_succ, show 3^n * 3 = (3^n + 3^n) + 3^n by omega,
      run_add, run_add, h, h, h]
    dsimp [w,d]
    grind

private theorem jump_digit (n x : Nat) : ∃ u, run (3^n) x = x + 3^n * (3*u+2) := by
  obtain ⟨v,h⟩ := jump n
  refine ⟨(3*v+1)*(9*x)+2*v, ?_⟩
  rw [h]
  grind

private theorem reach (n r x : Nat) (hx : r ≤ x) :
    ∃ t q, run t x = r + 3^n*q := by
  induction n with
  | zero =>
    refine ⟨0, x-r, ?_⟩
    simp only [run, Nat.pow_zero, Nat.one_mul]
    omega
  | succ n ih =>
    obtain ⟨t,q,h⟩ := ih
    obtain ⟨u,hu⟩ := jump_digit n (run t x)
    obtain ⟨v,hv⟩ := jump_digit n (run (3^n) (run t x))
    by_cases h0 : q%3 = 0
    · refine ⟨t,q/3,?_⟩
      rw [h, Nat.pow_succ, Nat.mul_assoc, show 3*(q/3)=q by omega]
    by_cases h1 : q%3 = 1
    · refine ⟨t+3^n,q/3+u+1,?_⟩
      rw [run_add,hu,h, Nat.pow_succ]
      have he : q=3*(q/3)+1 := by omega
      grind
    · refine ⟨t+3^n+3^n,q/3+u+v+2,?_⟩
      rw [run_add,run_add,hv,hu,h,Nat.pow_succ]
      have he : q=3*(q/3)+2 := by omega
      grind

/-- Every residue is hit arbitrarily far out along any sequence with this recurrence. -/
theorem cofinal (f : Nat → Nat)
    (hs : ∀ t, f (t+1) = 262144*f t+19418) (n r M : Nat) :
    ∃ t q, M < t ∧ M < f t ∧ f t = r+3^n*q := by
  have grow (t : Nat) : t ≤ f t := by
    induction t with
    | zero => omega
    | succ t ih => rw [hs]; omega
  have align (a b : Nat) : run b (f a) = f (a+b) := by
    induction b with
    | zero => rfl
    | succ b ih =>
      change 262144 * run b (f a) + 19418 = f ((a+b)+1)
      rw [hs, ih]
  let a := r+M+1
  have ha : r ≤ f a := by have := grow a; dsimp [a] at *; omega
  obtain ⟨b,q,hq⟩ := reach n r (f a) ha
  refine ⟨a+b,q,?_,?_, ?_⟩
  · dsimp [a]; omega
  · have := grow (a+b); dsimp [a] at *; omega
  · rwa [← align]

#print axioms jump
#print axioms cofinal
end CollatzConjecture.TernaryCofinality


namespace CollatzConjecture.TernaryCofinality

/-- The actual sparse family approaches every ternary residue at the same
dyadic point, with arbitrarily large positive integral indices. -/
theorem sparse_mixed_cofinal (n r h M : Nat) : ∃ k q,
    M < k ∧ k = r + 3^n*q ∧ 2^h ∣ 27*k+2 ∧ TriplingMersenneSupport.S (10+144*k) := by
  let f : Nat → Nat := fun t => NegativeFiveSparse.index (t+1)
  have step (t : Nat) : f (t+1) = 262144*f t+19418 := rfl
  obtain ⟨t,q,ht,hk,hq⟩ := cofinal f step n r (M+h)
  obtain ⟨ha,hS⟩ := NegativeFiveSparse.actual_sparse t
  refine ⟨f t,q,by omega,hq,?_,hS⟩
  change 2 ^ h ∣ 27 * NegativeFiveSparse.index (t+1) + 2
  rw [ha]
  exact Nat.pow_dvd_pow 2 (by omega)

#print axioms sparse_mixed_cofinal
end CollatzConjecture.TernaryCofinality


namespace CollatzConjecture.TernaryAffineIsolation

/-- The pair (a,b) represents a+b*t for all natural t. -/
abbrev Form := Nat × Nat

def shortcut (a : Nat) : Nat := if a % 2 = 0 then a / 2 else (3*a+1)/2

def advance (f : Form) : Form :=
  (shortcut f.1, if f.1 % 2 = 0 then f.2 / 2 else 3 * (f.2 / 2))

/-- Reach a form with odd slope whose intercept is the upper end at k=1. -/
inductive Mark : Form → Prop
| stop (f : Form) : f.1 = 2339 → f.2 % 2 = 1 → Mark f
| forward (f : Form) : f.2 % 2 = 0 → Mark (advance f) → Mark f

theorem mark_advance {f : Form} (he : f.2 % 2 = 0) : Mark f ↔ Mark (advance f) := by
  constructor
  · intro h
    cases h with
    | stop _ _ ho => omega
    | forward _ _ h => exact h
  · exact Mark.forward f he

/-- Ordinary shortcut moves, family gate hops and labels. The shared paid label is a separate
vertex, represented by none. Prices at t=0 are necessary for any uniform purchase. -/
inductive Edge (b₀ : Nat) : Option Form → Option Form → Prop
| move (f : Form) : f.2 % 2 = 0 → Edge b₀ (some f) (some (advance f))
| gate (c : Form) : c.1 % 144 = 10 → c.1 < b₀ →
    Edge b₀ (some c) (some (9*c.1-1,9*c.2))
| label (x : Form) : 0 < x.1 → 196609*x.1 ≤ b₀ → Edge b₀ (some x) none

/-- Symmetric finite paths include both reverse shortcut moves and both gate directions. -/
inductive Walk (b₀ : Nat) : Option Form → Option Form → Prop
| refl (x) : Walk b₀ x x
| cons {x y z} : (Edge b₀ x y ∨ Edge b₀ y x) → Walk b₀ y z → Walk b₀ x z

abbrev orbitSet (a : Nat) : Prop :=
  a=10 ∨ a=5 ∨ a=8 ∨ a=4 ∨ a=2 ∨ a=1 ∨ a=89 ∨ a=134 ∨ a=67 ∨ a=101 ∨
  a=152 ∨ a=76 ∨ a=38 ∨ a=19 ∨ a=29 ∨ a=44 ∨ a=22 ∨ a=11 ∨ a=17 ∨
  a=26 ∨ a=13 ∨ a=20 ∨ a=154 ∨ a=77 ∨ a=116 ∨ a=58

private theorem orbit_closed {a : Nat} (ha : orbitSet a) : orbitSet (shortcut a) := by
  unfold orbitSet at ha
  rcases ha with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst a <;> decide

private theorem mark_excludes_orbit {f : Form} (h : Mark f) : ¬orbitSet f.1 := by
  induction h with
  | stop f h _ => rw [h]; decide
  | forward f _ _ ih => exact fun ho => ih (orbit_closed ho)

def marked : Option Form → Prop
| none => False
| some f => Mark f

theorem edge_preserves {u v : Option Form} (h : Edge 154 u v) : marked u ↔ marked v := by
  cases h with
  | move f he => exact mark_advance he
  | gate c hmod hlt =>
    have e : c.1 = 10 := by omega
    have hl : orbitSet c.1 := by rw [e]; decide
    have hr : orbitSet (9*c.1-1) := by rw [e]; decide
    exact ⟨fun h => False.elim (mark_excludes_orbit h hl),
      fun h => False.elim (mark_excludes_orbit h hr)⟩
  | label x hp hcost => omega

theorem walk_preserves {u v : Option Form} (h : Walk 154 u v) : marked u ↔ marked v := by
  induction h with
  | refl => rfl
  | cons h _ ih =>
    rcases h with h|h
    · exact (edge_preserves h).trans ih
    · exact (edge_preserves h).symm.trans ih

private theorem lower (q : Nat) : ¬ Mark (154,144*q) := by
  intro hm
  exact mark_excludes_orbit hm (by change orbitSet 154; decide)

private theorem upper (q : Nat) (hq : q % 2 = 1) : Mark (1385,1296*q) := by
  have e0 : advance (1385,1296*q) = (2078,1944*q) := by
    simp (config := {decide := true}) [advance, shortcut] <;> omega
  have e1 : advance (2078,1944*q) = (1039,972*q) := by
    simp (config := {decide := true}) [advance, shortcut] <;> omega
  have e2 : advance (1039,972*q) = (1559,1458*q) := by
    simp (config := {decide := true}) [advance, shortcut] <;> omega
  have e3 : advance (1559,1458*q) = (2339,2187*q) := by
    simp (config := {decide := true}) [advance, shortcut] <;> omega
  apply Mark.forward _ (by dsimp; omega)
  rw [e0]
  apply Mark.forward _ (by dsimp; omega)
  rw [e1]
  apply Mark.forward _ (by dsimp; omega)
  rw [e2]
  apply Mark.forward _ (by dsimp; omega)
  rw [e3]
  exact Mark.stop _ rfl (by dsimp; omega)

/-- Even retaining gates with no slope constraint, the two arms are disconnected
on every odd-stride ball k=1+q*t. In particular this holds for q=3^n. -/
theorem no_walk_odd_stride (q : Nat) (hq : q % 2 = 1) :
    ¬ Walk 154 (some (154,144*q)) (some (1385,1296*q)) := by
  intro h
  exact lower q ((walk_preserves h).mpr (upper q hq))

theorem no_walk_ternary (n : Nat) :
    ¬ Walk 154 (some (154,144*3^n)) (some (1385,1296*3^n)) := by
  apply no_walk_odd_stride
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega
#print axioms no_walk_ternary

end CollatzConjecture.TernaryAffineIsolation

namespace CollatzConjecture.TernaryAffineIsolation

private def shiftOne : Option Form → Option Form
| none => none
| some (a,b) => some (a+b,b)

private theorem shift_edge {u v} (h : Edge 10 u v) : Edge 154 (shiftOne u) (shiftOne v) := by
  cases h with
  | move f he =>
    obtain ⟨a,b⟩ := f
    change b%2=0 at he
    have hpar : (a+b)%2=a%2 := by omega
    have eq : advance (a+b,b) = ((advance (a,b)).1+(advance (a,b)).2, (advance (a,b)).2) := by
      by_cases ha : a%2=0 <;> simp [advance,shortcut,hpar,ha] <;> omega
    change Edge 154 (some (a+b,b)) (some ((advance (a,b)).1+(advance (a,b)).2,(advance (a,b)).2))
    rw [← eq]
    exact Edge.move _ he
  | gate c hm hlt => omega
  | label x hp hc => omega

private theorem shift_walk {u v} (h : Walk 10 u v) : Walk 154 (shiftOne u) (shiftOne v) := by
  induction h with
  | refl => exact Walk.refl _
  | cons h _ ih =>
    apply Walk.cons _ ih
    exact h.elim (fun he => Or.inl (shift_edge he)) (fun he => Or.inr (shift_edge he))

/-- The canonical residue is taken in [0,3^d). The graph relaxes all slope
constraints on gates and labels, so it contains every allowed certificate. -/
def hasWalk (d k : Nat) : Prop :=
  let r := k % (3^d)
  Walk (10+144*r) (some (10+144*r,144*3^d)) (some (89+1296*r,1296*3^d))

private theorem zero_depth (k : Nat) : ¬ hasWalk 0 k := by
  intro h
  have h0 : Walk 10 (some (10,144)) (some (89,1296)) := by simpa [hasWalk, Nat.mod_one] using h
  exact no_walk_odd_stride 1 (by decide) (shift_walk h0)

theorem no_walk_at_one (d : Nat) : ¬ hasWalk d 1 := by
  cases d with
  | zero => exact zero_depth _
  | succ j =>
    have big : 1 < 3^(j+1) := by have := Nat.pow_pos (by decide : 0<3) (n:=j); rw [Nat.pow_succ]; omega
    simpa [hasWalk, Nat.mod_eq_of_lt big] using no_walk_ternary (j+1)

theorem no_bounded_walk_of_add (N q d : Nat) (hd : d ≤ N) :
    ¬ hasWalk d (1+3^N*q) := by
  cases d with
  | zero => exact zero_depth _
  | succ j =>
    have big : 1 < 3^(j+1) := by have := Nat.pow_pos (by decide : 0<3) (n:=j); rw [Nat.pow_succ]; omega
    obtain ⟨w,hw⟩ := Nat.pow_dvd_pow 3 hd
    have e : (1+3^N*q) % 3^(j+1) = 1 := by
      rw [hw,Nat.mul_assoc,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt big]
    simpa [hasWalk,e] using no_walk_ternary (j+1)

#print axioms no_walk_at_one
#print axioms no_bounded_walk_of_add
end CollatzConjecture.TernaryAffineIsolation


namespace CollatzConjecture.TernaryEndObstruction

/-- The first physical row-0 request survives the inclusive bit-length horizon. -/
theorem sparse_one_member : TriplingMersenneSupport.S 154 := by
  apply TriplingMersenneSupport.sparse_of_row_zero 154 (by decide) (by decide)
  decide +kernel

#print axioms sparse_one_member
end CollatzConjecture.TernaryEndObstruction


namespace CollatzConjecture.TernaryAffineIsolation

/-- The actual sparse set contains a parent missed at every ternary depth. -/
theorem sparse_all_depth_witness :
    TriplingMersenneSupport.S 154 ∧ ∀ d, ¬ hasWalk d 1 :=
  ⟨TernaryEndObstruction.sparse_one_member, no_walk_at_one⟩

/-- At any fixed maximum depth, arbitrarily large actual sparse parents evade
all canonical whole-ball certificates up to that depth. They may also be chosen
arbitrarily close to the signed dyadic center 27*k+2=0. -/
theorem cofinal_bounded_depth_obstruction (N h M : Nat) : ∃ k,
    M < k ∧ TriplingMersenneSupport.S (10+144*k) ∧ 2^h ∣ 27*k+2 ∧
    ∀ d ≤ N, ¬ hasWalk d k := by
  obtain ⟨k,q,hk,eq,hd,hS⟩ := TernaryCofinality.sparse_mixed_cofinal N 1 h M
  refine ⟨k,hk,hS,hd,?_⟩
  rw [eq]
  exact no_bounded_walk_of_add N q

#print axioms sparse_all_depth_witness
#print axioms cofinal_bounded_depth_obstruction
end CollatzConjecture.TernaryAffineIsolation
