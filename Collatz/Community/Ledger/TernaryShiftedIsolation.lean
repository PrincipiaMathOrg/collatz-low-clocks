import Collatz.Community.Ledger.SparseTernaryDepthObstruction

/-! Shifted-start isolation of the residue-1 ternary balls (findings n-24cb7c961e).
On the ball k = 1 + 3^d (u + t), in the strict uniform grammar (moves on even slope, family
gates c < B with slope ≤ slope(B), uniformly paid labels), the two arms of Q(B) are never
connected, for every depth d and every start shift u. -/

namespace CollatzConjecture.TernaryShiftedIsolation
open CollatzConjecture.TernaryAffineIsolation

inductive StrictEdge (b S : Nat) : Option Form → Option Form → Prop
| move (f : Form) : f.2 % 2 = 0 → StrictEdge b S (some f) (some (advance f))
| gate (c : Form) : c.1 % 144 = 10 → 144 ∣ c.2 → c.1 < b → c.2 ≤ S →
    StrictEdge b S (some c) (some (9*c.1-1, 9*c.2))
| label (x : Form) : 0 < x.1 → 196609*x.1 ≤ b → 196609*x.2 ≤ S → StrictEdge b S (some x) none

inductive StrictWalk (b S : Nat) : Option Form → Option Form → Prop
| refl (x) : StrictWalk b S x x
| cons {x y z} : (StrictEdge b S x y ∨ StrictEdge b S y x) → StrictWalk b S y z →
    StrictWalk b S x z

def good : List Nat := [1, 2, 4, 5, 8, 10, 11, 13, 17, 19, 20, 22, 26, 29, 38, 44, 58, 59, 67,
  76, 77, 89, 101, 116, 118, 134, 152, 154, 157, 209, 236, 247, 314, 329, 371, 418, 494, 557,
  658, 836, 1316, 2632, 3509, 5264]

theorem good_closed : ∀ a ∈ good, shortcut a ∈ good := by decide

inductive Mark (u σ : Nat) : Form → Prop
| stop (f : Form) : f.1 = 2339 + u*σ → f.2 = σ → Mark u σ f
| forward (f : Form) : f.2 % 2 = 0 → Mark u σ (advance f) → Mark u σ f

theorem adv_even (c s u : Nat) (hc : c % 2 = 0) (hs : s % 2 = 0) :
    advance (c + u*s, s) = (c/2 + u*(s/2), s/2) := by
  obtain ⟨w, rfl⟩ : ∃ w, s = 2*w := ⟨s/2, by omega⟩
  have e1 : u*(2*w) = 2*(u*w) := by ring
  have e2 : 2*w/2 = w := by omega
  rw [e2]
  have hp : (c + u*(2*w)) % 2 = 0 := by rw [e1]; omega
  simp only [advance, shortcut, if_pos hp]
  rw [e1]
  simp only [Prod.mk.injEq]; constructor <;> omega

theorem adv_odd (c s u : Nat) (hc : c % 2 = 1) (hs : s % 2 = 0) :
    advance (c + u*s, s) = ((3*c+1)/2 + u*(3*(s/2)), 3*(s/2)) := by
  obtain ⟨w, rfl⟩ : ∃ w, s = 2*w := ⟨s/2, by omega⟩
  have e1 : u*(2*w) = 2*(u*w) := by ring
  have e3 : u*(3*w) = 3*(u*w) := by ring
  have e2 : 2*w/2 = w := by omega
  rw [e2]
  have hp : ¬ (c + u*(2*w)) % 2 = 0 := by rw [e1]; omega
  simp only [advance, shortcut, if_neg hp]
  rw [e1, e3]
  simp only [Prod.mk.injEq]; constructor <;> omega

theorem mark_inv {u σ : Nat} {f : Form} (h : Mark u σ f) :
    ∃ c0, f.1 = c0 + u*f.2 ∧ 0 < c0 ∧ c0 ∉ good ∧ c0 * σ ≤ 2339 * f.2 := by
  induction h with
  | stop f h1 h2 =>
    refine ⟨2339, by rw [h1, h2], by decide, by decide, by rw [h2]⟩
  | forward f he _ ih =>
    obtain ⟨a, s⟩ := f
    simp only at he ⊢
    obtain ⟨c0', h1, h2, h3, h4⟩ := ih
    obtain ⟨w, rfl⟩ : ∃ w, s = 2*w := ⟨s/2, by omega⟩
    have e1 : u*(2*w) = 2*(u*w) := by ring
    have e3 : u*(3*w) = 3*(u*w) := by ring
    have e2 : 2*w/2 = w := by omega
    by_cases ha : a % 2 = 0
    · simp only [advance, shortcut, if_pos ha, e2] at h1 h4
      refine ⟨2*c0', ?_, by omega, ?_, ?_⟩
      · rw [e1]; omega
      · intro hm
        have := good_closed _ hm
        have hs : shortcut (2*c0') = c0' := by simp only [shortcut]; split <;> omega
        rw [hs] at this; exact h3 this
      · have : 2*c0' * σ = 2*(c0'*σ) := by ring
        rw [this]; have : 2339*(2*w) = 2*(2339*w) := by ring
        rw [this]; omega
    · simp only [advance, shortcut, if_neg ha, e2] at h1 h4
      rw [e3] at h1
      refine ⟨a - 2*(u*w), ?_, ?_, ?_, ?_⟩
      · rw [e1]; omega
      · omega
      · intro hm
        have := good_closed _ hm
        have hs : shortcut (a - 2*(u*w)) = c0' := by
          simp only [shortcut]; split <;> omega
        rw [hs] at this; exact h3 this
      · have hc : 3*(a - 2*(u*w)) + 1 = 2*c0' := by omega
        have k1 : (3*(a - 2*(u*w)) + 1) * σ = 2*(c0'*σ) := by rw [hc]; ring
        have k2 : 2339*(3*w) = 3*(2339*w) := by ring
        rw [k2] at h4
        have k3 : (3*(a - 2*(u*w)) + 1) * σ = 3*((a - 2*(u*w))*σ) + σ := by ring
        have k4 : 2339*(2*w) = 2*(2339*w) := by ring
        rw [k4]
        omega

theorem mark_advance' {u σ : Nat} (hσ : σ % 2 = 1) {f : Form} (he : f.2 % 2 = 0) :
    Mark u σ f ↔ Mark u σ (advance f) := by
  constructor
  · intro h
    cases h with
    | stop _ _ h2 => omega
    | forward _ _ h => exact h
  · exact Mark.forward f he

theorem at2339 {u σ s : Nat} (h : Mark u σ (2339 + u*s, s)) : s = σ := by
  cases h with
  | stop _ _ h2 => exact h2
  | forward _ he h =>
    simp only at he
    rw [adv_odd 2339 s u (by decide) he] at h
    obtain ⟨c0, h1, -, h3, -⟩ := mark_inv h
    simp only at h1
    have : c0 = 3509 := by omega
    rw [this] at h3; exact (h3 (by decide)).elim

theorem at1385 {u σ s : Nat} (h : Mark u σ (1385 + u*s, s)) : 27*s = 16*σ := by
  cases h with
  | stop _ h1 h2 => simp only at h1 h2; subst h2; omega
  | forward _ he h =>
    simp only at he
    rw [adv_odd 1385 s u (by decide) he] at h
    rw [show (3*1385+1)/2 = 2078 by norm_num] at h
    cases h with
    | stop _ h1 h2 => simp only at h1 h2; rw [← h2] at h1; omega
    | forward _ he1 h =>
      simp only at he1
      rw [adv_even 2078 _ u (by decide) he1] at h
      rw [show (2078:Nat)/2 = 1039 by norm_num] at h
      cases h with
      | stop _ h1 h2 => simp only at h1 h2; rw [← h2] at h1; omega
      | forward _ he2 h =>
        simp only at he2
        rw [adv_odd 1039 _ u (by decide) he2] at h
        rw [show (3*1039+1)/2 = 1559 by norm_num] at h
        cases h with
        | stop _ h1 h2 => simp only at h1 h2; rw [← h2] at h1; omega
        | forward _ he3 h =>
          simp only at he3
          rw [adv_odd 1559 _ u (by decide) he3] at h
          rw [show (3*1559+1)/2 = 2339 by norm_num] at h
          have := at2339 h
          omega

def marked (u σ : Nat) : Option Form → Prop
| none => False
| some f => Mark u σ f

section
variable (u P : Nat)

theorem no_source (hP : 0 < P) {c : Form} (h1 : c.1 % 144 = 10) (h2 : 144 ∣ c.2) (h4 : c.2 ≤ 144*P)
    (hm : Mark u (2187*P) c) : False := by
  obtain ⟨c0, e1, e2, e3, e4⟩ := mark_inv hm
  obtain ⟨m, hm2⟩ := h2
  have k : c0 * 2187 ≤ 336816 := by
    have : c0 * 2187 * P ≤ 336816 * P := by
      calc c0 * 2187 * P = c0 * (2187*P) := by ring
        _ ≤ 2339 * c.2 := e4
        _ ≤ 2339 * (144*P) := Nat.mul_le_mul le_rfl h4
        _ = 336816 * P := by ring
    exact Nat.le_of_mul_le_mul_right this hP
  rw [hm2] at e1
  have e5 : u*(144*m) = 144*(u*m) := by ring
  rw [e5] at e1
  have : c0 = 10 ∨ c0 = 154 := by omega
  rcases this with h | h <;> (rw [h] at e3; exact e3 (by decide))

theorem no_target (hP : 0 < P) {c : Form} (h1 : c.1 % 144 = 10) (h2 : 144 ∣ c.2)
    (h3 : c.1 < 154 + u*(144*P)) (h4 : c.2 ≤ 144*P)
    (hm : Mark u (2187*P) (9*c.1-1, 9*c.2)) : False := by
  obtain ⟨c0, e1, e2, e3, e4⟩ := mark_inv hm
  simp only at e1 e4
  obtain ⟨m, hm2⟩ := h2
  have k : c0 * 2187 ≤ 3031344 := by
    have : c0 * 2187 * P ≤ 3031344 * P := by
      calc c0 * 2187 * P = c0 * (2187*P) := by ring
        _ ≤ 2339 * (9*c.2) := e4
        _ ≤ 2339 * (9*(144*P)) := Nat.mul_le_mul le_rfl (by omega)
        _ = 3031344 * P := by ring
    exact Nat.le_of_mul_le_mul_right this hP
  have e5 : u*(9*(144*m)) = 1296*(u*m) := by ring
  rw [hm2, e5] at e1
  have : c0 = 89 ∨ c0 = 1385 := by omega
  rcases this with h | h
  · rw [h] at e3; exact e3 (by decide)
  · have hm' : Mark u (2187*P) (1385 + u*(9*c.2), 9*c.2) := by
      have : 9*c.1 - 1 = 1385 + u*(9*c.2) := by
        rw [hm2, e5]; omega
      rw [← this]; exact hm
    have hs := at1385 hm'
    have hc2 : c.2 = 144*P := by omega
    have e6 : u*(144*P) = 144*(u*P) := by ring
    rw [hm2] at hc2
    have hmP : m = P := by omega
    rw [hmP] at e1
    rw [e6] at h3
    omega

theorem no_label (hP : 0 < P) {x : Form} (h3 : 196609*x.2 ≤ 144*P) (hm : Mark u (2187*P) x) : False := by
  obtain ⟨c0, e1, e2, e3, e4⟩ := mark_inv hm
  have : c0 * 429983883 * P ≤ 336816 * P := by
    calc c0 * 429983883 * P = 196609 * (c0 * (2187*P)) := by ring
      _ ≤ 196609 * (2339 * x.2) := Nat.mul_le_mul le_rfl e4
      _ = 2339 * (196609 * x.2) := by ring
      _ ≤ 2339 * (144*P) := Nat.mul_le_mul le_rfl h3
      _ = 336816 * P := by ring
  have := Nat.le_of_mul_le_mul_right this hP
  omega

theorem edge_pres (hP : 0 < P) (hPo : P % 2 = 1) {x y : Option Form}
    (h : StrictEdge (154 + u*(144*P)) (144*P) x y) :
    marked u (2187*P) x ↔ marked u (2187*P) y := by
  have hσ : (2187*P) % 2 = 1 := by omega
  cases h with
  | move f he => exact mark_advance' hσ he
  | gate c h1 h2 h3 h4 =>
    exact ⟨fun hm => (no_source u P hP h1 h2 h4 hm).elim,
      fun hm => (no_target u P hP h1 h2 h3 h4 hm).elim⟩
  | label x _ _ h3 =>
    exact ⟨fun hm => (no_label u P hP h3 hm).elim, fun hm => False.elim hm⟩

theorem walk_pres (hP : 0 < P) (hPo : P % 2 = 1) {x y : Option Form}
    (h : StrictWalk (154 + u*(144*P)) (144*P) x y) :
    marked u (2187*P) x ↔ marked u (2187*P) y := by
  induction h with
  | refl => rfl
  | cons h _ ih =>
    rcases h with h | h
    · exact (edge_pres u P hP hPo h).trans ih
    · exact (edge_pres u P hP hPo h).symm.trans ih

theorem lower_unmarked : ¬ Mark u (2187*P) (154 + u*(144*P), 144*P) := by
  intro hm
  obtain ⟨c0, e1, -, e3, -⟩ := mark_inv hm
  simp only at e1
  have : c0 = 154 := by omega
  rw [this] at e3; exact e3 (by decide)

theorem upper_marked : Mark u (2187*P) (1385 + u*(1296*P), 1296*P) := by
  apply Mark.forward _ (show (1296*P) % 2 = 0 by omega)
  rw [adv_odd 1385 (1296*P) u (by decide) (by omega)]
  have a1 : (3*1385+1)/2 = 2078 := by norm_num
  have a2 : 3*(1296*P/2) = 1944*P := by omega
  rw [a1, a2]
  apply Mark.forward _ (show (1944*P) % 2 = 0 by omega)
  rw [adv_even 2078 (1944*P) u (by decide) (by omega)]
  have b1 : 2078/2 = 1039 := by norm_num
  have b2 : 1944*P/2 = 972*P := by omega
  rw [b1, b2]
  apply Mark.forward _ (show (972*P) % 2 = 0 by omega)
  rw [adv_odd 1039 (972*P) u (by decide) (by omega)]
  have c1 : (3*1039+1)/2 = 1559 := by norm_num
  have c2 : 3*(972*P/2) = 1458*P := by omega
  rw [c1, c2]
  apply Mark.forward _ (show (1458*P) % 2 = 0 by omega)
  rw [adv_odd 1559 (1458*P) u (by decide) (by omega)]
  have d1 : (3*1559+1)/2 = 2339 := by norm_num
  have d2 : 3*(1458*P/2) = 2187*P := by omega
  rw [d1, d2]
  exact Mark.stop _ rfl rfl

/-- For every odd `P > 0` (e.g. `P = 3^d`) and every start shift `u`: no strict certificate. -/
theorem no_strict_walk (hP : 0 < P) (hPo : P % 2 = 1) :
    ¬ StrictWalk (154 + u*(144*P)) (144*P) (some (154 + u*(144*P), 144*P))
      (some (1385 + u*(1296*P), 1296*P)) := by
  intro h
  exact lower_unmarked u P ((walk_pres u P hP hPo h).mpr (upper_marked u P))

end

/-- Residue 1, every ternary depth `d`, every shifted start `u`. -/
theorem residue_one_no_strict_certificate (d u : Nat) :
    ¬ StrictWalk (154+144*3^d*u) (144*3^d) (some (154+144*3^d*u, 144*3^d))
      (some (1385+1296*3^d*u, 1296*3^d)) := by
  have hP : 0 < 3^d := pow_pos (by decide) d
  have hPo : 3^d % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have e1 : 154+144*3^d*u = 154 + u*(144*3^d) := by ring
  have e2 : 1385+1296*3^d*u = 1385 + u*(1296*3^d) := by ring
  rw [e1, e2]
  exact no_strict_walk u (3^d) hP hPo

#print axioms residue_one_no_strict_certificate

end CollatzConjecture.TernaryShiftedIsolation
