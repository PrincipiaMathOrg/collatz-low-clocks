import Collatz.Community.Ledger.TriplingProfile214Core

/-! Affine word verifier for the relative (2;1,3) certificate of n-7da4bddf7e.
The six letters and their label-preservation theorem are reused from the
tower-fork route. A gate is licensed by one of the seven global profiles, or
by strict descent to the same profile at the original physical parent. -/
namespace CollatzConjecture.TriplingProfile213

open TriplingAffineRoute
open private follow walk_label test_mod from Collatz.Community.Ledger.TriplingTowerForkRoute

abbrev Q := TriplingProfile214.Q

def Seven (c : Nat) : Prop :=
  c%288=244 ∨ c%288=28 ∨ c%576=568 ∨ c%144=91 ∨
  c%288=118 ∨ c%288=82 ∨ c%576=460

private def inClass (x : Form) (m r : Nat) : Bool :=
  decide (x.1 % m = r ∧ x.2 % m = 0)

private theorem class_sound {x : Form} {m r : Nat}
    (h : inClass x m r = true) (t : Nat) : value x t % m = r := by
  have h' : x.1 % m = r ∧ x.2 % m = 0 := of_decide_eq_true h
  exact test_mod x.1 x.2 t m r h'.1 h'.2

private def helper (x : Form) : Bool :=
  inClass x 288 244 || inClass x 288 28 || inClass x 576 568 ||
  inClass x 144 91 || inClass x 288 118 || inClass x 288 82 || inClass x 576 460

private theorem helper_sound {x : Form} (h : helper x = true) (t : Nat) :
    Seven (value x t) := by
  simp only [helper, Bool.or_eq_true] at h
  unfold Seven
  rcases h with (((((h|h)|h)|h)|h)|h)|h
  all_goals first
    | exact Or.inl (class_sound h t)
    | exact Or.inr (Or.inl (class_sound h t))
    | exact Or.inr (Or.inr (Or.inl (class_sound h t)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (class_sound h t))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (class_sound h t)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (class_sound h t))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (class_sound h t))))))

private def license (pa ps : Nat) (x : Form) : Bool :=
  (helper x && decide (x.1 < 2309*pa ∧ x.2 ≤ 2309*ps)) ||
  (inClass x 144 46 && decide (x.1 < pa ∧ x.2 ≤ ps))

private theorem licensed {P : Nat → Prop} {pa ps t : Nat}
    (helpers : ∀ c, 0<c → Seven c → c<2309*(pa+ps*t) → Q P c)
    (smaller : ∀ c, 0<c → c%144=46 → c<pa+ps*t → Q P c)
    (x : Form) (pos : 0<value x t) (ok : license pa ps x = true) :
    Q P (value x t) := by
  simp only [license, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with ⟨good,base,slope⟩ | ⟨own,base,slope⟩
  · apply helpers _ pos (helper_sound good t)
    have hs := Nat.mul_le_mul_right t slope
    change x.1+x.2*t < 2309*(pa+ps*t)
    rw [Nat.mul_add, ← Nat.mul_assoc]
    omega
  · apply smaller _ pos (class_sound own t)
    have hs := Nat.mul_le_mul_right t slope
    change x.1+x.2*t < pa+ps*t
    omega

/-- Replay both certificate words for all k = a+s*t, including the first value a. -/
def checkRow (a s : Nat) (l r : List Nat) : Bool :=
  match follow (license (46+144*a) (144*s)) (23+72*a,72*s) l,
        follow (license (46+144*a) (144*s)) (155+486*a,486*s) r with
  | some x, some y => decide (x=y)
  | _, _ => false

theorem checkRow_sound_bounded {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a s : Nat} {l r : List Nat} (passed : checkRow a s l r=true) (t : Nat)
    (helpers : ∀ c, 0<c → Seven c → c<2309*(46+144*(a+s*t)) → Q P c)
    (smaller : ∀ c, 0<c → c%144=46 → c<46+144*(a+s*t) → Q P c) :
    P (23+72*(a+s*t)) ↔ P (155+486*(a+s*t)) := by
  have budget : 46+144*a+144*s*t = 46+144*(a+s*t) := by ring
  have gate : ∀ x : Form, 0<value x t → value x t%9=1 →
      license (46+144*a) (144*s) x=true → Q P (value x t) := by
    intro x pos _adm ok
    apply licensed (t := t) _ _ x pos ok
    · simpa only [budget] using helpers
    · simpa only [budget] using smaller
  unfold checkRow at passed
  split at passed
  · rename_i x y hx hy
    have equal : x=y := of_decide_eq_true passed
    have left := walk_label hp gate l _ _ hx
    have right := walk_label hp gate r _ _ hy
    rw [←equal] at right
    have h1 : value (23+72*a,72*s) t = 23+72*(a+s*t) := by
      change 23+72*a+(72*s)*t = _; ring
    have h2 : value (155+486*a,486*s) t = 155+486*(a+s*t) := by
      change 155+486*a+(486*s)*t = _; ring
    rw [h1] at left
    rw [h2] at right
    exact left.trans right.symm
  · contradiction

theorem checkRow_sound {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a s : Nat} {l r : List Nat} (passed : checkRow a s l r=true) (t : Nat)
    (helpers : ∀ c, 0<c → Seven c → Q P c)
    (smaller : ∀ c, 0<c → c%144=46 → c<46+144*(a+s*t) → Q P c) :
    P (23+72*(a+s*t)) ↔ P (155+486*(a+s*t)) :=
  checkRow_sound_bounded hp passed t (fun c pc h _ => helpers c pc h) smaller

#print axioms checkRow_sound_bounded
#print axioms checkRow_sound
end CollatzConjecture.TriplingProfile213
