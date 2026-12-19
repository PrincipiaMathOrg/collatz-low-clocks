import Collatz.Community.Ledger.Row314RayFirstFailureCriteria

namespace CollatzConjecture.Row314NinePlusTwoUnit

private abbrev Line := ℕ × ℕ
private def value (p : Line) (j : ℕ) := p.1 + p.2 * j
private def scale (u v : ℕ) (p : Line) : Line := (u*p.1+v,u*p.2)
private theorem value_scale (u v : ℕ) (p : Line) (j : ℕ) :
    value (scale u v p) j = u * value p j + v := by
  simp only [value, scale, Nat.mul_add, Nat.mul_assoc]
  omega

-- The two alternatives are the literal ordinary even and odd steps.
private def ordinary (p q : Line) : Bool :=
  p == scale 2 0 q || scale 3 1 p == scale 2 0 q

private theorem ordinary_sound {p q : Line} (h : ordinary p q = true) (j : ℕ) :
    shortcutStep (value p j) = value q j := by
  simp only [ordinary, Bool.or_eq_true, beq_iff_eq] at h
  have step : value p j = 2 * value q j ∨ 3 * value p j + 1 = 2 * value q j := by
    rcases h with h | h
    · left
      simpa [value_scale] using congrArg (fun s => value s j) h
    · right
      simpa [value_scale] using congrArg (fun s => value s j) h
  simp only [shortcutStep, Nat.even_iff]
  split <;> omega

-- 0 and 1 take ordinary steps, 2 and 3 take ordinary inverse steps.
-- 4 uses the one-way hypothesis at its smaller endpoint.
private def next (m : ℕ) (p : Line) : Line :=
  match m with
  | 0 => (p.1/2,p.2/2)
  | 1 => ((3*p.1+1)/2,3*p.2/2)
  | 2 => scale 2 0 p
  | 3 => ((2*p.1-1)/3,2*p.2/3)
  | _ => ((p.1-2)/9,p.2/9)

private def grant (b p q : Line) : Bool := decide
  (p = scale 9 2 q ∧ 0 < q.1 ∧ q.1%3=2 ∧ q.2%3=0 ∧
   19*q.1 ≤ 104*b.1 ∧ 19*q.2 ≤ 104*b.2)

private def valid (b p : Line) : List ℕ → Bool
  | [] => decide (0<p.1 ∧ p.1<b.1 ∧ p.2≤b.2)
  | m::rest =>
    let q := next m p
    (if m < 2 then ordinary p q else if m < 4 then ordinary q p else grant b p q)
      && valid b q rest

private theorem grant_sound {P : ℕ → Prop} {b p q : Line} (j : ℕ)
    (fund : ∀ x, 0<x → x%3=2 → 19*x≤104*value b j → P x → P (9*x+2))
    (h : grant b p q = true) (hq : P (value q j)) : P (value p j) := by
  simp only [grant, decide_eq_true_eq] at h
  obtain ⟨eq,pos,res,stride,low,high⟩ := h
  rw [eq,value_scale]
  apply fund _ (by unfold value; omega) _ _ hq
  · simp [value,Nat.add_mod,Nat.mul_mod,res,stride]
  · have up := Nat.mul_le_mul_right j high
    unfold value
    simp only [Nat.mul_add,Nat.mul_assoc] at up ⊢
    omega

private theorem valid_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (b : Line) (j : ℕ)
    (fund : ∀ x, 0<x → x%3=2 → 19*x≤104*value b j → P x → P (9*x+2))
    (smaller : ∀ y, 0<y → y<value b j → P y) (w : List ℕ) :
    ∀ p, valid b p w = true → P (value p j) := by
  induction w with
  | nil =>
    intro p h
    simp only [valid,decide_eq_true_eq] at h
    have inc := Nat.mul_le_mul_right j h.2.2
    exact smaller _ (by unfold value; omega) (by unfold value; omega)
  | cons m w ih =>
    intro p h
    simp only [valid,Bool.and_eq_true] at h
    have endP := ih _ h.2
    by_cases f : m < 2
    · have o : ordinary p (next m p) = true := by simpa [f] using h.1
      exact (inv _).mpr (ordinary_sound o j ▸ endP)
    by_cases r : m < 4
    · have o : ordinary (next m p) p = true := by simpa [f,r] using h.1
      have same := (inv _).mp endP
      rwa [ordinary_sound o j] at same
    exact grant_sound j fund (by simpa [f,r] using h.1) endP

-- Each row records the residue of n−2, its modulus, and the physical word.
private def plans : List (ℕ × ℕ × List ℕ) :=
  [(0,2,[0]),
   (3,4,[1,0]),
   (0,3,[3]),
   (11,18,[1,4,3]),
   (1,18,[1,2,2,4]),
   (13,36,[1,1,2,2,2,2,4,0,1,4,3]),
   (17,36,[1,1,2,2,2,2,3,2,4,0,0,0]),
   (14,27,[2,2,2,4]),
   (23,54,[1,2,2,3,4]),
   (7,54,[1,2,2,3,2,4]),
   (97,108,[1,1,2,2,2,2,4,4]),
   (25,108,[1,1,2,2,2,2,4,0,1,2,2,3,2,2,4,0,1,0,1,0,0]),
   (5,81,[2,2,2,3,2,3,1,4,3]),
   (113,162,[1,2,2,3,3,2,4]),
   (59,162,[1,2,2,3,2,2,3,2,2,4,0,1,0,1,0,0])]

private def pattern (r : ℕ) : List ℕ :=
  ((plans.find? fun p => r % p.2.1 == p.1).map (fun p => p.2.2)).getD []

private theorem all_valid : ∀ r : Fin 324,
    valid (r.val+2,324) (r.val+2,324) (pattern r.val) = true := by
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 1600000 in
    decide +kernel

/-- A bounded one-way test restricted to just one nonzero class modulo three. -/
theorem interval {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (one : P 1) (N : ℕ)
    (step : ∀ x, 0<x → x%3=2 → 19*x≤104*N → P x → P (9*x+2)) :
    ∀ n, 0<n → n≤N → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro pos small
    by_cases base : n=1
    · simpa [base] using one
    let r : Fin 324 := ⟨(n-2)%324, by omega⟩
    let j := (n-2)/324
    have at_n : value (r.val+2,324) j = n := by dsimp [value,r,j]; omega
    have paid := valid_sound inv (r.val+2,324) j
      (fun x hx rx fit => step x hx rx (by omega))
      (fun y hy hlt => ih y (by omega) hy (by omega))
      _ _ (all_valid r)
    simpa only [at_n] using paid

/-- This single raw one-way comparison suffices for both original goals. -/
theorem goals_iff : Row314RayFirstFailureCriteria.Goals ↔
    ∀ x, 0<x → x%3=2 → ReachesOne x → ReachesOne (9*x+2) := by
  rw [Row314RayFirstFailureCriteria.goals_iff]
  constructor
  · exact fun all x _ _ _ => all _ (by omega)
  · intro step n pos
    exact interval OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
      ((reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩) n
      (fun x hx rx _ => step x hx rx) n pos (by omega)

#print axioms interval
#print axioms goals_iff
end CollatzConjecture.Row314NinePlusTwoUnit
