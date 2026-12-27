import Collatz.Community.Ledger.TriplingAffordableDoublingStep

/-! # Disjoint full-clock affordable sources for tall paid parents

Part lean-a9974b6977c8, from n-b0e2d86a47 (hand proof by @uimspeedrun). Notation:
`T = shortcutStep`, `K = 196609`, `B = 10+288j`, `U = 9B-1`, `A = 77+2187j`.

`Tall j`: `A = 2^H w` with `H ≥ 4`, `0 < w < 2^f`, `2f ≤ H`.

* `no_return`: for a tall `j` and any `B' = 10+288j' < 2B`, `T^[t] U ≠ 9B'-1` for every
  `0 < t ≤ B'.log2+1` (the second parent's own full clock).
* `clash`: two tall parents with `B₂ < 2B₁`, `B₁ < 2B₂` cannot share any source `y` that reaches
  each target within its own clock; `slab_disjoint`: on a slab `X ≤ B < 2X`, distinct tall parents
  have disjoint sets of *all* sources (no affordability hypothesis).
* `src`: a minimum-clock affordable source (`0 < y`, `K y ≤ B`, clock `≤ B.log2+1`);
  `src_lower`: `2*(B/K)+1 ≤ 3*src j`; `src_injOn`: injective on any set of tall affordable parents;
  `card_le_eligible`, `card_le_budget`: card bounds against the eligible distinct sources.

Not proved here: any deficit of eligible sources, the symmetric upper test, or an infinite R4
intersection. -/

namespace CollatzConjecture.TallPaidSourceAllocation

open Function

private theorem tpsa_step (n : ℕ) :
    shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  show (if Even n then n / 2 else (3 * n + 1) / 2) = _
  simp only [Nat.even_iff]

theorem odd_step {x : ℕ} (h : x % 2 = 1) : shortcutStep x = (3*x+1)/2 := by
  rw [tpsa_step, if_neg (by omega)]

theorem even_step {x : ℕ} (h : x % 2 = 0) : shortcutStep x = x/2 := by
  rw [tpsa_step, if_pos h]

/-- The odd tower `2^(k+m) w - 1 ↦ 2^m 3^k w - 1`. -/
theorem tower : ∀ (k m w : ℕ), 0 < w → shortcutStep^[k] (2^(k+m)*w - 1) = 2^m*3^k*w - 1
  | 0, m, w, _ => by simp
  | k+1, m, w, wp => by
    rw [iterate_succ_apply]
    have hp : 0 < 2^(k+m)*w := by positivity
    have e : shortcutStep (2^(k+1+m)*w - 1) = 2^(k+m)*(3*w) - 1 := by
      rw [show 2^(k+1+m)*w = 2*(2^(k+m)*w) by
        rw [show k+1+m = (k+m)+1 by omega, pow_succ]; ring]
      rw [show 2^(k+m)*(3*w) = 3*(2^(k+m)*w) by ring]
      generalize 2^(k+m)*w = P at hp ⊢
      rw [odd_step (by omega)]
      omega
    rw [e, tower k m (3*w) (by omega)]
    rw [show 2^m*3^k*(3*w) = 2^m*3^(k+1)*w by rw [pow_succ]; ring]

theorem pow_cmp {H f : ℕ} (hf : 2*f ≤ H) : 2^(H+f) ≤ 3^H := by
  obtain ⟨e, rfl⟩ : ∃ e, H = e + 2*f := ⟨H-2*f, by omega⟩
  calc 2^(e+2*f+f) = 2^e*8^f := by
        rw [show e+2*f+f = e+3*f by ring, pow_add, pow_mul]; norm_num
    _ ≤ 3^e*9^f := Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _)
        (Nat.pow_le_pow_left (by norm_num) _)
    _ = 3^(e+2*f) := by rw [pow_add, pow_mul]; norm_num

/-- A tall paid parent index: `77+2187j = 2^H w`, `H ≥ 4`, `0 < w < 2^f`, `2f ≤ H`. -/
def Tall (j : ℕ) : Prop :=
  ∃ H w f : ℕ, 77+2187*j = 2^H*w ∧ 4 ≤ H ∧ 0 < w ∧ w < 2^f ∧ 2*f ≤ H

/-- The tall parent's upper orbit never returns to another candidate target within that
target's own bit-length clock. -/
theorem no_return {j H w f j' t : ℕ} (hA : 77+2187*j = 2^H*w) (hH : 4 ≤ H) (hw : 0 < w)
    (hwf : w < 2^f) (hf : 2*f ≤ H) (hB : 10+288*j' < 2*(10+288*j)) (ht : 0 < t)
    (hc : t ≤ (10+288*j').log2+1) :
    shortcutStep^[t] (9*(10+288*j)-1) ≠ 9*(10+288*j')-1 := by
  intro hit
  have u : 9*(10+288*j)-1 = 89+2592*j := by omega
  rw [u] at hit
  have s1 : shortcutStep (89+2592*j) = 134+3888*j := by rw [odd_step (by omega)]; omega
  have s2 : shortcutStep (134+3888*j) = 67+1944*j := by rw [even_step (by omega)]; omega
  have s3 : shortcutStep (67+1944*j) = 101+2916*j := by rw [odd_step (by omega)]; omega
  have s4 : shortcutStep (101+2916*j) = 152+4374*j := by rw [odd_step (by omega)]; omega
  have s5 : shortcutStep (152+4374*j) = 2^H*w - 1 := by rw [even_step (by omega)]; omega
  have f5 : shortcutStep^[5] (89+2592*j) = 2^H*w - 1 := by
    show shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep
      (89+2592*j))))) = _
    rw [s1, s2, s3, s4, s5]
  rcases (show t ≤ 4 ∨ 5 ≤ t by omega) with small | big
  · interval_cases t
    · change shortcutStep (89+2592*j) = _ at hit
      rw [s1] at hit; omega
    · change shortcutStep (shortcutStep (89+2592*j)) = _ at hit
      rw [s1, s2] at hit; omega
    · change shortcutStep (shortcutStep (shortcutStep (89+2592*j))) = _ at hit
      rw [s1, s2, s3] at hit; omega
    · change shortcutStep (shortcutStep (shortcutStep (shortcutStep (89+2592*j)))) = _ at hit
      rw [s1, s2, s3, s4] at hit; omega
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 5 := ⟨t-5, by omega⟩
    rw [iterate_add_apply, f5] at hit
    rcases (show s ≤ H ∨ H < s by omega) with sh | sh
    · have tw : shortcutStep^[s] (2^H*w - 1) = 2^(H-s)*3^s*w - 1 := by
        have := tower s (H-s) w hw
        rwa [show s+(H-s) = H by omega] at this
      rw [tw] at hit
      rcases (show s ≤ 2 ∨ 3 ≤ s by omega) with s2' | s3'
      · obtain ⟨q, hq⟩ : ∃ q, H - s = q + 2 := ⟨H-s-2, by omega⟩
        rw [hq] at hit
        have e : 2^(q+2)*3^s*w = 4*(2^q*3^s*w) := by rw [pow_add]; ring
        rw [e] at hit
        have pos : 0 < 2^q*3^s*w := by positivity
        generalize 2^q*3^s*w = P at hit pos
        omega
      · obtain ⟨r, rfl⟩ : ∃ r, s = r + 3 := ⟨s-3, by omega⟩
        obtain ⟨q, hq⟩ : ∃ q, H - (r+3) = q := ⟨_, rfl⟩
        rw [hq] at hit
        have hA' : 77+2187*j = 8*(2^q*2^r*w) := by
          rw [hA, show H = q+r+3 by omega, pow_add, pow_add]; ring
        have big : 27*(2^q*2^r*w) ≤ 2^q*3^(r+3)*w := by
          have h23 := Nat.pow_le_pow_left (show 2 ≤ 3 by norm_num) r
          calc 27*(2^q*2^r*w) = (27*2^q*w)*2^r := by ring
            _ ≤ (27*2^q*w)*3^r := Nat.mul_le_mul le_rfl h23
            _ = 2^q*3^(r+3)*w := by rw [pow_add]; ring
        generalize 2^q*2^r*w = M at hA' big
        generalize 2^q*3^(r+3)*w = V at hit big
        omega
    · obtain ⟨d, rfl⟩ : ∃ d, s = d + H := ⟨s-H, by omega⟩
      have tw : shortcutStep^[H] (2^H*w - 1) = 3^H*w - 1 := by
        have := tower H 0 w hw
        simpa using this
      rw [iterate_add_apply, tw] at hit
      have low := TriplingAffordableDoublingStep.iterLower (3^H*w-1) d
      rw [hit] at low
      have Alt : 2^H*w < 2^(H+f) := by
        rw [pow_add]; exact mul_lt_mul_of_pos_left hwf (by positivity)
      have lg : (10+288*j').log2 < H+f := (Nat.log2_lt (by omega)).mpr (by omega)
      have hdf : d+5 ≤ f := by omega
      have k1 : 32*(2^d*(2^H*w)) ≤ 3^H*w :=
        calc 32*(2^d*(2^H*w)) = 2^(d+5)*(2^H*w) := by rw [pow_add]; ring
          _ ≤ 2^f*(2^H*w) := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hdf) le_rfl
          _ = 2^(H+f)*w := by rw [pow_add]; ring
          _ ≤ 3^H*w := Nat.mul_le_mul (pow_cmp hf) le_rfl
      have hU : 9*(10+288*j')-1 < 3*(2^H*w) := by omega
      have k2 : 2^d*(9*(10+288*j')-1) < 2^d*(3*(2^H*w)) :=
        mul_lt_mul_of_pos_left hU (by positivity)
      rw [show 2^d*(3*(2^H*w)) = 3*(2^d*(2^H*w)) by ring] at k2
      have pos : 0 < 2^d*(2^H*w) := by positivity
      generalize 2^d*(2^H*w) = X at k1 k2 pos
      generalize 2^d*(9*(10+288*j')-1) = Y at low k2
      omega

/-- Two tall parents of comparable size share no source reaching each target within its own
clock. No affordability hypothesis. -/
theorem clash {j₁ j₂ y i₁ i₂ : ℕ} (t₁ : Tall j₁) (t₂ : Tall j₂)
    (b₁₂ : 10+288*j₂ < 2*(10+288*j₁)) (b₂₁ : 10+288*j₁ < 2*(10+288*j₂))
    (c₁ : i₁ ≤ (10+288*j₁).log2+1) (c₂ : i₂ ≤ (10+288*j₂).log2+1)
    (h₁ : shortcutStep^[i₁] y = 9*(10+288*j₁)-1)
    (h₂ : shortcutStep^[i₂] y = 9*(10+288*j₂)-1) : j₁ = j₂ := by
  obtain ⟨H₁, w₁, f₁, a₁, hh₁, wp₁, wf₁, ff₁⟩ := t₁
  obtain ⟨H₂, w₂, f₂, a₂, hh₂, wp₂, wf₂, ff₂⟩ := t₂
  rcases lt_trichotomy i₁ i₂ with lt | eq | gt
  · exfalso
    have e : shortcutStep^[i₂-i₁] (shortcutStep^[i₁] y) = shortcutStep^[i₂] y := by
      rw [← iterate_add_apply, Nat.sub_add_cancel lt.le]
    rw [h₁, h₂] at e
    exact no_return a₁ hh₁ wp₁ wf₁ ff₁ b₁₂ (by omega) (by omega) e
  · subst eq
    rw [h₁] at h₂
    omega
  · exfalso
    have e : shortcutStep^[i₁-i₂] (shortcutStep^[i₂] y) = shortcutStep^[i₁] y := by
      rw [← iterate_add_apply, Nat.sub_add_cancel gt.le]
    rw [h₁, h₂] at e
    exact no_return a₂ hh₂ wp₂ wf₂ ff₂ b₂₁ (by omega) (by omega) e

/-- On a slab `X ≤ B < 2X`, distinct tall parents have disjoint sets of all sources visiting
their targets within their own clocks. -/
theorem slab_disjoint {X j₁ j₂ : ℕ} (t₁ : Tall j₁) (t₂ : Tall j₂)
    (l₁ : X ≤ 10+288*j₁) (u₁ : 10+288*j₁ < 2*X) (l₂ : X ≤ 10+288*j₂) (u₂ : 10+288*j₂ < 2*X)
    (ne : j₁ ≠ j₂) :
    Disjoint {y | ∃ i, i ≤ (10+288*j₁).log2+1 ∧ shortcutStep^[i] y = 9*(10+288*j₁)-1}
      {y | ∃ i, i ≤ (10+288*j₂).log2+1 ∧ shortcutStep^[i] y = 9*(10+288*j₂)-1} := by
  rw [Set.disjoint_left]
  rintro y ⟨i₁, c₁, h₁⟩ ⟨i₂, c₂, h₂⟩
  exact ne (clash t₁ t₂ (by omega) (by omega) c₁ c₂ h₁ h₂)

/-- An affordable source at clock `i` for the parent `B = 10+288j` (original budget `K y ≤ B`). -/
def Src (j y i : ℕ) : Prop :=
  0 < y ∧ 196609*y ≤ 10+288*j ∧ i ≤ (10+288*j).log2+1 ∧
    shortcutStep^[i] y = 9*(10+288*j)-1

/-- An actual affordable upper hit. -/
def Affordable (j : ℕ) : Prop := ∃ i y, Src j y i

noncomputable section
open Classical

/-- The minimum clock of an affordable upper hit. -/
def clock (j : ℕ) : ℕ := if h : Affordable j then Nat.find h else 0

/-- A source at the minimum clock. -/
def src (j : ℕ) : ℕ := if h : Affordable j then Classical.choose (Nat.find_spec h) else 0

theorem src_spec {j : ℕ} (h : Affordable j) :
    Src j (src j) (clock j) ∧ ∀ i y, Src j y i → clock j ≤ i := by
  unfold src clock
  rw [dif_pos h, dif_pos h]
  exact ⟨Classical.choose_spec (Nat.find_spec h), fun i y hs => Nat.find_min' h ⟨y, hs⟩⟩

/-- Minimality: the first step leaves the budget, so `2*(B/K)+1 ≤ 3*src j`. -/
theorem src_lower {j : ℕ} (h : Affordable j) : 2*((10+288*j)/196609)+1 ≤ 3*src j := by
  obtain ⟨⟨yp, cost, cl, hit⟩, mn⟩ := src_spec h
  generalize src j = y at yp cost cl hit
  generalize clock j = i at mn cl hit
  cases i with
  | zero =>
    change y = _ at hit
    omega
  | succ i =>
    rw [iterate_succ_apply] at hit
    have hl := TriplingAffordableDoublingStep.halfLe y
    have out : ¬ 196609*shortcutStep y ≤ 10+288*j := by
      intro c
      have := mn i (shortcutStep y) ⟨by omega, c, by omega, hit⟩
      omega
    rcases Nat.mod_two_eq_zero_or_one y with e | o
    · rw [even_step e] at out
      omega
    · rw [odd_step o] at out
      omega

/-- The minimum-clock source map is injective on any set of tall affordable parents. -/
theorem src_injOn (S : Set ℕ) (hS : ∀ j ∈ S, Tall j ∧ Affordable j) : Set.InjOn src S := by
  intro j₁ m₁ j₂ m₂ e
  obtain ⟨t₁, a₁⟩ := hS j₁ m₁
  obtain ⟨t₂, a₂⟩ := hS j₂ m₂
  obtain ⟨⟨yp₁, cost₁, cl₁, hit₁⟩, -⟩ := src_spec a₁
  obtain ⟨⟨yp₂, cost₂, cl₂, hit₂⟩, -⟩ := src_spec a₂
  have lo₁ := src_lower a₁
  have lo₂ := src_lower a₂
  rw [e] at yp₁ cost₁ hit₁ lo₁
  generalize src j₂ = y at yp₁ cost₁ hit₁ lo₁ yp₂ cost₂ hit₂ lo₂
  exact clash t₁ t₂ (by omega) (by omega) cl₁ cl₂ hit₁ hit₂

theorem card_le_of_mapsTo (S E : Finset ℕ) (hS : ∀ j ∈ S, Tall j ∧ Affordable j)
    (hE : ∀ j ∈ S, src j ∈ E) : S.card ≤ E.card :=
  Finset.card_le_card_of_injOn src (by intro j hj; exact hE j hj)
    (src_injOn (S : Set ℕ) (fun j hj => hS j hj))

/-- The eligible distinct sources below the budget of `N`: `1 ≤ y ≤ N/K` reaching the target of
some parent in `S` affordably within that parent's own clock. -/
def eligible (S : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (N/196609)).filter (fun y => ∃ j ∈ S, ∃ i, Src j y i)

theorem card_le_eligible (S : Finset ℕ) (hS : ∀ j ∈ S, Tall j ∧ Affordable j) (N : ℕ)
    (hN : ∀ j ∈ S, 10+288*j ≤ N) : S.card ≤ (eligible S N).card := by
  apply card_le_of_mapsTo S _ hS
  intro j hj
  obtain ⟨sp, -⟩ := src_spec (hS j hj).2
  have sp' := sp
  obtain ⟨yp, cost, -, -⟩ := sp'
  have bN := hN j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨yp, by omega⟩, j, hj, clock j, sp⟩

theorem card_le_budget (S : Finset ℕ) (hS : ∀ j ∈ S, Tall j ∧ Affordable j) (N : ℕ)
    (hN : ∀ j ∈ S, 10+288*j ≤ N) : S.card ≤ N/196609 :=
  (card_le_eligible S hS N hN).trans ((Finset.card_filter_le _ _).trans (by simp))

end

#print axioms no_return
#print axioms slab_disjoint
#print axioms src_injOn
#print axioms card_le_eligible
#print axioms card_le_budget

end CollatzConjecture.TallPaidSourceAllocation
