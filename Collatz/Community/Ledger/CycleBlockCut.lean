import Mathlib
import Collatz.Community.Ledger.CycleBlockAffine
import Collatz.Community.Ledger.CycleBlockLambdaBridge

/-!
# Cutting a closed word into blocks for `closed_word_lambda`

Part lean-64097bc15453. `CycleBlockLambdaBridge.closed_word_lambda` needs periodic block data.
Here it is built from a closed word `Path w x x` (`CycleBlockAffine.Path`):

* `path_append`, `path_unique`, the endpoint `pt` and `path_pt`;
* `wrd L ds n`: the first `n` blocks `replicate (L i) 1 ++ ds i` concatenated;
* `blocks_lambda`: for blocks with drops `≥ 2`, `Path (wrd L ds r) x x` and every prefix
  endpoint `≥ 7`, `s log 2 - k log 3 < bound r k` (`s` = sum, `k` = length of the word);
  the side conditions `y + 1 = 2^(L+1) U`, `U ≥ 1` come from `valuation_block`;
* `exists_cut`: `u ++ [b]` (`b ≥ 2`) is cut into blocks ending in one drop each,
  `r` = the number of entries `≥ 2`;
* `cycle_word_lambda`: a closed word with at least one entry `≥ 2`, all entries `≥ 1` and all
  path points `≥ 7` satisfies `s log 2 - k log 3 < bound r k` with
  `r = w.countP (2 ≤ ·)` (rotation handled here).
-/

namespace CollatzConjecture.CycleBlockCut

open CycleBlockAffine

/-- The right-hand side of `CycleBlockLambdaFixed.fixed_r_lambda`. -/
noncomputable def bound (r k : ℕ) : ℝ :=
  8 * r / 3 *
    Real.exp (-(r * Real.log 12 * (Real.log 3 / Real.log 2 - 1) /
      (2 * ((Real.log 3 / Real.log 2) ^ r - 1)))) *
    Real.exp (-(Real.log (4 / 3) / 2 * (Real.log 3 / Real.log 2 - 1) /
      ((Real.log 3 / Real.log 2) ^ r - 1)) * (k : ℝ))

theorem path_append : ∀ (a b : List ℕ) (y y' : ℤ),
    Path (a ++ b) y y' ↔ ∃ z, Path a y z ∧ Path b z y'
  | [], b, y, y' => by
    rw [List.nil_append]
    constructor
    · intro h
      exact ⟨y, (path_nil y y).2 rfl, h⟩
    · rintro ⟨z, hz, h⟩
      rw [path_nil] at hz
      rw [hz]
      exact h
  | c :: a, b, y, y' => by
    rw [List.cons_append, path_cons]
    constructor
    · rintro ⟨w, hw, h⟩
      obtain ⟨z, h1, h2⟩ := (path_append a b w y').1 h
      exact ⟨z, (path_cons c a y z).2 ⟨w, hw, h1⟩, h2⟩
    · rintro ⟨z, h1, h2⟩
      obtain ⟨w, hw, h1⟩ := (path_cons c a y z).1 h1
      exact ⟨w, hw, (path_append a b w y').2 ⟨z, h1, h2⟩⟩

theorem path_unique : ∀ (a : List ℕ) (y z z' : ℤ), Path a y z → Path a y z' → z = z'
  | [], y, z, z', h, h' => by
    rw [path_nil] at h h'
    rw [← h, ← h']
  | b :: a, y, z, z', h, h' => by
    rw [path_cons] at h h'
    obtain ⟨w, hw, h⟩ := h
    obtain ⟨w', hw', h'⟩ := h'
    have h2 : (2 : ℤ) ^ b * w = 2 ^ b * w' := by rw [hw, hw']
    have e : w = w' := mul_left_cancel₀ (by positivity) h2
    rw [e] at h
    exact path_unique a w' z z' h h'

/-- The endpoint of a word from a start point. -/
def pt : List ℕ → ℤ → ℤ
  | [], y => y
  | b :: bs, y => pt bs ((3 * y + 1) / 2 ^ b)

theorem path_pt : ∀ (a : List ℕ) (y z : ℤ), Path a y z → pt a y = z
  | [], y, z, h => by
    rw [path_nil] at h
    exact h
  | b :: bs, y, z, h => by
    rw [path_cons] at h
    obtain ⟨w, hw, h⟩ := h
    have hw' : (3 * y + 1) / 2 ^ b = w := by
      rw [← hw]
      first
        | exact Int.mul_ediv_cancel_left w (by positivity)
        | exact Int.mul_ediv_cancel_left _ (by positivity)
        | (rw [mul_comm]; exact Int.mul_ediv_cancel w (by positivity))
    show pt bs ((3 * y + 1) / 2 ^ b) = z
    rw [hw']
    exact path_pt bs w z h

/-- The first `n` blocks, concatenated. -/
def wrd (L : ℕ → ℕ) (ds : ℕ → List ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => wrd L ds n ++ (List.replicate (L n) 1 ++ ds n)

theorem wrd_prefix (L : ℕ → ℕ) (ds : ℕ → List ℕ) (n : ℕ) :
    ∀ m, n ≤ m → ∃ T, wrd L ds m = wrd L ds n ++ T
  | 0, h => ⟨[], by rw [Nat.le_zero.mp h, List.append_nil]⟩
  | m + 1, h => by
    rcases Nat.lt_or_ge n (m + 1) with h' | h'
    · obtain ⟨T, hT⟩ := wrd_prefix L ds n m (by omega)
      refine ⟨T ++ (List.replicate (L m) 1 ++ ds m), ?_⟩
      show wrd L ds m ++ (List.replicate (L m) 1 ++ ds m) = _
      rw [hT, List.append_assoc]
    · have e : n = m + 1 := by omega
      rw [e]
      exact ⟨[], (List.append_nil _).symm⟩

theorem wrd_sum (L : ℕ → ℕ) (ds : ℕ → List ℕ) :
    ∀ n, (wrd L ds n).sum = ∑ i ∈ Finset.range n, (L i + (ds i).sum)
  | 0 => by simp [wrd]
  | n + 1 => by
    rw [Finset.sum_range_succ, ← wrd_sum L ds n]
    show (wrd L ds n ++ (List.replicate (L n) 1 ++ ds n)).sum = _
    simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one] <;> ring

theorem wrd_length (L : ℕ → ℕ) (ds : ℕ → List ℕ) :
    ∀ n, (wrd L ds n).length = ∑ i ∈ Finset.range n, (L i + (ds i).length)
  | 0 => by simp [wrd]
  | n + 1 => by
    rw [Finset.sum_range_succ, ← wrd_length L ds n]
    show (wrd L ds n ++ (List.replicate (L n) 1 ++ ds n)).length = _
    simp only [List.length_append, List.length_replicate] <;> ring

theorem wrd_congr (L L' : ℕ → ℕ) (ds ds' : ℕ → List ℕ) : ∀ n, (∀ i < n, L i = L' i) →
    (∀ i < n, ds i = ds' i) → wrd L ds n = wrd L' ds' n
  | 0, _, _ => rfl
  | n + 1, hL, hD => by
    show wrd L ds n ++ (List.replicate (L n) 1 ++ ds n) =
      wrd L' ds' n ++ (List.replicate (L' n) 1 ++ ds' n)
    rw [wrd_congr L L' ds ds' n (fun i hi => hL i (by omega)) (fun i hi => hD i (by omega)),
      hL n (by omega), hD n (by omega)]

theorem prefix_path (L : ℕ → ℕ) (ds : ℕ → List ℕ) (r : ℕ) (x : ℤ)
    (hp : Path (wrd L ds r) x x) {n : ℕ} (hn : n ≤ r) :
    Path (wrd L ds n) x (pt (wrd L ds n) x) := by
  obtain ⟨T, hT⟩ := wrd_prefix L ds n r hn
  rw [hT, path_append] at hp
  obtain ⟨z, hz, -⟩ := hp
  rwa [path_pt _ _ _ hz]

theorem block_path (L : ℕ → ℕ) (ds : ℕ → List ℕ) (r : ℕ) (x : ℤ)
    (hp : Path (wrd L ds r) x x) {j : ℕ} (hj : j < r) :
    Path (List.replicate (L j) 1 ++ ds j) (pt (wrd L ds j) x) (pt (wrd L ds (j + 1)) x) := by
  have h := prefix_path L ds r x hp (show j + 1 ≤ r by omega)
  have e : wrd L ds (j + 1) = wrd L ds j ++ (List.replicate (L j) 1 ++ ds j) := rfl
  rw [e] at h
  obtain ⟨z0, h1, h2⟩ := (path_append _ _ _ _).1 h
  rw [path_pt _ _ _ h1, e]
  exact h2

/-- **The bound for a closed word given as blocks.** -/
theorem blocks_lambda (r : ℕ) (hr : 0 < r) (L : ℕ → ℕ) (ds : ℕ → List ℕ) (x : ℤ)
    (hd : ∀ i < r, ∀ b ∈ ds i, 2 ≤ b) (hne : ∀ i < r, ds i ≠ [])
    (hp : Path (wrd L ds r) x x)
    (h7 : ∀ n ≤ r, ∀ z, Path (wrd L ds n) x z → 7 ≤ z) :
    (((wrd L ds r).sum : ℕ) : ℝ) * Real.log 2 - (((wrd L ds r).length : ℕ) : ℝ) * Real.log 3 <
      bound r (wrd L ds r).length := by
  set y : ℕ → ℤ := fun i => pt (wrd L ds (i % r)) x with hy
  set U : ℕ → ℤ := fun i => (y i + 1) / 2 ^ (L (i % r) + 1) with hUdef
  have hmod : ∀ i, i % r < r := fun i => Nat.mod_lt i hr
  have hnext : ∀ i, y (i + 1) = pt (wrd L ds (i % r + 1)) x := by
    intro i
    have hi1 : i + 1 = (i % r + 1) + r * (i / r) := by linarith [Nat.div_add_mod i r]
    show pt (wrd L ds ((i + 1) % r)) x = _
    rw [hi1, Nat.add_mul_mod_self_left]
    rcases Nat.lt_or_ge (i % r + 1) r with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have he : i % r + 1 = r := by have := hmod i; omega
      rw [he, Nat.mod_self]
      show x = pt (wrd L ds r) x
      exact (path_pt _ _ _ hp).symm
  have hblock : ∀ i, Path (List.replicate (L (i % r)) 1 ++ ds (i % r)) (y i) (y (i + 1)) := by
    intro i
    rw [hnext i]
    exact block_path L ds r x hp (hmod i)
  have h8 : ∀ i, 8 ≤ y i + 1 := by
    intro i
    have := h7 (i % r) (le_of_lt (hmod i)) (y i) (prefix_path L ds r x hp (le_of_lt (hmod i)))
    linarith
  have hdvd : ∀ i, (2 : ℤ) ^ (L (i % r) + 1) ∣ y i + 1 := by
    intro i
    have hb := hblock i
    rw [path_append] at hb
    obtain ⟨z, hz1, hz2⟩ := hb
    have hj := hmod i
    cases hds : ds (i % r) with
    | nil => exact absurd hds (hne _ hj)
    | cons b rest =>
      rw [hds, path_cons] at hz2
      obtain ⟨w, hw, -⟩ := hz2
      have hb2 : 2 ≤ b := hd _ hj b (by rw [hds]; simp)
      have h4 : (4 : ℤ) ∣ 3 * z + 1 := by
        refine ⟨2 ^ (b - 2) * w, ?_⟩
        rw [← hw]
        have e : (2 : ℤ) ^ b = 4 * 2 ^ (b - 2) := by
          rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]
          congr 1
          omega
        rw [e]
        ring
      exact (valuation_block _ _ _ hz1 h4).1
  have hU : ∀ i, y i + 1 = 2 ^ (L (i % r) + 1) * U i := by
    intro i
    first
      | exact (Int.mul_ediv_cancel' (hdvd i)).symm
      | exact (Int.mul_ediv_cancel_of_dvd (hdvd i)).symm
  have hU1 : ∀ i, 1 ≤ U i := by
    intro i
    by_contra hc
    have hc' : U i ≤ 0 := by omega
    have hp2 : (0 : ℤ) < 2 ^ (L (i % r) + 1) := by positivity
    have := hU i
    have := h8 i
    nlinarith
  have hlen : ∀ i, 1 ≤ (ds (i % r)).length := by
    intro i
    have := hne _ (hmod i)
    cases h : ds (i % r) with
    | nil => exact absurd h this
    | cons b rest => simp
  have hper : ∀ i, y (i + r) = y i := by
    intro i
    show pt (wrd L ds ((i + r) % r)) x = pt (wrd L ds (i % r)) x
    rw [Nat.add_mod_right]
  have h : ((∑ i ∈ Finset.range r, (L (i % r) + (ds (i % r)).sum) : ℕ) : ℝ) * Real.log 2 -
      ((∑ i ∈ Finset.range r, (L (i % r) + (ds (i % r)).length) : ℕ) : ℝ) * Real.log 3 <
      bound r (∑ i ∈ Finset.range r, (L (i % r) + (ds (i % r)).length)) :=
    CycleBlockLambdaBridge.closed_word_lambda r hr (fun i => L (i % r)) (fun i => ds (i % r)) y U
      (fun i => hd _ (hmod i)) hlen hblock hU hU1 h8 hper
  have hS : (∑ i ∈ Finset.range r, (L (i % r) + (ds (i % r)).sum)) = (wrd L ds r).sum := by
    rw [wrd_sum]
    exact Finset.sum_congr rfl (fun i hi => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hi)])
  have hK : (∑ i ∈ Finset.range r, (L (i % r) + (ds (i % r)).length)) =
      (wrd L ds r).length := by
    rw [wrd_length]
    exact Finset.sum_congr rfl (fun i hi => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hi)])
  rw [hS, hK] at h
  exact h

theorem trailing (u : List ℕ) : ∃ P m, u = P ++ List.replicate m 1 ∧
    (P = [] ∨ ∃ P' c, P = P' ++ [c] ∧ c ≠ 1) := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨[], 0, by simp, Or.inl rfl⟩
  | append_singleton l a ih =>
    by_cases ha : a = 1
    · obtain ⟨P, m, hl, hP⟩ := ih
      refine ⟨P, m + 1, ?_, hP⟩
      first
        | (rw [hl, ha, List.replicate_succ', List.append_assoc])
        | (rw [hl, ha, List.replicate_add, List.append_assoc]; rfl)
    · exact ⟨l ++ [a], 0, by simp, Or.inr ⟨l, a, rfl, ha⟩⟩

theorem countP_block (m b : ℕ) (hb : 2 ≤ b) :
    (List.replicate m 1 ++ [b]).countP (fun a => decide (2 ≤ a)) = 1 := by
  induction m with
  | zero => simp [hb]
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, List.countP_cons]
    simpa using ih

theorem exists_cut_aux : ∀ n (u : List ℕ), u.length < n → (∀ a ∈ u, 1 ≤ a) → ∀ b, 2 ≤ b →
    ∃ r L ds, 0 < r ∧ (∀ i < r, ∀ b' ∈ ds i, 2 ≤ b') ∧ (∀ i < r, ds i ≠ []) ∧
      wrd L ds r = u ++ [b] ∧ r = (u ++ [b]).countP (fun a => decide (2 ≤ a))
  | 0, u, hn, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, u, hn, hu, b, hb => by
    obtain ⟨P, m, hPm, hP⟩ := trailing u
    rcases hP with rfl | ⟨P', c, rfl, hc⟩
    · refine ⟨1, fun _ => m, fun _ => [b], one_pos, ?_, ?_, ?_, ?_⟩
      · intro i _ b' hb'
        simp at hb'
        omega
      · intro i _
        simp
      · rw [hPm]
        first
          | rfl
          | simp [wrd]
      · rw [hPm, List.nil_append, countP_block m b hb]
    · have hc1 : 1 ≤ c := hu c (by rw [hPm]; simp)
      have hc2 : 2 ≤ c := by omega
      have hlu : u.length = P'.length + 1 + m := by
        rw [hPm]
        simp only [List.length_append, List.length_singleton, List.length_replicate] <;> omega
      have hlen : P'.length < n := by omega
      obtain ⟨r', L', ds', hr', hd', hne', hw', hc'⟩ :=
        exists_cut_aux n P' hlen (fun a ha => hu a (by rw [hPm]; simp [ha])) c hc2
      set L2 : ℕ → ℕ := fun i => if i = r' then m else L' i with hL2
      set ds2 : ℕ → List ℕ := fun i => if i = r' then [b] else ds' i with hds2
      refine ⟨r' + 1, L2, ds2, Nat.succ_pos _, ?_, ?_, ?_, ?_⟩
      · intro i hi b' hb'
        by_cases h : i = r'
        · have : b' = b := by simpa [hds2, h] using hb'
          omega
        · have hb'' : b' ∈ ds' i := by simpa [hds2, h] using hb'
          exact hd' i (by omega) b' hb''
      · intro i hi
        by_cases h : i = r'
        · simp [hds2, h]
        · simpa [hds2, h] using hne' i (by omega)
      · have e1 : wrd L2 ds2 r' = wrd L' ds' r' :=
          wrd_congr L2 L' ds2 ds' r' (fun i hi => by simp [hL2, Nat.ne_of_lt hi])
            (fun i hi => by simp [hds2, Nat.ne_of_lt hi])
        have e2 : wrd L2 ds2 (r' + 1) = wrd L2 ds2 r' ++ (List.replicate (L2 r') 1 ++ ds2 r') :=
          rfl
        have hL : L2 r' = m := by simp [hL2]
        have hD : ds2 r' = [b] := by simp [hds2]
        rw [e2, e1, hL, hD, hw', hPm]
        simp
      · rw [hPm, List.append_assoc (P' ++ [c]), List.countP_append, countP_block m b hb, ← hc']

/-- **Cutting a word that ends in a drop**. -/
theorem exists_cut (u : List ℕ) (b : ℕ) (hu : ∀ a ∈ u, 1 ≤ a) (hb : 2 ≤ b) :
    ∃ r L ds, 0 < r ∧ (∀ i < r, ∀ b' ∈ ds i, 2 ≤ b') ∧ (∀ i < r, ds i ≠ []) ∧
      wrd L ds r = u ++ [b] ∧ r = (u ++ [b]).countP (fun a => decide (2 ≤ a)) :=
  exists_cut_aux (u.length + 1) u (Nat.lt_succ_self _) hu b hb

/-- **The bound for a closed word ending in a drop.** -/
theorem closed_word_cut_lambda (u : List ℕ) (b : ℕ) (x : ℤ) (hu : ∀ a ∈ u, 1 ≤ a) (hb : 2 ≤ b)
    (hp : Path (u ++ [b]) x x) (h7 : ∀ A B z, u ++ [b] = A ++ B → Path A x z → 7 ≤ z) :
    (((u ++ [b]).sum : ℕ) : ℝ) * Real.log 2 - (((u ++ [b]).length : ℕ) : ℝ) * Real.log 3 <
      bound ((u ++ [b]).countP (fun a => decide (2 ≤ a))) (u ++ [b]).length := by
  obtain ⟨r, L, ds, hr, hd, hne, hw, hrc⟩ := exists_cut u b hu hb
  have h := blocks_lambda r hr L ds x hd hne (by rw [hw]; exact hp)
    (fun n hn z hz => by
      obtain ⟨T, hT⟩ := wrd_prefix L ds n r hn
      exact h7 (wrd L ds n) T z (by rw [← hw, hT]) hz)
  rw [hw, hrc] at h
  exact h

/-- **The bound for any closed word with a drop** (`r` = number of entries `≥ 2`). -/
theorem cycle_word_lambda (w : List ℕ) (x : ℤ) (hw : ∀ a ∈ w, 1 ≤ a) (hdrop : ∃ a ∈ w, 2 ≤ a)
    (hp : Path w x x) (h7 : ∀ A B z, w = A ++ B → Path A x z → 7 ≤ z) :
    ((w.sum : ℕ) : ℝ) * Real.log 2 - ((w.length : ℕ) : ℝ) * Real.log 3 <
      bound (w.countP (fun a => decide (2 ≤ a))) w.length := by
  obtain ⟨b, hbw, hb⟩ := hdrop
  obtain ⟨A, C, hAC⟩ := List.append_of_mem hbw
  have esplit : A ++ b :: C = (A ++ [b]) ++ C := by simp
  have hp' := hp
  rw [hAC, esplit, path_append] at hp'
  obtain ⟨z, hz1, hz2⟩ := hp'
  have hpv : Path (C ++ A ++ [b]) z z := by
    rw [List.append_assoc, path_append]
    exact ⟨x, hz2, hz1⟩
  have hu : ∀ a ∈ C ++ A, 1 ≤ a := fun a ha => hw a (by
    rw [hAC]
    simp only [List.mem_append, List.mem_cons] at ha ⊢
    tauto)
  have h7' : ∀ P Q t, C ++ A ++ [b] = P ++ Q → Path P z t → 7 ≤ t := by
    intro P Q t hPQ hPt
    rw [List.append_assoc] at hPQ
    rcases List.append_eq_append_iff.mp hPQ with ⟨a', hP, hQ⟩ | ⟨c', hC, hQ⟩
    · rw [hP, path_append] at hPt
      obtain ⟨x', hx'1, hx'2⟩ := hPt
      have e : x' = x := path_unique C z x' x hx'1 hz2
      rw [e] at hx'2
      exact h7 a' (Q ++ C) t (by rw [hAC, esplit, hQ, List.append_assoc]) hx'2
    · exact h7 (A ++ [b] ++ P) c' t (by rw [hAC, esplit, hC]; simp)
        (by rw [path_append]; exact ⟨z, hz1, hPt⟩)
  have h := closed_word_cut_lambda (C ++ A) b z hu hb hpv h7'
  have hs : (C ++ A ++ [b]).sum = w.sum := by
    rw [hAC]
    simp only [List.sum_append, List.sum_cons, List.sum_nil] <;> ring
  have hk : (C ++ A ++ [b]).length = w.length := by
    rw [hAC]
    simp only [List.length_append, List.length_cons, List.length_nil] <;> ring
  have hc : (C ++ A ++ [b]).countP (fun a => decide (2 ≤ a)) =
      w.countP (fun a => decide (2 ≤ a)) := by
    rw [hAC]
    simp only [List.countP_append, List.countP_cons, List.countP_nil] <;> ring
  rw [hs, hk, hc] at h
  exact h

#print axioms blocks_lambda
#print axioms cycle_word_lambda

end CollatzConjecture.CycleBlockCut
