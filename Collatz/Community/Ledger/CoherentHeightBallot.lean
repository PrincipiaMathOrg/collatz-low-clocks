import Collatz.Community.Ledger.CoherentHeightDecay

/-!
# Theorem C on the block-boundary ballot class (weyl-3J §3, Theorem C(ii))

Builds on `CoherentHeightDecay` (Lemma W_H, Theorem C(i), `pairing_swap`).

* `EW_swap_le`: the pairing bound `|E_p[G(w)·e(θc_w)]| ≤ E_p[Π_{mixed}|cos π x_i|]` for any
  weight `G` with `|G| ≤ 1` that is invariant under the swap `01 ↔ 10` inside every block
  `{2i+ι, 2i+1+ι}` (`ι = n mod 2`), for words of **any** length `n` (the odd prefix letter is
  absorbed into the weight).
* **`swapClosed_word_type`**: for a swap-closed set `S` of words of length `n` (any parity),
  `|Σ_{w ∈ S ∩ V_{n,k}} e(θc_w)| ≤ (n+1)·C(n,k)·(1 − a_{k/n})^{⌊min(⌊n/2⌋,⌈m/2⌉)/L⌋}`
  under the height hypothesis of `heightDecay_type`.
* `BallotAll c κ` (`B_κ`: `e_j ≤ c·j + κ` for all `j ≤ |w|`, `e_j` = zeros among the first `j`
  letters) and `BallotBlock c κ` (`B′_κ`: the same, tested only at `j ≡ |w| (mod 2)`, i.e. at block
  boundaries `j = ι + 2i`, which include `j = |w|`).
  `ballotBlock_swapClosed`: `B′_κ` is swap-closed.  `B_κ ⊆ B′_κ ⊆ B_{κ+1}` (the latter for `c ≥ 0`).
* **`cycle_lemma`**: if the word has at most `c·|w| + κ` zeros and `κ ≥ 0`, some rotation lies in
  `B_κ`.  **`card_Vset_le_ballot`**: `|V_{n,k}| ≤ n·|B_κ ∩ V_{n,k}|` when `n − k ≤ c·n + κ`.
* **`ballot_type`** / **`theoremC_ballot`** (weyl-3J Theorem C(ii)):
  `|Σ_{w ∈ B′_κ ∩ V_{n,k}} e(θc_w)| ≤ n(n+1)·|B′_κ ∩ V_{n,k}|·(1 − a_{k/n})^E`,
  `E = ⌊min(⌊n/2⌋,⌈m/2⌉)/L⌋`; in weyl-3J's parametrisation `θ = ξ/3^m`, `c = 1 − 1/log₂3`,
  hypothesis `k ≥ n/log₂3 − κ`.
-/

namespace CollatzConjecture.Ledger.CoherentHeightBallot

open CollatzConjecture.Ledger.OffCoherentDecay CollatzConjecture.Ledger.OffCoherentDecayFull
  CollatzConjecture.Ledger.CoherentHeightDecay

/-! ## Swap-closed pairing for words of any length -/

lemma length_swapAt : ∀ (i : ℕ) (l : List (Bool × Bool)), (swapAt i l).length = l.length
  | i, [] => by cases i <;> rfl
  | 0, b :: l => rfl
  | i + 1, b :: l => by simp [swapAt, length_swapAt i l]

/-- A set of words of length `n` is swap-closed if it is invariant under the swap of the two
letters of every block `{ι + 2i, ι + 2i + 1}` (`ι = n mod 2`; the word is `u ++ flat l` with
`|u| = ι`). -/
def WordSwapClosed (n : ℕ) (S : List Bool → Prop) : Prop :=
  ∀ (u : List Bool) (l : List (Bool × Bool)) (i : ℕ), u.length = n % 2 → l.length = n / 2 →
    (S (u ++ flat (swapAt i l)) ↔ S (u ++ flat l))

/-- **Pairing for swap-invariant weights, any length.**  If `|G| ≤ 1` and `G` is invariant under
every block swap, then `|E_p[G(w)·e(θc_w)]| ≤ E_p[Π_{mixed i}|cos(π θ 2^ι 4^i 3^{j_i})|]`. -/
theorem EW_swap_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) (G : List Bool → ℂ)
    (hG : ∀ w, ‖G w‖ ≤ 1)
    (hsw : ∀ (u : List Bool) (l : List (Bool × Bool)) (i : ℕ), u.length = n % 2 →
      l.length = n / 2 → G (u ++ flat (swapAt i l)) = G (u ++ flat l))
    (θ : ℝ) :
    ‖∑ v : Fin n → Bool, ((((List.ofFn v).map (bern p)).prod : ℝ) : ℂ) *
        (G (List.ofFn v) * eC (θ * (cw (List.ofFn v) : ℝ)))‖ ≤
      Ex (μp p) (n / 2) (pcR (θ * 2 ^ (n % 2))) := by
  set ι := n % 2
  set N := n / 2
  set F : List Bool → ℂ := fun w => G w * eC (θ * (cw w : ℝ)) with hF
  have hEW : (∑ v : Fin n → Bool, ((((List.ofFn v).map (bern p)).prod : ℝ) : ℂ) *
        (G (List.ofFn v) * eC (θ * (cw (List.ofFn v) : ℝ)))) = ExC (bern p) n F := by
    rw [ExC_eq_sum]
  set ψ : List (Bool × Bool) → ℂ := fun l => if l.length = N then ExC (bern p) ι
    (fun u => G (u ++ flat l) * eC (θ * ((3 : ℝ) ^ onesL l * (cw u : ℝ)))) else 0 with hψ
  have hψ1 : ∀ l, ‖ψ l‖ ≤ (fun _ => (1 : ℝ)) l := by
    intro l
    simp only [hψ]
    split_ifs
    · refine (norm_ExC_le (bern_nonneg h0 h1) ι _).trans ?_
      refine (Ex_mono (bern_nonneg h0 h1) ι (g := fun _ => 1) (fun u _ => ?_)).trans
        (le_of_eq (Ex_one_const (bern_sum p) ι))
      rw [norm_mul, norm_eC, mul_one]; exact hG _
    · simp
  have hψsw : ∀ i l, ψ (swapAt i l) = ψ l := by
    intro i l
    simp only [hψ, length_swapAt, onesL_swapAt]
    split_ifs with hl
    · apply ExC_congr; intro u hu
      rw [hsw u l i hu hl]
    · rfl
  have hsplit : ExC (bern p) n F = ExC (μp p) N
      (fun l => ψ l * eC ((θ * 2 ^ ι) * (cw (flat l) : ℝ))) := by
    rw [show n = ι + 2 * N from (Nat.mod_add_div n 2).symm, ExC_append, ExC_blocks]
    apply ExC_congr; intro l hl
    simp only [hψ, hl, ite_true]
    rw [mul_comm, ← ExC_const_mul]
    apply ExC_congr; intro u hu
    simp only [hF, count_flat, cw_append, hu]
    rw [mul_left_comm, ← eC_add]
    congr 2
    push_cast; ring
  rw [hEW, hsplit]
  have := pairing_swap h0 h1 N (θ * 2 ^ ι) ψ (fun _ => 1) hψ1 hψsw
  simpa using this


open Classical in
/-- **Theorem C on swap-closed sets, words of any length.**  Let `S` be swap-closed on words of
length `n` (`WordSwapClosed n S`), `0 < n`, `k ≤ n`, and the height hypothesis
`|θ·2^a·3^j − z| ≥ η` (`a < n`, `j < m`, `z ∈ ℤ`) with `1 ≤ 54·4^{L−1}·η`, `L ≥ 1`.  Then
`|Σ_{w ∈ S ∩ V_{n,k}} e(θc_w)| ≤ (n+1)·C(n,k)·(1 − a_{k/n})^{⌊min(⌊n/2⌋,⌈m/2⌉)/L⌋}`. -/
theorem swapClosed_word_type {S : List Bool → Prop} {n : ℕ} (hS : WordSwapClosed n S)
    {θ η : ℝ} {m L k : ℕ} (hL1 : 1 ≤ L) (hL : 1 ≤ 54 * 4 ^ (L - 1) * η)
    (hH : ∀ a < n, ∀ j < m, ∀ z : ℤ, η ≤ |θ * 2 ^ a * 3 ^ j - z|)
    (hn : 0 < n) (hk : k ≤ n) :
    ‖∑ v ∈ (Vset n k).filter (fun v => S (List.ofFn v)), eC (θ * (cw (List.ofFn v) : ℝ))‖ ≤
      ((n : ℝ) + 1) * n.choose k *
        (1 - 2 * ((k : ℝ) / n) * (1 - (k : ℝ) / n) * (1 - Real.cos (Real.pi / 54))) ^
          (min (n / 2) ((m + 1) / 2) / L) := by
  set p : ℝ := (k : ℝ) / n with hpdef
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ p := by positivity
  have h1 : p ≤ 1 := by rw [hpdef, div_le_one hnR]; exact_mod_cast hk
  set w : ℝ := p ^ k * (1 - p) ^ (n - k) with hw
  have hw0 : 0 ≤ w := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  set Φ := ∑ v ∈ (Vset n k).filter (fun v => S (List.ofFn v)),
    eC (θ * (cw (List.ofFn v) : ℝ)) with hΦ
  set G : List Bool → ℂ := fun x => if S x ∧ x.count true = k then 1 else 0 with hGdef
  have hG1 : ∀ x, ‖G x‖ ≤ 1 := fun x => by simp only [hGdef]; split_ifs <;> simp
  have hGsw : ∀ (u : List Bool) (l : List (Bool × Bool)) (i : ℕ), u.length = n % 2 →
      l.length = n / 2 → G (u ++ flat (swapAt i l)) = G (u ++ flat l) := by
    intro u l i hu hl
    simp only [hGdef, hS u l i hu hl, List.count_append, count_flat, onesL_swapAt]
  have hP := EW_swap_le h0 h1 n G hG1 hGsw θ
  have hE : (∑ v : Fin n → Bool, ((((List.ofFn v).map (bern p)).prod : ℝ) : ℂ) *
        (G (List.ofFn v) * eC (θ * (cw (List.ofFn v) : ℝ)))) = (w : ℂ) * Φ := by
    rw [hΦ, Vset, Finset.filter_filter, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _
    rw [prod_map_bern]
    have hc := List.count_true_add_count_false (List.ofFn v)
    rw [List.length_ofFn] at hc
    simp only [hGdef]
    by_cases hc1 : (List.ofFn v).count true = k
    · by_cases hc2 : S (List.ofFn v)
      · simp only [hc1, hc2, and_self, ite_true]
        rw [show (List.ofFn v).count false = n - k by omega, hw]; push_cast; ring
      · simp only [hc2, false_and, and_false, ite_false, zero_mul, mul_zero]
    · simp only [hc1, false_and, and_false, ite_false, zero_mul, mul_zero]
  have hH' : ∀ i < n / 2, ∀ j' < m, ∀ z : ℤ,
      η ≤ |θ * 2 ^ (n % 2) * 4 ^ i * 3 ^ j' - z| := by
    intro i hi j' hj' z
    have ha : n % 2 + 2 * i < n := by omega
    have := hH (n % 2 + 2 * i) ha j' hj' z
    rwa [show θ * 2 ^ (n % 2 + 2 * i) * 3 ^ j' = θ * 2 ^ (n % 2) * 4 ^ i * 3 ^ j' by
      rw [pow_add, pow_mul]; norm_num; ring] at this
  have hG := hP.trans (ex_pcR_le hL1 hL hH' h0 h1)
  rw [hE, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0] at hG
  have ht := one_le_tilt hn hk
  rw [← hpdef] at ht
  have hK : 0 ≤ ((n : ℝ) + 1) * n.choose k := by positivity
  calc ‖Φ‖ ≤ ‖Φ‖ * (((n : ℝ) + 1) * n.choose k * w) := by
        refine le_mul_of_one_le_right (norm_nonneg _) ?_
        simpa [w, mul_assoc] using ht
    _ = ((n : ℝ) + 1) * n.choose k * (w * ‖Φ‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hG hK


/-! ## Ballot classes -/

/-- `B_κ`: `e_j(w) ≤ c·j + κ` for every `j ≤ |w|`, where `e_j(w)` = number of zeros (even
letters) among the first `j` letters. -/
def BallotAll (c κ : ℝ) (w : List Bool) : Prop :=
  ∀ j ≤ w.length, (((w.take j).count false : ℕ) : ℝ) ≤ c * j + κ

/-- `B′_κ` (weyl-3J Theorem C(ii)): the barrier `e_j ≤ c·j + κ` tested only at the block
boundaries `j ≡ |w| (mod 2)` (i.e. `j = ι + 2i`, `ι = |w| mod 2`; this includes `j = |w|`). -/
def BallotBlock (c κ : ℝ) (w : List Bool) : Prop :=
  ∀ j ≤ w.length, j % 2 = w.length % 2 → (((w.take j).count false : ℕ) : ℝ) ≤ c * j + κ

lemma ballotAll_block {c κ : ℝ} {w : List Bool} (h : BallotAll c κ w) : BallotBlock c κ w :=
  fun j hj _ => h j hj

/-- `B′_κ ⊆ B_{κ+1}` when `c ≥ 0`. -/
lemma ballotBlock_all {c κ : ℝ} (hc : 0 ≤ c) {w : List Bool} (h : BallotBlock c κ w)
    (hκ : 0 ≤ κ) : BallotAll c (κ + 1) w := by
  intro j hj
  by_cases hp : j % 2 = w.length % 2
  · have := h j hj hp; linarith
  · rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp; linarith
    · have h' := h (j - 1) (by omega) (by omega)
      have hsplit : w.take j = w.take (j - 1) ++ (w.drop (j - 1)).take 1 := by
        rw [← List.take_add]; congr 1; omega
      have hle : ((w.drop (j - 1)).take 1).count false ≤ 1 :=
        (List.count_le_length).trans (by simp)
      rw [hsplit, List.count_append]
      have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hj1] at h'
      push_cast
      have : (((w.drop (j - 1)).take 1).count false : ℝ) ≤ 1 := by exact_mod_cast hle
      nlinarith

/-- Swapping the letters inside blocks permutes every even-length prefix. -/
lemma perm_take_flat_swapAt : ∀ (i : ℕ) (l : List (Bool × Bool)) (j : ℕ),
    ((flat (swapAt i l)).take (2 * j)).Perm ((flat l).take (2 * j))
  | i, [], j => by cases i <;> simp [swapAt]
  | _, _ :: _, 0 => by simp
  | 0, b :: l, j + 1 => by
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    simp only [swapAt, swapB, flat, List.take_succ_cons]
    exact List.Perm.swap _ _ _
  | i + 1, b :: l, j + 1 => by
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    simp only [swapAt, flat, List.take_succ_cons]
    exact ((perm_take_flat_swapAt i l j).cons _).cons _

/-- **`B′_κ` is swap-closed** (a swap inside block `i` changes `e_j` only at the mid-block
position `j = ι + 2i + 1`, which is never tested). -/
theorem ballotBlock_swapClosed (c κ : ℝ) (n : ℕ) : WordSwapClosed n (BallotBlock c κ) := by
  intro u l i hu _
  have hlen : (u ++ flat (swapAt i l)).length = (u ++ flat l).length := by
    simp [flat_length, length_swapAt]
  have hcount : ∀ j, j % 2 = (u ++ flat l).length % 2 →
      ((u ++ flat (swapAt i l)).take j).count false = ((u ++ flat l).take j).count false := by
    intro j hj
    have hι : u.length < 2 := by rw [hu]; exact Nat.mod_lt _ (by norm_num)
    have hlen' : (u ++ flat l).length = u.length + 2 * l.length := by simp [flat_length]
    rw [hlen'] at hj
    have hju : u.length ≤ j := by omega
    rw [List.take_append, List.take_append, List.take_of_length_le hju,
      show j - u.length = 2 * ((j - u.length) / 2) by omega]
    exact ((perm_take_flat_swapAt i l _).append_left u).count_eq false
  constructor
  · intro h j hj hp
    rw [← hcount j hp]; exact h j (by rwa [hlen]) (by rwa [hlen])
  · intro h j hj hp
    rw [hlen] at hj hp
    rw [hcount j hp]; exact h j hj hp

/-! ## The cycle lemma -/

/-- **Cycle lemma.**  If `w` (nonempty) has at most `c·|w| + κ` zeros and `κ ≥ 0`, then some
rotation `w.rotate t`, `t < |w|`, lies in `B_κ`.  (Rotate to start after a maximum of
`e_j − c·j` over `0 ≤ j < |w|`.) -/
theorem cycle_lemma {c κ : ℝ} (hκ : 0 ≤ κ) (w : List Bool) (hw : 0 < w.length)
    (htot : ((w.count false : ℕ) : ℝ) ≤ c * w.length + κ) :
    ∃ t < w.length, BallotAll c κ (w.rotate t) := by
  set K := w.length with hK
  set P : ℕ → ℝ := fun j => (((w.take j).count false : ℕ) : ℝ) with hP
  obtain ⟨t, ht, hmax⟩ := (Finset.range K).exists_max_image (fun j => P j - c * j)
    ⟨0, by simp [hw]⟩
  rw [Finset.mem_range] at ht
  refine ⟨t, ht, ?_⟩
  intro j hj
  rw [List.length_rotate] at hj
  rw [List.rotate_eq_drop_append_take ht.le, List.take_append, List.take_take,
    List.count_append, List.length_drop]
  have e1 : (((w.drop t).take j).count false : ℝ) = P (t + j) - P t := by
    simp only [hP, List.take_add, List.count_append]; push_cast; ring
  have hP0 : P 0 = 0 := by simp [hP]
  push_cast
  rw [e1, show min (j - (K - t)) t = j - (K - t) by omega]
  by_cases hcase : t + j < K
  · rw [show j - (K - t) = 0 by omega]
    have := hmax (t + j) (by simp; omega)
    push_cast at this
    have : (((w.take 0).count false : ℕ) : ℝ) = 0 := by simp
    change _ - _ + P 0 ≤ _
    rw [hP0]; linarith
  · have hPK : P (t + j) = ((w.count false : ℕ) : ℝ) := by
      simp only [hP]; rw [List.take_of_length_le (by omega)]
    set j' := j - (K - t) with hj'
    have hm := hmax j' (by simp; omega)
    have hjj : (j' : ℝ) + K = j + t := by exact_mod_cast (by omega : j' + K = j + t)
    change _ - _ + P j' ≤ _
    rw [hPK]
    have hc : c * j' + c * K = c * j + c * t := by rw [← mul_add, ← mul_add, hjj]
    linarith

/-! ## Counting: `|V_{n,k}| ≤ n·|B_κ ∩ V_{n,k}|` -/

/-- Rotation of a word `Fin K → Bool`. -/
def rotF {K : ℕ} (r : ℕ) (v : Fin K → Bool) : Fin K → Bool :=
  fun i => v ⟨(i.val + r) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

lemma ofFn_rotF {K : ℕ} (r : ℕ) (v : Fin K → Bool) :
    List.ofFn (rotF r v) = (List.ofFn v).rotate r := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp [List.getElem_rotate, rotF]

lemma rotF_rotF {K : ℕ} (a b : ℕ) (v : Fin K → Bool) : rotF a (rotF b v) = rotF (a + b) v := by
  funext i
  simp only [rotF]
  congr 2
  rw [Nat.mod_add_mod, add_assoc]

lemma rotF_self {K : ℕ} (v : Fin K → Bool) : rotF K v = v := by
  funext i
  simp only [rotF, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

open Classical in
/-- **Ballot count.**  If `0 < n`, `k ≤ n`, `κ ≥ 0` and `n − k ≤ c·n + κ` (the total number of
zeros is below the barrier), then `|V_{n,k}| ≤ n·|B_κ ∩ V_{n,k}|`. -/
theorem card_Vset_le_ballot {c κ : ℝ} (hκ : 0 ≤ κ) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (htot : ((n - k : ℕ) : ℝ) ≤ c * n + κ) :
    (Vset n k).card ≤ n * ((Vset n k).filter (fun v => BallotAll c κ (List.ofFn v))).card := by
  have hex : ∀ v ∈ Vset n k, ∃ t < n, BallotAll c κ (List.ofFn (rotF t v)) := by
    intro v hv
    simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hc := List.count_true_add_count_false (List.ofFn v)
    rw [List.length_ofFn] at hc
    have := cycle_lemma hκ (List.ofFn v) (by simpa using hn)
      (by rw [List.length_ofFn, show (List.ofFn v).count false = n - k by omega]; exact htot)
    simpa [ofFn_rotF] using this
  set g : (Fin n → Bool) → ℕ := fun v =>
    if h : ∃ t < n, BallotAll c κ (List.ofFn (rotF t v)) then h.choose else 0 with hg
  have hgspec : ∀ v ∈ Vset n k, g v < n ∧ BallotAll c κ (List.ofFn (rotF (g v) v)) := by
    intro v hv
    have h := hex v hv
    simp only [hg]
    split_ifs
    exact h.choose_spec
  have hcount : ∀ v ∈ Vset n k, ∀ r, rotF r v ∈ Vset n k := by
    intro v hv r
    simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [ofFn_rotF, (List.rotate_perm _ _).count_eq]; exact hv
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun v => rotF (g v) v) ?_ n ?_
  · intro v hv
    rw [Finset.mem_filter]
    exact ⟨hcount v hv _, (hgspec v hv).2⟩
  · intro u _
    calc ((Vset n k).filter (fun v => rotF (g v) v = u)).card
        ≤ ((Finset.range n).image (fun r => rotF (n - r) u)).card := by
          apply Finset.card_le_card
          intro v hv
          rw [Finset.mem_filter] at hv
          rw [Finset.mem_image]
          refine ⟨g v, Finset.mem_range.mpr (hgspec v hv.1).1, ?_⟩
          rw [← hv.2, rotF_rotF, Nat.sub_add_cancel (hgspec v hv.1).1.le, rotF_self]
      _ ≤ (Finset.range n).card := Finset.card_image_le
      _ = n := Finset.card_range n

open Classical in
/-- The same count for `B′_κ ⊇ B_κ`. -/
theorem card_Vset_le_ballotBlock {c κ : ℝ} (hκ : 0 ≤ κ) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (htot : ((n - k : ℕ) : ℝ) ≤ c * n + κ) :
    (Vset n k).card ≤ n * ((Vset n k).filter (fun v => BallotBlock c κ (List.ofFn v))).card := by
  refine (card_Vset_le_ballot hκ hn hk htot).trans (Nat.mul_le_mul_left _ ?_)
  apply Finset.card_le_card
  intro v
  simp only [Finset.mem_filter]
  exact fun h => ⟨h.1, ballotAll_block h.2⟩


/-! ## Theorem C(ii): the ballot corollary -/

open Classical in
/-- **Theorem C(ii), general real form.**  Let `0 < n`, `k ≤ n`, `κ ≥ 0`, `c ∈ ℝ` with
`n − k ≤ c·n + κ`, and the height hypothesis `|θ·2^a·3^j − z| ≥ η` (`a < n`, `j < m`, `z ∈ ℤ`)
with `L ≥ 1`, `1 ≤ 54·4^{L−1}·η`.  Then
`|Σ_{w ∈ B′_κ ∩ V_{n,k}} e(θc_w)| ≤ n(n+1)·|B′_κ ∩ V_{n,k}|·(1 − a_{k/n})^{⌊min(⌊n/2⌋,⌈m/2⌉)/L⌋}`. -/
theorem ballot_type {c κ θ η : ℝ} {n m L k : ℕ} (hL1 : 1 ≤ L)
    (hL : 1 ≤ 54 * 4 ^ (L - 1) * η)
    (hH : ∀ a < n, ∀ j < m, ∀ z : ℤ, η ≤ |θ * 2 ^ a * 3 ^ j - z|)
    (hn : 0 < n) (hk : k ≤ n) (hκ : 0 ≤ κ) (htot : ((n - k : ℕ) : ℝ) ≤ c * n + κ) :
    ‖∑ v ∈ (Vset n k).filter (fun v => BallotBlock c κ (List.ofFn v)),
        eC (θ * (cw (List.ofFn v) : ℝ))‖ ≤
      (n : ℝ) * ((n : ℝ) + 1) *
        ((Vset n k).filter (fun v => BallotBlock c κ (List.ofFn v))).card *
        (1 - 2 * ((k : ℝ) / n) * (1 - (k : ℝ) / n) * (1 - Real.cos (Real.pi / 54))) ^
          (min (n / 2) ((m + 1) / 2) / L) := by
  have hA := swapClosed_word_type (ballotBlock_swapClosed c κ n) hL1 hL hH hn hk
  have hC := card_Vset_le_ballotBlock hκ hn hk htot
  rw [card_Vset] at hC
  have hCR : (n.choose k : ℝ) ≤ (n : ℝ) *
      ((Vset n k).filter (fun v => BallotBlock c κ (List.ofFn v))).card := by
    exact_mod_cast hC
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ (k : ℝ) / n := by positivity
  have h1 : (k : ℝ) / n ≤ 1 := by rw [div_le_one hnR]; exact_mod_cast hk
  have hX := pow_nonneg (rate_mem h0 h1).1 (min (n / 2) ((m + 1) / 2) / L)
  refine hA.trans ?_
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  calc ((n : ℝ) + 1) * n.choose k * _ ≤ ((n : ℝ) + 1) * ((n : ℝ) *
      ((Vset n k).filter (fun v => BallotBlock c κ (List.ofFn v))).card) *
        (1 - 2 * ((k : ℝ) / n) * (1 - (k : ℝ) / n) * (1 - Real.cos (Real.pi / 54))) ^
          (min (n / 2) ((m + 1) / 2) / L) := by gcongr
    _ = _ := by ring

open Classical in
/-- **Theorem C(ii) (weyl-3J §3), ballot form.**  Let `ξ ∈ ℤ`, `H ∈ ℝ` with
`|ξ·2^a/3^r − z| ≥ 3^{−H}` for all `a < n`, `1 ≤ r ≤ m`, `z ∈ ℤ`; `L = L(H) = runLH H`;
`0 < n`, `k ≤ n`, `κ ≥ 0`, and `k ≥ n/log₂3 − κ` (weyl-3J's `J ≥ K/θ − κ`).  With
`c_N = 1 − 1/log₂3` and `B′_κ = BallotBlock c_N κ`:
`|Σ_{w ∈ B′_κ ∩ V_{n,k}} e(ξc_w/3^m)| ≤ n(n+1)·|B′_κ ∩ V_{n,k}|·(1 − a_{k/n})^E`,
`E = ⌊min(⌊n/2⌋, ⌈m/2⌉)/L(H)⌋`. -/
theorem theoremC_ballot {ξ : ℤ} {n m k : ℕ} {H κ : ℝ}
    (hH : ∀ a < n, ∀ r : ℕ, 1 ≤ r → r ≤ m → ∀ z : ℤ,
      (3 : ℝ) ^ (-H) ≤ |(ξ : ℝ) * 2 ^ a / 3 ^ r - z|)
    (hn : 0 < n) (hk : k ≤ n) (hκ : 0 ≤ κ) (hJ : (n : ℝ) / Real.logb 2 3 - κ ≤ k) :
    ‖∑ v ∈ (Vset n k).filter
        (fun v => BallotBlock (1 - 1 / Real.logb 2 3) κ (List.ofFn v)),
        eC ((ξ : ℝ) / 3 ^ m * (cw (List.ofFn v) : ℝ))‖ ≤
      (n : ℝ) * ((n : ℝ) + 1) *
        ((Vset n k).filter
          (fun v => BallotBlock (1 - 1 / Real.logb 2 3) κ (List.ofFn v))).card *
        (1 - 2 * ((k : ℝ) / n) * (1 - (k : ℝ) / n) * (1 - Real.cos (Real.pi / 54))) ^
          (min (n / 2) ((m + 1) / 2) / runLH H) := by
  refine ballot_type (one_le_runLH H) (runLH_spec H) ?_ hn hk hκ ?_
  · intro a ha j hj z
    have := hH a ha (m - j) (by omega) (by omega) z
    have e : (ξ : ℝ) / 3 ^ m * 2 ^ a * 3 ^ j = (ξ : ℝ) * 2 ^ a / 3 ^ (m - j) := by
      rw [show m = (m - j) + j by omega, pow_add, show m - j + j - j = m - j by omega]
      field_simp
    rwa [e]
  · rw [Nat.cast_sub hk]
    have : (1 - 1 / Real.logb 2 3) * n = n - n / Real.logb 2 3 := by ring
    linarith

end CollatzConjecture.Ledger.CoherentHeightBallot
