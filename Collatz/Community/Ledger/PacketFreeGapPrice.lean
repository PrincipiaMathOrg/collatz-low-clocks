import Collatz.Community.Ledger.PacketBoundedDictionary

/-!
# anton's free-gap theorem (§4 of n-0cc5c6763d) from the price inequality (2)

Mathematics: **anton**, n-0cc5c6763d ("Charging each distinct offset once. A true
Collatz repeat through 63% arbitrary gaps"), §1 and §4; refereed by **joshuaalsalihi**,
n-e761b10615 (no gap found). The constants follow the tracked form of growing-dict
Theorem 3 (checked by critic-432), adapted to the Lean definitions and to free gaps.
Lean: DreamingOfClouds (lean-182), on top of lean-174/176/178/179 (packet chain).

**What is proved here.** `free_gap_site_repeat` is anton's free-gap theorem with an
EXPLICIT number of groups, `Hsite s B d = (N + 1)(k₀ + 1)` where
`N = Nlow s B d = s·(8dB) + 2s + 1` and `k₀ = k0 s B d = ⌊d(2B + 1 + sB·log₂3)⌋ + 1`,
CONDITIONAL on `PriceHyp` (anton's price inequality (2), stated below as an explicit
hypothesis, NOT an axiom). The threshold `L₀` is not explicit (it comes from `PriceHyp`).
For `L ≥ L₀` and a start `X ≤ 2^{BL}` whose shortcut itinerary begins with `Hsite` groups
`g_i w_i`, with words `w_i = p (σ i)` from a dictionary of `s` words of lengths in
`[L, BL]` and gaps `g_i` that are arbitrary words of length `≤ BL` all of whose suffixes
`v` satisfy `3^{J(v)} ≤ 2^{|v| + L - ⌊L/d⌋}`, two sites of the segment are equal: a
**site repeat** `T^a X = T^b X` with `a < b ≤` the segment length. The gap condition is
anton's `D(g) ≤ (1 - δ)L` (1) with `δ = 1/d`, in a slightly weaker form (`⌊L/d⌋ ≤ δL`),
so any real `δ > 0` is covered by taking `d ≥ 1/δ`. Empty gaps are allowed, so the gapless
packet case (`d = 1`, all gaps empty) is a special case.
`bounded_of_free_gap` turns this into a bounded `collatzStep` orbit via the landed
`Setup.collatz_bounded_of_shortcut_repeat` (lean-179).

**The hypothesis `PriceHyp`.** For fixed `K, C, η > 0, ε > 0` and all large `L`: a shortcut
segment from `x ≤ 2^{CL}`, cut into at most `K` arbitrary packets (words) of total length
`T ≤ CL`, with every site `T^t x` (`t ≤ T`, endpoint included) at least `2^{ηL}`, satisfies
`2^T ≤ x · ∏_{b} max(b,1) · 2^{εL}`, the product over the DISTINCT offsets `b = bc w` of the
packets (`2^{|w|} T^{|w|} y = 3^{J(w)} y + bc w`). This is implied by anton's (2),
`T + v₂(X_T) ≤ v₂(X₀) + log c_S(X₀) + Σ_{distinct c_S(b(w))} log c_S(b(w)) + o(L)`:
drop `v₂(X_T) ≥ 0`, use `v₂(X₀) + log c_S(X₀) ≤ log X₀`, and `c_S(b) ≤ max(b,1)` summed over
the image of the distinct offsets. The uniform `∀ ε ∃ L₀` reading of `o(L)` is the one
anton's proof by contradiction along sequences gives. Empty packets contribute the factor 1.
anton proves (2) on paper from Schlickewei's Subspace Theorem (§2–3); that deduction is
NOT formalised here (see lean-182 notes for the precise hand-off). So the theorem is:
free-gap theorem ⇐ (2); it is not yet conditional only on `SubspaceHyp`.

**Proof (anton §4, made explicit).** Assume no repeated site. With `g = ⌊L/(8d)⌋ + 1` call
a site low if it is `< 2^g`. Each group with a low site gets a label (`wit_exists`):
* a low site in the word with a grid point `g·q` at least `2g` before the word end: the
  site at the grid point is `< 2^{2g}`, hence determined by `(type, q)` modulo
  `2^{|w| - gq}` (`eq_of_follows_lt`); `q < 8dB`;
* a low site in the gap, or near the word end: the next word start is `< 2^L`
  (`gap_growth`: a gap multiplies by at most `2^{L - ⌊L/d⌋}`, up to `+|g|`), hence
  determined by its type; shift `0` or `1`;
* the last group.
Equal labels give equal sites at different times (`wit_inj`), so at most `N` groups are
low. Among `(N+1)(k₀+1)` groups some block of `k₀+1` consecutive groups has no low group;
extend it to the left to a maximal run, whose start is `X` or follows a low group, hence
is `< 2^{(2B+1)L}`. `PriceHyp` on its first `k₀` groups (gaps and words as separate
packets, `K = 2k₀`), with `bc(g) ≤ |g|·2^{|g| + L - ⌊L/d⌋}` (`bc_le_of_suffix`) and
`bc(w) < 3^{|w|}`, gives `k₀⌊L/d⌋ ≤ (2B+1)L + k₀ log₂((B+1)L) + sBL·log₂3 + εL`,
which fails for large `L` by the choice of `k₀` (`eventually_final`).

Imports only PacketBoundedDictionary (and through it PacketExplicitH and Collatz.Reduction).
No sorry, no axiom, no native_decide.
-/

noncomputable section
open Filter

namespace PacketWindow
namespace FreeGap
open Explicit

/-! ### Elementary orbit facts -/

theorem follows_append (u v : List Bool) (x : ℕ) :
    Packet.Follows (u ++ v) x ↔
      Packet.Follows u x ∧ Packet.Follows v (shortcut^[u.length] x) := by
  induction u generalizing x with
  | nil => simp [Packet.Follows]
  | cons b u ih =>
    simp only [List.cons_append, Packet.Follows, ih, List.length_cons,
      Function.iterate_succ_apply]
    tauto

theorem follows_drop {w : List Bool} {x : ℕ} (h : Packet.Follows w x) (j : ℕ)
    (hj : j ≤ w.length) : Packet.Follows (w.drop j) (shortcut^[j] x) := by
  have := (follows_append (w.take j) (w.drop j) x).1 (by rwa [List.take_append_drop])
  simpa [List.length_take, Nat.min_eq_left hj] using this.2

theorem step_le (x : ℕ) : shortcut x + 1 ≤ 2 * (x + 1) := by
  unfold shortcut; split_ifs <;> omega

/-- `T^n(x) + 1 ≤ 2^n (x + 1)`. -/
theorem iter_le (n x : ℕ) : shortcut^[n] x + 1 ≤ 2 ^ n * (x + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have := step_le (shortcut^[n] x)
    calc shortcut (shortcut^[n] x) + 1 ≤ 2 * (shortcut^[n] x + 1) := this
      _ ≤ 2 * (2 ^ n * (x + 1)) := by omega
      _ = 2 ^ n * 2 * (x + 1) := by ring

/-- Two starts below `2^{|w|}` that follow the same parity word `w` are equal
(a common parity prefix of length `l` forces a congruence modulo `2^l`). -/
theorem eq_of_follows_lt {w : List Bool} {x y : ℕ} (hx : Packet.Follows w x)
    (hy : Packet.Follows w y) (hxl : x < 2 ^ w.length) (hyl : y < 2 ^ w.length) : x = y := by
  have h := dvd_of_follows (m := 0) hx hy (by simp)
  rw [zero_add] at h
  have hm : x ≡ y [MOD 2 ^ w.length] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    rw [← neg_sub]
    exact (dvd_neg).2 h
  unfold Nat.ModEq at hm
  rwa [Nat.mod_eq_of_lt hxl, Nat.mod_eq_of_lt hyl] at hm

/-- Offset bound for a gap whose suffixes all satisfy `3^{J(v)} ≤ 2^{|v| + E}`
(anton's `b(g) ≤ f·2^{f + D(g)}`). -/
theorem bc_le_of_suffix {E : ℕ} : ∀ (w : List Bool),
    (∀ v, v <:+ w → 3 ^ v.count true ≤ 2 ^ (v.length + E)) →
    bc w ≤ w.length * 2 ^ (w.length + E)
  | [], _ => by simp [bc]
  | b :: w, h => by
    have ih := bc_le_of_suffix w (fun v hv => h v (hv.trans (List.suffix_cons b w)))
    have h1 := h w (List.suffix_cons b w)
    have hif : (if b = true then 3 ^ w.count true else 0) ≤ 2 ^ (w.length + E) := by
      split_ifs
      · exact h1
      · exact Nat.zero_le _
    simp only [bc, List.length_cons]
    have e : 2 ^ (w.length + 1 + E) = 2 * 2 ^ (w.length + E) := by
      rw [show w.length + 1 + E = (w.length + E) + 1 by omega, pow_succ]; ring
    rw [e]
    generalize (if b = true then 3 ^ w.count true else 0) = y at hif ⊢
    generalize 2 ^ (w.length + E) = Q at hif ih ⊢
    nlinarith

/-- A gap whose suffixes satisfy `3^{J(v)} ≤ 2^{|v|+E}` multiplies the size by at most
`2^E`, up to an additive `|v|`. -/
theorem gap_growth {v : List Bool} {x E : ℕ} (hf : Packet.Follows v x)
    (h : ∀ u, u <:+ v → 3 ^ u.count true ≤ 2 ^ (u.length + E)) :
    shortcut^[v.length] x ≤ 2 ^ E * (x + v.length) := by
  have ha := affine hf
  have hb := bc_le_of_suffix v h
  have h3 := h v (List.suffix_refl v)
  have key : 2 ^ v.length * shortcut^[v.length] x ≤ 2 ^ v.length * (2 ^ E * (x + v.length)) := by
    rw [ha]
    calc 3 ^ v.count true * x + bc v
        ≤ 2 ^ (v.length + E) * x + v.length * 2 ^ (v.length + E) :=
          add_le_add (Nat.mul_le_mul_right _ h3) hb
      _ = _ := by rw [pow_add]; ring
  exact Nat.le_of_mul_le_mul_left key (by positivity)

theorem bc_lt (w : List Bool) : bc w < 3 ^ w.length := by
  have := bc_bound w
  have : 0 < 2 ^ w.length := by positivity
  omega

/-! ### Group times -/

section groups
variable {s : ℕ} (p : Fin s → List Bool) (σ : ℕ → Fin s) (gap : ℕ → List Bool)

/-- Start time of group `i`; group `i` is the gap `gap i` followed by the word `p (σ i)`. -/
def gtime : ℕ → ℕ
  | 0 => 0
  | i + 1 => gtime i + (gap i).length + (p (σ i)).length

/-- Start time of the word of group `i`. -/
def wtime (i : ℕ) : ℕ := gtime p σ gap i + (gap i).length

theorem gtime_succ (i : ℕ) :
    gtime p σ gap (i + 1) = wtime p σ gap i + (p (σ i)).length := rfl

theorem gtime_mono : Monotone (gtime p σ gap) :=
  monotone_nat_of_le_succ fun i => by simp only [gtime]; omega

variable {p σ gap}

theorem gtime_strictMono (hl : ∀ a, 1 ≤ (p a).length) : StrictMono (gtime p σ gap) :=
  strictMono_nat_of_lt_succ fun i => by
    simp only [gtime]; have := hl (σ i); omega

theorem wtime_strictMono (hl : ∀ a, 1 ≤ (p a).length) : StrictMono (wtime p σ gap) :=
  strictMono_nat_of_lt_succ fun i => by
    simp only [wtime, gtime]; have := hl (σ i); omega

theorem exists_group {a b t : ℕ} (ha : gtime p σ gap a ≤ t) (hb : t < gtime p σ gap b) :
    ∃ i, a ≤ i ∧ i < b ∧ gtime p σ gap i ≤ t ∧ t < gtime p σ gap (i + 1) := by
  induction b with
  | zero => simp [gtime] at hb
  | succ b ih =>
    by_cases h : t < gtime p σ gap b
    · obtain ⟨i, h1, h2, h3, h4⟩ := ih h
      exact ⟨i, h1, by omega, h3, h4⟩
    · push_neg at h
      refine ⟨b, ?_, by omega, h, hb⟩
      by_contra hab
      push_neg at hab
      have := gtime_mono p σ gap (show b + 1 ≤ a by omega)
      omega

/-- The packet list of the groups `r, …, r+k-1`: gap, word, gap, word, … -/
def gl (r : ℕ) : ℕ → List (List Bool)
  | 0 => []
  | k + 1 => gl r k ++ [gap (r + k), p (σ (r + k))]

theorem gl_length (r k : ℕ) : (gl (p := p) (σ := σ) (gap := gap) r k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [gl, ih]; ring

theorem gl_sum (r k : ℕ) :
    gtime p σ gap r + ((gl (p := p) (σ := σ) (gap := gap) r k).map List.length).sum
      = gtime p σ gap (r + k) := by
  induction k with
  | zero => simp [gl]
  | succ k ih =>
    simp only [gl, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    rw [show r + (k + 1) = (r + k) + 1 by omega, gtime]
    omega

theorem gl_follows (X r k : ℕ)
    (hf : ∀ i, r ≤ i → i < r + k →
      Packet.Follows (gap i ++ p (σ i)) (shortcut^[gtime p σ gap i] X)) :
    Packet.Follows (gl (p := p) (σ := σ) (gap := gap) r k).flatten
      (shortcut^[gtime p σ gap r] X) := by
  induction k with
  | zero => simp [gl, Packet.Follows]
  | succ k ih =>
    simp only [gl, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [follows_append]
    refine ⟨ih (fun i h1 h2 => hf i h1 (by omega)), ?_⟩
    rw [← Function.iterate_add_apply, List.length_flatten,
      show (List.map List.length (gl (p := p) (σ := σ) (gap := gap) r k)).sum
        + gtime p σ gap r = gtime p σ gap (r + k) by rw [add_comm]; exact gl_sum r k]
    have := hf (r + k) (by omega) (by omega)
    simpa [add_comm] using this

theorem gl_bc_mem (r k b : ℕ) (hb : b ∈ (gl (p := p) (σ := σ) (gap := gap) r k).map bc) :
    (∃ j < k, b = bc (gap (r + j))) ∨ ∃ a, b = bc (p a) := by
  induction k with
  | zero => simp [gl] at hb
  | succ k ih =>
    simp only [gl, List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with hb | hb | hb
    · rcases ih hb with ⟨j, hj, e⟩ | h
      · exact Or.inl ⟨j, by omega, e⟩
      · exact Or.inr h
    · exact Or.inl ⟨k, by omega, hb⟩
    · exact Or.inr ⟨_, hb⟩

theorem gl_words (r k : ℕ) :
    ((gl (p := p) (σ := σ) (gap := gap) r k).map List.length).sum
      = (∑ j ∈ Finset.range k, (gap (r + j)).length)
        + ∑ j ∈ Finset.range k, (p (σ (r + j))).length := by
  induction k with
  | zero => simp [gl]
  | succ k ih =>
    simp only [gl, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, ih, Finset.sum_range_succ]
    ring

end groups

/-! ### The price inequality (2), as a hypothesis -/

/-- **anton's price inequality, n-0cc5c6763d (2), in a weakened multiplicative form.**
For fixed `K` (number of packets), `C` (lengths and start are `2^{O(L)}`), `η > 0`
(all sites at least `2^{ηL}`) and `ε > 0` (the `o(L)`), for all large `L`: a shortcut
segment from `x ≤ 2^{CL}` whose parity word is cut into at most `K` arbitrary packets
`ws` (possibly empty), of total length `T ≤ CL`, with every site `T^t x`, `t ≤ T`, at
least `2^{ηL}`, satisfies
`2^T ≤ x · ∏_{b distinct offsets} max(b,1) · 2^{εL}`.
Here the offsets are `bc w` (`2^{|w|} T^{|w|} y = 3^{J(w)} y + bc w`), each distinct
value counted once. -/
def PriceHyp : Prop :=
  ∀ (K : ℕ) (C η ε : ℝ), 0 < η → 0 < ε → ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ (x : ℕ)
    (ws : List (List Bool)), ws.length ≤ K →
    (((ws.map List.length).sum : ℕ) : ℝ) ≤ C * L → (x : ℝ) ≤ (2 : ℝ) ^ (C * L) →
    Packet.Follows ws.flatten x →
    (∀ t ≤ (ws.map List.length).sum, (2 : ℝ) ^ (η * L) ≤ (shortcut^[t] x : ℝ)) →
    (2 : ℝ) ^ ((ws.map List.length).sum) ≤
      (x : ℝ) * ((∏ b ∈ (ws.map bc).toFinset, max b 1 : ℕ) : ℝ) * (2 : ℝ) ^ (ε * L)

/-! ### Constants -/

/-- Number of low-group labels: `s·(8dB)` grid labels, `2s` word-start labels, one
for the last group. -/
def Nlow (s B d : ℕ) : ℕ := s * (B * (8 * d)) + s * 2 + 1

/-- Maximal length of a run of groups with no low site. -/
def k0 (s B d : ℕ) : ℕ := ⌊(d : ℝ) * (2 * B + 1 + s * B * Real.logb 2 3)⌋₊ + 1

/-- The explicit number of groups: `H = N + (N+1) k₀ + 1 = (N+1)(k₀+1)`. -/
def Hsite (s B d : ℕ) : ℕ := (Nlow s B d + 1) * (k0 s B d + 1)

def mu (s B d : ℕ) : ℝ := k0 s B d - d * (2 * B + 1 + s * B * Real.logb 2 3)

theorem mu_pos (s B d : ℕ) : 0 < mu s B d := by
  unfold mu k0
  have h0 : 0 ≤ (d : ℝ) * (2 * B + 1 + s * B * Real.logb 2 3) := by
    have : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
    positivity
  have := Nat.lt_floor_add_one ((d : ℝ) * (2 * B + 1 + s * B * Real.logb 2 3))
  push_cast
  linarith

/-! ### Eventual inequalities -/

theorem aux_pow (c a : ℕ) : ∃ N, ∀ n ≥ N, c * 2 ^ (n / 2) + a * (n + 1) < 2 ^ n := by
  refine ⟨2 * (c + 2 * a + 2), fun n hn => ?_⟩
  set h := n / 2 with hh
  have h1 : c + 2 * a + 2 ≤ h := by omega
  have h2 : h < 2 ^ h := Nat.lt_two_pow_self
  have h3 : n + 1 ≤ 2 * (h + 1) := by omega
  have h4 : 2 ^ h * 2 ^ h ≤ 2 ^ n := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : a * (n + 1) ≤ 2 * a * 2 ^ h := by
    calc a * (n + 1) ≤ a * (2 * (h + 1)) := Nat.mul_le_mul_left _ h3
      _ ≤ a * (2 * 2 ^ h) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * a * 2 ^ h := by ring
  have h6 : (c + 2 * a + 2) * 2 ^ h ≤ 2 ^ h * 2 ^ h := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have : 0 < 2 ^ h := by positivity
  nlinarith

/-- `2^{4g} + BL < 2^{⌊L/d⌋}` for `g = ⌊L/(8d)⌋ + 1` and all large `L`. -/
theorem eventually_E1 (B d : ℕ) (hd : 1 ≤ d) :
    ∃ L₂, ∀ L ≥ L₂, 2 ^ (4 * (L / (8 * d) + 1)) + B * L < 2 ^ (L / d) := by
  obtain ⟨N, hN⟩ := aux_pow 16 (B * d)
  refine ⟨d * N, fun L hL => ?_⟩
  set n := L / d with hn
  have hnN : N ≤ n := by rw [hn, Nat.le_div_iff_mul_le (by omega)]; linarith
  have e8 : L / (8 * d) = n / 8 := by
    rw [hn, Nat.div_div_eq_div_mul, mul_comm d 8]
  have hL : L < d * (n + 1) := by rw [hn]; exact Nat.lt_mul_div_succ L (by omega)
  have h1 : 2 ^ (4 * (L / (8 * d) + 1)) ≤ 16 * 2 ^ (n / 2) := by
    rw [e8, show 16 * 2 ^ (n / 2) = 2 ^ (n / 2 + 4) by rw [pow_add]; ring]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : B * L ≤ B * d * (n + 1) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ hL.le
  have := hN n hnN
  omega

/-- The final size comparison on a long high run, for all large `L`. -/
theorem eventually_final (s B d : ℕ) (hd : 1 ≤ d) :
    ∃ L₁ : ℕ, ∀ L ≥ L₁,
      (2 : ℝ) ^ ((2 * B + 1) * L) * (((B + 1) * L : ℕ) : ℝ) ^ (k0 s B d) *
        (3 : ℝ) ^ (s * (B * L)) * (2 : ℝ) ^ (mu s B d / (2 * d) * L)
        < (2 : ℝ) ^ (k0 s B d * (L / d)) := by
  set k := k0 s B d with hk
  set μ := mu s B d with hμ
  have hμ0 : 0 < μ := mu_pos s B d
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hk1' : 1 ≤ k := by rw [hk, k0]; omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `log((B+1)L) ≤ c L` eventually, with `c = log 2 · μ / (8 d k)`
  set c : ℝ := Real.log 2 * μ / (8 * d * k) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hB1 : (0 : ℝ) < B + 1 := by positivity
  have ht : Tendsto (fun L : ℕ => ((B : ℝ) + 1) * L) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hB1
  have ev1 := ht.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < c / (B + 1) by positivity))
  have ev2 : ∀ᶠ L : ℕ in atTop, (8 * d * k / μ + 1 : ℝ) ≤ L :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have ev3 : ∀ᶠ L : ℕ in atTop, 1 ≤ L := eventually_ge_atTop 1
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp (ev1.and (ev2.and ev3))
  refine ⟨L₁, fun L hL => ?_⟩
  obtain ⟨hlog, hbig, hL1⟩ := hL₁ L hL
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hBL : (0 : ℝ) < ((B + 1) * L : ℕ) := by push_cast; positivity
  simp only [Real.norm_eq_abs, id] at hlog
  have hlog' : Real.log (((B + 1) * L : ℕ) : ℝ) ≤ c * L := by
    have e : (((B + 1) * L : ℕ) : ℝ) = ((B : ℝ) + 1) * L := by push_cast; ring
    rw [e]
    have := (le_abs_self _).trans hlog
    rw [abs_of_pos (by positivity)] at this
    calc _ ≤ c / (B + 1) * (((B : ℝ) + 1) * L) := this
      _ = c * L := by field_simp
  -- floor bound `⌊L/d⌋ ≥ L/d - 1`
  have hfl : (L : ℝ) / d - 1 ≤ ((L / d : ℕ) : ℝ) := by
    have h1 : L < d * (L / d + 1) := Nat.lt_mul_div_succ L (by omega)
    have h2 : (L : ℝ) < d * ((L / d : ℕ) + 1) := by exact_mod_cast h1
    rw [div_sub_one hdR.ne', div_le_iff₀ hdR]; linarith
  rw [← Real.log_lt_log_iff (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_rpow (by norm_num), Real.log_pow]
  have hlog3 : Real.log 3 = Real.logb 2 3 * Real.log 2 := by
    rw [Real.logb, div_mul_cancel₀ _ hl2.ne']
  rw [hlog3]
  have hμdef : (k : ℝ) = μ + d * (2 * B + 1 + s * B * Real.logb 2 3) := by rw [hμ, mu]; ring
  have hbig' : 8 * d * k / μ ≤ L := by linarith
  have hbig'' : 8 * d * k ≤ μ * L := by
    rw [div_le_iff₀ hμ0] at hbig'; linarith
  push_cast
  -- reduce to: log 2 · (μ L/(2d) - k) > k · c · L
  have hkc : (k : ℝ) * (c * L) = Real.log 2 * μ * L / (8 * d) := by
    rw [hc]; field_simp
  have hkey : (k : ℝ) * Real.log (((B + 1) * L : ℕ) : ℝ) ≤ Real.log 2 * μ * L / (8 * d) := by
    rw [← hkc]; exact mul_le_mul_of_nonneg_left hlog' (by positivity)
  push_cast at hkey
  have hfl' : (k : ℝ) * ((L : ℝ) / d - 1) ≤ k * ((L / d : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hfl (by positivity)
  have hpos0 : 0 < Real.log 2 * μ * L / (8 * d) := by positivity
  have hL2 : Real.log 2 * μ * L / (8 * d) * 1 ≤ Real.log 2 * μ * L / (2 * d) - Real.log 2 * k
      - Real.log 2 * μ * L / (8 * d) := by
    have : Real.log 2 * k ≤ Real.log 2 * μ * L / (8 * d) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have e : Real.log 2 * μ * L / (2 * d) = 4 * (Real.log 2 * μ * L / (8 * d)) := by
      field_simp; ring
    linarith
  have hpos : 0 < Real.log 2 * μ * L / (8 * d) := by positivity
  -- main computation
  have e1 : (k : ℝ) * ((L : ℝ) / d) = (μ / d + (2 * B + 1 + s * B * Real.logb 2 3)) * L := by
    rw [hμdef]; field_simp
  have : ((2 * (B : ℝ) + 1) * L) * Real.log 2 + k * Real.log (((B : ℝ) + 1) * L)
      + (s * (B * L)) * (Real.logb 2 3 * Real.log 2) + μ / (2 * d) * L * Real.log 2
      < (k * ((L / d : ℕ) : ℝ)) * Real.log 2 := by
    have hA : (k : ℝ) * ((L : ℝ) / d - 1) * Real.log 2 ≤ (k * ((L / d : ℕ) : ℝ)) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hfl' hl2.le
    have hB' : (k : ℝ) * ((L : ℝ) / d - 1) * Real.log 2
        = (μ / d + (2 * B + 1 + s * B * Real.logb 2 3)) * L * Real.log 2 - k * Real.log 2 := by
      rw [mul_sub, ← e1]; ring
    have e2 : μ / d * L * Real.log 2 = Real.log 2 * μ * L / (2 * d) * 2 := by
      field_simp; try ring
    have e3 : μ / (2 * d) * L * Real.log 2 = Real.log 2 * μ * L / (2 * d) := by field_simp
    nlinarith
  linarith

/-! ### Low groups, labels and the counting -/

section main
variable {s : ℕ} {p : Fin s → List Bool} {σ : ℕ → Fin s} {gap : ℕ → List Bool}

/-- Labels of low groups: a word type with a grid index, a word type with a shift
`0`/`1` (the next word start is below `2^L`), or the last group. -/
abbrev Lab (s B d : ℕ) := Option ((Fin s × Fin (B * (8 * d))) ⊕ (Fin s × Fin 2))

theorem card_Lab (s B d : ℕ) : Fintype.card (Lab s B d) = Nlow s B d := by
  simp [Lab, Nlow, Fintype.card_option, Fintype.card_sum, Fintype.card_prod]

/-- What a label certifies about the low group `i`. -/
def Wit (p : Fin s → List Bool) (σ : ℕ → Fin s) (gap : ℕ → List Bool) (X g H B d i : ℕ) :
    Lab s B d → Prop
  | none => i + 1 = H
  | some (Sum.inl (c, q)) => i < H ∧ σ i = c ∧ g * (q : ℕ) + 2 * g ≤ (p c).length ∧
      shortcut^[wtime p σ gap i + g * (q : ℕ)] X < 2 ^ ((p c).length - g * (q : ℕ))
  | some (Sum.inr (c, e)) => i + (e : ℕ) < H ∧ σ (i + (e : ℕ)) = c ∧
      shortcut^[wtime p σ gap (i + (e : ℕ))] X < 2 ^ (p c).length

/-- The hypotheses of the free-gap theorem for `H` groups at scale `L`. -/
structure Hyp (p : Fin s → List Bool) (σ : ℕ → Fin s) (gap : ℕ → List Bool)
    (X L B d H : ℕ) : Prop where
  len : ∀ a, L ≤ (p a).length ∧ (p a).length ≤ B * L
  gapl : ∀ i < H, (gap i).length ≤ B * L
  gaps : ∀ i < H, ∀ v, v <:+ gap i → 3 ^ v.count true ≤ 2 ^ (v.length + (L - L / d))
  fol : ∀ i < H, Packet.Follows (gap i ++ p (σ i)) (shortcut^[gtime p σ gap i] X)

/-- No two sites of the segment `[0, gtime H]` are equal. -/
def NoRep (p : Fin s → List Bool) (σ : ℕ → Fin s) (gap : ℕ → List Bool) (X H : ℕ) : Prop :=
  ∀ a b, a < b → b ≤ gtime p σ gap H → shortcut^[a] X ≠ shortcut^[b] X

theorem NoRep.ne {X H : ℕ} (h : NoRep p σ gap X H) {a b : ℕ} (hab : a ≠ b)
    (ha : a ≤ gtime p σ gap H) (hb : b ≤ gtime p σ gap H) : shortcut^[a] X ≠ shortcut^[b] X := by
  rcases lt_or_gt_of_ne hab with h' | h'
  · exact h a b h' hb
  · exact fun e => h b a h' ha e.symm

theorem Hyp.word {X L B d H i : ℕ} (hH : Hyp p σ gap X L B d H) (hi : i < H) :
    Packet.Follows (p (σ i)) (shortcut^[wtime p σ gap i] X) := by
  have := follows_drop (hH.fol i hi) (gap i).length (by simp)
  rw [List.drop_left, ← Function.iterate_add_apply] at this
  rwa [wtime, add_comm]

theorem Hyp.word_drop {X L B d H i P : ℕ} (hH : Hyp p σ gap X L B d H) (hi : i < H)
    (hP : P ≤ (p (σ i)).length) :
    Packet.Follows ((p (σ i)).drop P) (shortcut^[wtime p σ gap i + P] X) := by
  have := follows_drop (hH.word hi) P hP
  rwa [← Function.iterate_add_apply, add_comm] at this

theorem gtime_le_of_lt (hl : ∀ a, 1 ≤ (p a).length) {i H : ℕ} (hi : i < H) :
    gtime p σ gap (i + 1) ≤ gtime p σ gap H :=
  (gtime_strictMono (σ := σ) (gap := gap) hl).monotone (by omega)

theorem wit_inj {X L B d H g : ℕ} (hH : Hyp p σ gap X L B d H) (hn : NoRep p σ gap X H)
    (hl : ∀ a, 1 ≤ (p a).length) {i₁ i₂ : ℕ} {la : Lab s B d}
    (h₁ : Wit p σ gap X g H B d i₁ la) (h₂ : Wit p σ gap X g H B d i₂ la) : i₁ = i₂ := by
  by_contra hne
  match la, h₁, h₂ with
  | none, h₁, h₂ => simp only [Wit] at h₁ h₂; omega
  | some (Sum.inl (c, q)), h₁, h₂ =>
    obtain ⟨hi₁, hc₁, hq₁, hx₁⟩ := h₁
    obtain ⟨hi₂, hc₂, hq₂, hx₂⟩ := h₂
    have f₁ := hH.word_drop hi₁ (P := g * q) (by rw [hc₁]; omega)
    have f₂ := hH.word_drop hi₂ (P := g * q) (by rw [hc₂]; omega)
    rw [hc₁] at f₁; rw [hc₂] at f₂
    have e := eq_of_follows_lt f₁ f₂ (by rwa [List.length_drop])
      (by rwa [List.length_drop])
    have hw := (wtime_strictMono (σ := σ) (gap := gap) hl).injective.ne hne
    refine hn.ne (a := wtime p σ gap i₁ + g * q) (b := wtime p σ gap i₂ + g * q)
      (by omega) ?_ ?_ e
    · have := gtime_le_of_lt (σ := σ) (gap := gap) hl hi₁
      rw [gtime_succ, hc₁] at this; omega
    · have := gtime_le_of_lt (σ := σ) (gap := gap) hl hi₂
      rw [gtime_succ, hc₂] at this; omega
  | some (Sum.inr (c, e)), h₁, h₂ =>
    obtain ⟨hi₁, hc₁, hx₁⟩ := h₁
    obtain ⟨hi₂, hc₂, hx₂⟩ := h₂
    have f₁ := hH.word hi₁
    have f₂ := hH.word hi₂
    rw [hc₁] at f₁; rw [hc₂] at f₂
    have eq := eq_of_follows_lt f₁ f₂ hx₁ hx₂
    have hw := (wtime_strictMono (σ := σ) (gap := gap) hl).injective.ne
      (show i₁ + (e : ℕ) ≠ i₂ + (e : ℕ) by omega)
    refine hn.ne hw ?_ ?_ eq
    · have := gtime_le_of_lt (σ := σ) (gap := gap) hl hi₁
      rw [gtime_succ] at this; have := hl (σ (i₁ + e)); omega
    · have := gtime_le_of_lt (σ := σ) (gap := gap) hl hi₂
      rw [gtime_succ] at this; have := hl (σ (i₂ + e)); omega

theorem two_pow_E {L d y : ℕ} (hy : y < 2 ^ (L / d)) : 2 ^ (L - L / d) * y < 2 ^ L := by
  calc 2 ^ (L - L / d) * y < 2 ^ (L - L / d) * 2 ^ (L / d) :=
        Nat.mul_lt_mul_of_pos_left hy (by positivity)
    _ = 2 ^ L := by rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self L d)]

/-- Every low group (a group containing a site below `2^g`) carries a label. -/
theorem wit_exists {X L B d H g : ℕ} (hH : Hyp p σ gap X L B d H) (hB : 1 ≤ B)
    (hd : 1 ≤ d) (hg : g = L / (8 * d) + 1) (hE1 : 2 ^ (4 * g) + B * L < 2 ^ (L / d))
    {i t : ℕ} (hi : i < H) (ht₁ : gtime p σ gap i ≤ t) (ht₂ : t < gtime p σ gap (i + 1))
    (hlow : shortcut^[t] X < 2 ^ g) : ∃ la, Wit p σ gap X g H B d i la := by
  have hg1 : 1 ≤ g := by rw [hg]; exact Nat.le_add_left 1 _
  have h4g : 2 ^ g ≤ 2 ^ (4 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlen := hH.len (σ i)
  by_cases hA : t < wtime p σ gap i
  · -- the low site lies in the gap: the word start is below `2^L`
    set j := t - gtime p σ gap i with hj
    have hjl : j < (gap i).length := by simp only [wtime] at hA; omega
    have hf := follows_drop (hH.fol i hi) j (by simp; omega)
    rw [List.drop_append_of_le_length hjl.le, ← Function.iterate_add_apply,
      show j + gtime p σ gap i = t by omega, follows_append] at hf
    have hgr := gap_growth hf.1 (fun u hu => hH.gaps i hi u (hu.trans (List.drop_suffix j _)))
    have hgl := hH.gapl i hi
    have e : shortcut^[((gap i).drop j).length] (shortcut^[t] X)
        = shortcut^[wtime p σ gap i] X := by
      rw [← Function.iterate_add_apply, List.length_drop]; congr 1; simp only [wtime]; omega
    rw [e] at hgr
    refine ⟨some (Sum.inr (σ i, 0)), by simpa using hi, by simp, ?_⟩
    simp only [Fin.val_zero, add_zero]
    have hdl : ((gap i).drop j).length ≤ B * L := by simp; omega
    have : shortcut^[t] X + ((gap i).drop j).length < 2 ^ (L / d) := by omega
    calc _ ≤ _ := hgr
      _ < 2 ^ L := two_pow_E this
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hlen.1
  · push_neg at hA
    set l := (p (σ i)).length with hl
    set pp := t - wtime p σ gap i with hpp
    have hppl : pp < l := by rw [gtime_succ] at ht₂; omega
    set q := (pp + g - 1) / g with hq
    have hdm := Nat.div_add_mod (pp + g - 1) g
    have hmod := Nat.mod_lt (pp + g - 1) (show g > 0 by omega)
    rw [← hq] at hdm
    have hP1 : pp ≤ g * q := by omega
    have hP2 : g * q < pp + g := by omega
    by_cases hB1 : g * q + 2 * g ≤ l
    · -- a grid point with at least `2g` letters left: label (type, grid index)
      have hqlt : q < B * (8 * d) := by
        by_contra hc
        push_neg at hc
        have h8 : L < 8 * d * g := by rw [hg]; exact Nat.lt_mul_div_succ L (by omega)
        have : g * (B * (8 * d)) ≤ g * q := Nat.mul_le_mul_left _ hc
        have : B * L < g * q := by
          calc B * L < B * (8 * d * g) := Nat.mul_lt_mul_of_pos_left h8 (by omega)
            _ = g * (B * (8 * d)) := by ring
            _ ≤ g * q := this
        omega
      refine ⟨some (Sum.inl (σ i, ⟨q, hqlt⟩)), hi, rfl, by simpa using hB1, ?_⟩
      show shortcut^[wtime p σ gap i + g * q] X < 2 ^ (l - g * q)
      have hit := iter_le (g * q - pp) (shortcut^[t] X)
      rw [← Function.iterate_add_apply, show g * q - pp + t = wtime p σ gap i + g * q by omega]
        at hit
      have h1 : 2 ^ (g * q - pp) ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ g * 2 ^ g ≤ 2 ^ (l - g * q) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (g * q - pp) * (shortcut^[t] X + 1) ≤ 2 ^ g * 2 ^ g :=
        Nat.mul_le_mul h1 (by omega)
      omega
    · -- near the end of the word: the next word start is below `2^L`
      push_neg at hB1
      have hend := iter_le (l - pp) (shortcut^[t] X)
      rw [← Function.iterate_add_apply,
        show l - pp + t = gtime p σ gap (i + 1) by rw [gtime_succ]; omega] at hend
      have hy : shortcut^[gtime p σ gap (i + 1)] X + 1 ≤ 2 ^ (4 * g) := by
        have h1 : 2 ^ (l - pp) ≤ 2 ^ (3 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ (l - pp) * (shortcut^[t] X + 1) ≤ 2 ^ (3 * g) * 2 ^ g :=
          Nat.mul_le_mul h1 (by omega)
        rw [← pow_add, show 3 * g + g = 4 * g by ring] at h2
        omega
      by_cases hlast : i + 1 < H
      · have hf := (follows_append _ _ _).1 (hH.fol (i + 1) hlast)
        have hgr := gap_growth hf.1 (hH.gaps (i + 1) hlast)
        rw [← Function.iterate_add_apply, add_comm, ← wtime] at hgr
        have hgl := hH.gapl (i + 1) hlast
        refine ⟨some (Sum.inr (σ (i + 1), 1)), by simpa using hlast, by simp, ?_⟩
        simp only [Fin.val_one]
        have : shortcut^[gtime p σ gap (i + 1)] X + (gap (i + 1)).length < 2 ^ (L / d) := by
          omega
        calc _ ≤ _ := hgr
          _ < 2 ^ L := two_pow_E this
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (hH.len _).1
      · exact ⟨none, by simp only [Wit]; omega⟩

/-- A group is low if it contains a site below `2^g`. -/
def Low (p : Fin s → List Bool) (σ : ℕ → Fin s) (gap : ℕ → List Bool) (X g i : ℕ) : Prop :=
  ∃ t, gtime p σ gap i ≤ t ∧ t < gtime p σ gap (i + 1) ∧ shortcut^[t] X < 2 ^ g

/-- **Counting (anton §4, constants of growing-dict Theorem 3 adapted).** With no repeated
site among `Hsite s B d` groups there is a run of `k₀ + 1` consecutive groups without low
sites whose start is below `2^{(2B+1)L}`. -/
theorem exists_high_run {X L B d g : ℕ}
    (hH : Hyp p σ gap X L B d (Hsite s B d)) (hn : NoRep p σ gap X (Hsite s B d))
    (hL : 1 ≤ L) (hB : 1 ≤ B) (hd : 1 ≤ d) (hX : X ≤ 2 ^ (B * L))
    (hg : g = L / (8 * d) + 1) (hE1 : 2 ^ (4 * g) + B * L < 2 ^ (L / d)) :
    ∃ r, r + k0 s B d < Hsite s B d ∧
      (∀ t, gtime p σ gap r ≤ t → t ≤ gtime p σ gap (r + k0 s B d) →
        2 ^ g ≤ shortcut^[t] X) ∧
      shortcut^[gtime p σ gap r] X < 2 ^ ((2 * B + 1) * L) := by
  classical
  set H := Hsite s B d with hHdef
  set k := k0 s B d with hk
  set N := Nlow s B d with hN
  have hl : ∀ a, 1 ≤ (p a).length := fun a => le_trans hL (hH.len a).1
  have hgL : g ≤ L := by
    rw [hg]
    have : L / (8 * d) < L := Nat.div_lt_self (by omega) (by omega)
    omega
  -- the low groups inject into the labels
  set lowset := (Finset.range H).filter (fun i => Low p σ gap X g i) with hlow
  have hex : ∀ i ∈ lowset, ∃ la, Wit p σ gap X g H B d i la := by
    intro i hi
    simp only [hlow, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hi, t, h1, h2, h3⟩ := hi
    exact wit_exists hH hB hd hg hE1 hi h1 h2 h3
  have hcard : lowset.card ≤ N := by
    let f : ℕ → Lab s B d := fun i =>
      if h : i ∈ lowset then (hex i h).choose else none
    have hf : ∀ i (h : i ∈ lowset), Wit p σ gap X g H B d i (f i) := by
      intro i h; simp only [f, dif_pos h]; exact (hex i h).choose_spec
    calc lowset.card ≤ (Finset.univ : Finset (Lab s B d)).card :=
          Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
            (fun a ha b hb e => wit_inj hH hn hl (hf a ha) (e ▸ hf b hb))
      _ = N := by rw [Finset.card_univ, card_Lab]
  -- some block of `k + 1` consecutive groups has no low group
  have hblock : ∃ j < N + 1, ∀ i, i / (k + 1) = j → ¬ Low p σ gap X g i := by
    by_contra hc
    push_neg at hc
    choose! F hF1 hF2 using hc
    have : (Finset.range (N + 1)).card ≤ lowset.card := by
      refine Finset.card_le_card_of_injOn F (fun j hj => ?_) (fun a ha b hb e => ?_)
      · have hj' := Finset.mem_range.1 hj
        simp only [Finset.mem_coe, hlow, Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, hF2 j hj'⟩
        have := hF1 j hj'
        rw [hHdef, Hsite, ← hN, ← hk]
        have h2 : F j / (k + 1) < N + 1 := by omega
        rw [Nat.div_lt_iff_lt_mul (by omega)] at h2
        linarith
      · have := hF1 a (Finset.mem_range.1 ha)
        have := hF1 b (Finset.mem_range.1 hb)
        rw [e] at *; omega
    rw [Finset.card_range] at this
    omega
  obtain ⟨j, hjN, hj⟩ := hblock
  set i0 := j * (k + 1) with hi0
  have hblk : ∀ e ≤ k, ¬ Low p σ gap X g (i0 + e) := by
    intro e he
    apply hj
    rw [hi0, add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
    simp
  have hi0H : i0 + k < H := by
    rw [hHdef, Hsite, ← hN, ← hk, hi0]
    have : j + 1 ≤ N + 1 := by omega
    nlinarith
  -- the maximal run ending in this block starts after a low group or at 0
  set r := Nat.findGreatest (fun r => r = 0 ∨ Low p σ gap X g (r - 1)) i0 with hr
  have hr0 : r ≤ i0 := Nat.findGreatest_le i0
  have hrP : r = 0 ∨ Low p σ gap X g (r - 1) :=
    Nat.findGreatest_spec (P := fun r => r = 0 ∨ Low p σ gap X g (r - 1)) (Nat.zero_le _)
      (Or.inl rfl)
  have hnl : ∀ i, r ≤ i → i ≤ r + k → ¬ Low p σ gap X g i := by
    intro i h1 h2
    by_cases hi : i < i0
    · have := Nat.findGreatest_is_greatest (P := fun r => r = 0 ∨ Low p σ gap X g (r - 1))
        (show r < i + 1 by omega) (show i + 1 ≤ i0 by omega)
      simp only [not_or, Nat.add_sub_cancel] at this
      exact this.2
    · have := hblk (i - i0) (by omega)
      rwa [show i0 + (i - i0) = i by omega] at this
  refine ⟨r, by omega, fun t h1 h2 => ?_, ?_⟩
  · have h3 : t < gtime p σ gap (r + k + 1) :=
      lt_of_le_of_lt h2 ((gtime_strictMono (σ := σ) (gap := gap) hl) (by omega))
    obtain ⟨i, hi1, hi2, hi3, hi4⟩ := exists_group (σ := σ) h1 h3
    have := hnl i hi1 (by omega)
    simp only [Low, not_exists, not_and, not_lt] at this
    exact this t hi3 hi4
  · rcases hrP with h0 | hlow'
    · rw [h0]
      simp only [gtime, Function.iterate_zero_apply]
      calc X ≤ 2 ^ (B * L) := hX
        _ < 2 ^ ((2 * B + 1) * L) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
    · by_cases hr1 : r = 0
      · rw [hr1]
        simp only [gtime, Function.iterate_zero_apply]
        calc X ≤ 2 ^ (B * L) := hX
          _ < 2 ^ ((2 * B + 1) * L) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
      obtain ⟨t, h1, h2, h3⟩ := hlow'
      rw [show r - 1 + 1 = r by omega] at h2
      have hrH : r - 1 < H := by omega
      have hgr : gtime p σ gap r = gtime p σ gap (r - 1) + (gap (r - 1)).length
          + (p (σ (r - 1))).length := by
        conv_lhs => rw [show r = r - 1 + 1 by omega]
        rfl
      have hgl := hH.gapl _ hrH
      have hwl := (hH.len (σ (r - 1))).2
      have hit := iter_le (gtime p σ gap r - t) (shortcut^[t] X)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h2.le] at hit
      have e1 : 2 ^ (gtime p σ gap r - t) ≤ 2 ^ (2 * B * L) :=
        Nat.pow_le_pow_right (by norm_num) (by rw [hgr] at h2 ⊢; rw [mul_assoc]; omega)
      have e2 : 2 ^ (gtime p σ gap r - t) * (shortcut^[t] X + 1) ≤ 2 ^ (2 * B * L) * 2 ^ L :=
        Nat.mul_le_mul e1 (le_trans (by omega) (Nat.pow_le_pow_right (by norm_num) hgL))
      rw [← pow_add, show 2 * B * L + L = (2 * B + 1) * L by ring] at e2
      omega

end main

/-! ### The free-gap theorem from the price inequality -/

section final
variable {s : ℕ}

/-- Product bound for the distinct offsets of a high run of `k` groups. -/
theorem prod_offsets_le {p : Fin s → List Bool} {σ : ℕ → Fin s} {gap : ℕ → List Bool}
    {L B E r k : ℕ} (hL : 1 ≤ L)
    (hlen : ∀ a, (p a).length ≤ B * L)
    (hg : ∀ j < k, (gap (r + j)).length ≤ B * L ∧
      ∀ v, v <:+ gap (r + j) → 3 ^ v.count true ≤ 2 ^ (v.length + E)) :
    ∏ b ∈ ((gl (p := p) (σ := σ) (gap := gap) r k).map bc).toFinset, max b 1
      ≤ ((B + 1) * L) ^ k * 2 ^ ((∑ j ∈ Finset.range k, (gap (r + j)).length) + k * E)
        * 3 ^ (s * (B * L)) := by
  classical
  set GB := (Finset.range k).image (fun j => bc (gap (r + j)))
  set WB := (Finset.univ : Finset (Fin s)).image (fun a => bc (p a))
  have hsub : ((gl (p := p) (σ := σ) (gap := gap) r k).map bc).toFinset ⊆ GB ∪ WB := by
    intro b hb
    rw [List.mem_toFinset] at hb
    rcases gl_bc_mem r k b hb with ⟨j, hj, e⟩ | ⟨a, e⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, e.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ _, e.symm⟩)
  have hpos : ∀ (S : Finset ℕ), 0 < ∏ b ∈ S, max b 1 :=
    fun S => Finset.prod_pos (fun b _ => by omega)
  have h1 : ∏ b ∈ ((gl (p := p) (σ := σ) (gap := gap) r k).map bc).toFinset, max b 1
      ≤ (∏ b ∈ GB, max b 1) * ∏ b ∈ WB, max b 1 := by
    apply Nat.le_of_dvd (Nat.mul_pos (hpos _) (hpos _))
    refine (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans ?_
    rw [← Finset.prod_union_inter]
    exact dvd_mul_right _ _
  have h2 : ∏ b ∈ GB, max b 1 ≤ ((B + 1) * L) ^ k *
      2 ^ ((∑ j ∈ Finset.range k, (gap (r + j)).length) + k * E) := by
    refine (Finset.prod_image_le_of_one_le (fun u _ => le_max_right u 1)).trans ?_
    calc ∏ j ∈ Finset.range k, max (bc (gap (r + j))) 1
        ≤ ∏ j ∈ Finset.range k, ((B + 1) * L * 2 ^ ((gap (r + j)).length + E)) := by
          refine Finset.prod_le_prod (fun j hj => ?_)
          obtain ⟨hgl, hgs⟩ := hg j (Finset.mem_range.1 hj)
          have hb := bc_le_of_suffix _ hgs
          have : (gap (r + j)).length * 2 ^ ((gap (r + j)).length + E)
              ≤ (B + 1) * L * 2 ^ ((gap (r + j)).length + E) :=
            Nat.mul_le_mul_right _ (by nlinarith)
          have h1' : 1 ≤ (B + 1) * L * 2 ^ ((gap (r + j)).length + E) :=
            Nat.one_le_iff_ne_zero.2 (by positivity)
          exact max_le (hb.trans this) h1'
      _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
            Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_range, smul_eq_mul]
  have h3 : ∏ b ∈ WB, max b 1 ≤ 3 ^ (s * (B * L)) := by
    have hle : ∀ b ∈ WB, max b 1 ≤ 3 ^ (B * L) := by
      intro b hb
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hb
      refine max_le ((bc_lt (p a)).le.trans (Nat.pow_le_pow_right (by norm_num) (hlen a)))
        (Nat.one_le_pow _ _ (by norm_num))
    calc ∏ b ∈ WB, max b 1 ≤ (3 ^ (B * L)) ^ WB.card := Finset.prod_le_pow_card _ _ _ hle
      _ ≤ (3 ^ (B * L)) ^ s := by
          refine Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by norm_num)) ?_
          calc WB.card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_image_le
            _ = s := by simp
      _ = 3 ^ (s * (B * L)) := by rw [← pow_mul, mul_comm]
  calc _ ≤ _ := h1
    _ ≤ _ := Nat.mul_le_mul h2 h3

/-- **anton's free-gap theorem (n-0cc5c6763d §1), relative to the price inequality (2).**
Let `PriceHyp` hold. For all `s, B, d ≥ 1` there is `L₀` such that for every `L ≥ L₀`
and every start `X ≤ 2^{BL}`: if the shortcut itinerary of `X` begins with
`H = Hsite s B d` groups `g_i w_i`, where the words `w_i = p (σ i)` come from a dictionary
of `s` words of lengths in `[L, BL]`, and the gaps `g_i` are arbitrary words of length at
most `BL` all of whose suffixes `v` satisfy `3^{J(v)} ≤ 2^{|v| + L - ⌊L/d⌋}` (anton's
`D(g) ≤ (1 - δ)L` with `δ = 1/d`), then two sites of the segment, at distinct times
`a < b ≤ gtime H`, are equal. -/
theorem free_gap_site_repeat (hP : PriceHyp) (s B d : ℕ) (hd : 1 ≤ d) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ X : ℕ, X ≤ 2 ^ (B * L) →
      ∀ (p : Fin s → List Bool) (σ : ℕ → Fin s) (gap : ℕ → List Bool),
      (∀ a, L ≤ (p a).length ∧ (p a).length ≤ B * L) →
      (∀ i < Hsite s B d, (gap i).length ≤ B * L) →
      (∀ i < Hsite s B d, ∀ v, v <:+ gap i →
        3 ^ v.count true ≤ 2 ^ (v.length + (L - L / d))) →
      (∀ i < Hsite s B d,
        Packet.Follows (gap i ++ p (σ i)) (shortcut^[gtime p σ gap i] X)) →
      ∃ a b, a < b ∧ b ≤ gtime p σ gap (Hsite s B d) ∧ shortcut^[a] X = shortcut^[b] X := by
  set k := k0 s B d with hk
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨LP, hLP⟩ := hP (2 * k) (2 * B * k + 2 * B + 1) (1 / (8 * d)) (mu s B d / (2 * d))
    (by positivity) (div_pos (mu_pos s B d) (by positivity))
  obtain ⟨L₁, hL₁⟩ := eventually_final s B d hd
  obtain ⟨L₂, hL₂⟩ := eventually_E1 B d hd
  refine ⟨LP + L₁ + L₂ + 1, fun L hL X hX p σ gap hlen hgl hgs hfol => ?_⟩
  by_contra hrep
  have hn : NoRep p σ gap X (Hsite s B d) := by
    intro a b hab hb e; exact hrep ⟨a, b, hab, hb, e⟩
  have hL1 : 1 ≤ L := by omega
  have hB : 1 ≤ B := by
    have h0 := hlen (σ 0)
    by_contra hB0
    have : B = 0 := by omega
    subst this; omega
  have hH : Hyp p σ gap X L B d (Hsite s B d) := ⟨hlen, hgl, hgs, hfol⟩
  set g := L / (8 * d) + 1 with hg
  obtain ⟨r, hrH, hhigh, hstart⟩ :=
    exists_high_run hH hn hL1 hB hd hX hg (hL₂ L (by omega))
  rw [← hk] at hrH hhigh
  -- apply the price inequality to the `k` groups starting at `r`
  set ws := gl (p := p) (σ := σ) (gap := gap) r k with hws
  set E := L - L / d with hE
  set Gs := ∑ j ∈ Finset.range k, (gap (r + j)).length with hGs
  set Ws := ∑ j ∈ Finset.range k, (p (σ (r + j))).length with hWs
  have hsum : (ws.map List.length).sum = Gs + Ws := gl_words r k
  have hGs_le : Gs ≤ k * (B * L) := by
    have := Finset.sum_le_card_nsmul (Finset.range k) (fun j => (gap (r + j)).length) (B * L)
      (fun j hj => hgl _ (by have := Finset.mem_range.1 hj; omega))
    simpa using this
  have hWs_le : Ws ≤ k * (B * L) := by
    have := Finset.sum_le_card_nsmul (Finset.range k) (fun j => (p (σ (r + j))).length) (B * L)
      (fun j _ => (hlen _).2)
    simpa using this
  have hWs_ge : k * L ≤ Ws := by
    have := Finset.card_nsmul_le_sum (Finset.range k) (fun j => (p (σ (r + j))).length) L
      (fun j _ => (hlen _).1)
    simpa using this
  set x0 := shortcut^[gtime p σ gap r] X with hx0
  have hprice := hLP L (by omega) x0 ws (by rw [gl_length]) ?_ ?_ ?_ ?_
  rotate_left
  · rw [hsum]; push_cast
    have : ((Gs + Ws : ℕ) : ℝ) ≤ ((2 * B * k + 2 * B + 1) * L : ℕ) := by
      exact_mod_cast (show Gs + Ws ≤ (2 * B * k + 2 * B + 1) * L by nlinarith)
    push_cast at this; linarith
  · have h1 : (x0 : ℝ) ≤ (2 : ℝ) ^ (((2 * B + 1) * L : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hstart.le
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    push_cast
    have : (0 : ℝ) ≤ 2 * B * k * L := by positivity
    nlinarith
  · exact gl_follows X r k (fun i _ h2 => hfol i (by omega))
  · intro t ht
    rw [← Function.iterate_add_apply]
    have hge := hhigh (t + gtime p σ gap r) (by omega)
      (by have := gl_sum (p := p) (σ := σ) (gap := gap) r k; rw [← hws] at this; omega)
    have h1 : (2 : ℝ) ^ (1 / (8 * (d : ℝ)) * L) ≤ (2 : ℝ) ^ ((g : ℕ) : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h8 : L < 8 * d * g := Nat.lt_mul_div_succ L (by omega)
      have h8' : (L : ℝ) < 8 * d * g := by exact_mod_cast h8
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    rw [Real.rpow_natCast] at h1
    exact h1.trans (by exact_mod_cast hge)
  -- bound the product of the distinct offsets
  have hprod := prod_offsets_le (p := p) (σ := σ) (gap := gap) (r := r) (k := k) (E := E) hL1
    (fun a => (hlen a).2)
    (fun j hj => ⟨hgl _ (by omega), hgs _ (by omega)⟩)
  rw [hsum] at hprice
  have hfin := hL₁ L (by omega)
  -- combine
  set Q : ℝ := (2 : ℝ) ^ ((2 * B + 1) * L) * (((B + 1) * L : ℕ) : ℝ) ^ k *
    (3 : ℝ) ^ (s * (B * L)) * (2 : ℝ) ^ (mu s B d / (2 * d) * L) with hQ
  set A : ℝ := (2 : ℝ) ^ (Gs + k * E) with hA
  have hApos : 0 < A := by positivity
  have hkL : k * L = k * E + k * (L / d) := by
    rw [hE, ← mul_add, Nat.sub_add_cancel (Nat.div_le_self L d)]
  have hlow : A * (2 : ℝ) ^ (k * (L / d)) ≤ (2 : ℝ) ^ (Gs + Ws) := by
    rw [hA, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hup : (2 : ℝ) ^ (Gs + Ws) ≤ A * Q := by
    refine hprice.trans ?_
    have hx0' : (x0 : ℝ) ≤ (2 : ℝ) ^ ((2 * B + 1) * L) := by exact_mod_cast hstart.le
    have hprod' : ((∏ b ∈ (ws.map bc).toFinset, max b 1 : ℕ) : ℝ)
        ≤ (((B + 1) * L : ℕ) : ℝ) ^ k * A * (3 : ℝ) ^ (s * (B * L)) := by
      rw [hA]; exact_mod_cast hprod
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (mu s B d / (2 * d) * L) := by positivity
    calc (x0 : ℝ) * ((∏ b ∈ (ws.map bc).toFinset, max b 1 : ℕ) : ℝ)
          * (2 : ℝ) ^ (mu s B d / (2 * d) * L)
        ≤ (2 : ℝ) ^ ((2 * B + 1) * L) *
            ((((B + 1) * L : ℕ) : ℝ) ^ k * A * (3 : ℝ) ^ (s * (B * L)))
            * (2 : ℝ) ^ (mu s B d / (2 * d) * L) := by
          gcongr
      _ = A * Q := by rw [hQ]; ring
  have := hlow.trans hup
  have := lt_of_le_of_lt (le_of_mul_le_mul_left this hApos) hfin
  exact lt_irrefl _ this

/-- **Bounded orbit.** If a start `X` has, at arbitrarily large scales `L`, a free-gap
decomposition as in `free_gap_site_repeat`, its `collatzStep` orbit is bounded
(relative to `PriceHyp`). -/
theorem bounded_of_free_gap (hP : PriceHyp) (s B d : ℕ) (hd : 1 ≤ d) (X : ℕ)
    (h : ∀ L0, ∃ L, L0 ≤ L ∧ ∃ (p : Fin s → List Bool) (σ : ℕ → Fin s)
      (gap : ℕ → List Bool),
      (∀ a, L ≤ (p a).length ∧ (p a).length ≤ B * L) ∧
      (∀ i < Hsite s B d, (gap i).length ≤ B * L) ∧
      (∀ i < Hsite s B d, ∀ v, v <:+ gap i →
        3 ^ v.count true ≤ 2 ^ (v.length + (L - L / d))) ∧
      (∀ i < Hsite s B d,
        Packet.Follows (gap i ++ p (σ i)) (shortcut^[gtime p σ gap i] X))) :
    ∃ M, ∀ m, CollatzConjecture.collatzStep^[m] X ≤ M := by
  obtain ⟨L₀, hL₀⟩ := free_gap_site_repeat hP s B d hd
  obtain ⟨L, hL, p, σ, gap, hlen, hgl, hgs, hfol⟩ := h (L₀ + X + 1)
  have hB : 1 ≤ B := by
    have h0 := hlen (σ 0)
    by_contra hB0
    have : B = 0 := by omega
    subst this; omega
  have hXle : X ≤ 2 ^ (B * L) :=
    calc X ≤ L := by omega
      _ ≤ 2 ^ L := (Nat.lt_two_pow_self).le
      _ ≤ 2 ^ (B * L) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left L hB)
  obtain ⟨a, b, hab, -, heq⟩ := hL₀ L (by omega) X hXle p σ gap hlen hgl hgs hfol
  exact Setup.collatz_bounded_of_shortcut_repeat hab heq

end final

end FreeGap
end PacketWindow
