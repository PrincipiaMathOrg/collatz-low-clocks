import Collatz.Community.Ledger.TaoNaturalDensity
import Collatz.Ledger.ExitLowLanding
import Collatz.Community.Ledger.InvariantDensity
import Collatz.Ledger.UniformRawExitDensity

/-
The two analytic inputs to UniformRawExitDensity and their consequences.

Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Built on Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
in the relevant sections. No assertion of either open step.
-/

/-!
# Bad blocks before a finite low landing

The stopped-flow argument below adapts jtsonis, TaoNaturalDensity.lean,
Principia Math, source 9e66281331dd (Apache-2.0, see NOTICE). The shell
counting and flow calculations follow that proof. The event here includes
orbits that later return below the cutoff. We must stop as soon as the path
encounters a bad block above Y, even on an orbit that eventually reaches 1.
A separate budget now permits a different finite target set in every sample.
-/

namespace CollatzConjecture.Ceiling
open TaoDensity Filter Topology

/-- A bad block starts before the first landing at or below Y. -/
def TripOf (D : ℕ → Prop) (Y x : ℕ) : Prop :=
  ∃ n, D (T^[n] x) ∧ ∀ j ≤ n, Y < T^[j] x

/-- All starts of blocks strictly before t pass the two height tests. -/
def Clear (Y x t : ℕ) : Prop :=
  ∀ j < t, Y < T^[j] x ∧ ¬ Bad (T^[j] x)

theorem Clear.shift {Y x t : ℕ} (h : Clear Y x t) (m : ℕ) :
    Clear Y (T^[m] x) (t - m) := by
  intro i hi
  rw [← Function.iterate_add_apply]
  exact h _ (by omega)

/-- Control through the endpoint, which itself need not pass the tests. -/
theorem clear_bound {Y : ℕ} (hY : 1 ≤ Y) (x t : ℕ) (h : Clear Y x t) :
    ((T^[t] x : ℕ) : ℝ) ≤ (x : ℝ) ^ (26 / 25 : ℝ) := by
  induction t using Nat.strong_induction_on generalizing x with
  | _ t ih =>
    by_cases hz : t = 0
    · subst t
      simp only [Function.iterate_zero, id]
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · simp [Real.zero_rpow (by norm_num : (26 / 25 : ℝ) ≠ 0)]
      exact Real.self_le_rpow_of_one_le (by exact_mod_cast hx) (by norm_num)
    obtain ⟨h0, nb⟩ : Y < x ∧ ¬ Bad x := h 0 (by omega)
    have x1 : (1 : ℝ) ≤ x := by exact_mod_cast hY.trans h0.le
    unfold Bad at nb
    push Not at nb
    let m := Nat.log 2 x
    rcases le_or_gt t m with hl | hl
    · exact nb.1 _ hl
    have mp : 0 < m := Nat.log_pos (by decide) (by omega)
    have lt := ih (t - m) (by omega) _ (h.shift m)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hl.le] at lt
    refine lt.trans ((Real.rpow_le_rpow (by positivity) nb.2 (by norm_num)).trans ?_)
    rw [← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le x1 (by norm_num)

/-- A clear path that has completed a full parity block is already
below one quarter of the shell bottom. -/
theorem clear_after {Y x t m : ℕ} (hY : 1 ≤ Y) (hm : 300 ≤ m)
    (hx : x ∈ sh m) (h : Clear Y x t) (ht : m < t) :
    4 * T^[t] x < 2 ^ m := by
  obtain ⟨hx1, hx2⟩ := Finset.mem_Ico.mp hx
  have nb : ¬ Bad x := (h 0 (by omega)).2
  unfold Bad at nb
  push Not at nb
  have h2 := nb.2
  rw [Nat.log_eq_of_pow_le_of_lt_pow hx1 hx2] at h2
  have l := clear_bound hY _ _ (h.shift m)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht.le] at l
  have x0 : (0 : ℝ) < x := by exact_mod_cast (Nat.two_pow_pos m).trans_le hx1
  have q : ((T^[t] x : ℕ) : ℝ) < 2 ^ (m - 2) := by
    refine l.trans_lt ((Real.rpow_le_rpow (Nat.cast_nonneg _) h2 (by norm_num)).trans_lt ?_)
    rw [← Real.rpow_mul x0.le]
    have hx2' : (x : ℝ) < 2 ^ (m + 1) := by exact_mod_cast hx2
    refine (Real.rpow_lt_rpow x0.le hx2' (by norm_num)).trans_le ?_
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (300 : ℝ) ≤ m := by exact_mod_cast hm
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  have qt : T^[t] x < 2 ^ (m - 2) := by exact_mod_cast q
  exact (Nat.mul_lt_mul_of_pos_left qt (by decide : 0 < 4)).trans_eq (by
    rw [show (4:ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ m)])

theorem TripOf.head {D : ℕ → Prop} {Y x : ℕ} (h : TripOf D Y x) : Y < x := by
  obtain ⟨n, _, hn⟩ := h
  exact hn 0 (by omega)

theorem TripOf.shorter {D : ℕ → Prop} (root : ∀ x, Bad x → D x) {Y x m : ℕ} (h : TripOf D Y x)
    (hfirst : ∀ l, D (T^[l] x) → m ≤ l) :
    (∀ i ≤ m, Y < T^[i] x) ∧ Clear Y x m := by
  obtain ⟨n, hb, hn⟩ := h
  have k := hfirst n hb
  exact ⟨fun i hi => hn i (by omega), fun i hi =>
    ⟨hn i (by omega), fun c => (not_le_of_gt hi) (hfirst i (root _ c))⟩⟩

open Classical in
/-- One dyadic shell, starts prime to `3`. -/
theorem stopped_shell_family (base : ℕ → Prop)
    (summ : Summable fun n => if base n then H n else 0)
    (ε : ℝ) (hε : 0 < ε) : ∃ Y0 : ℕ, ∃ d : ℝ, 0 < d ∧
    ∀ D : ℕ → Prop, (∀ x, Bad x → D x) →
    (∀ V : Finset ℕ, ∑ n ∈ V.filter D, H n ≤ ∑ n ∈ V.filter base, H n + d) →
    ∀ Y, Y0 ≤ Y → ∀ m,
    (((sh m).filter fun x => ¬ 3 ∣ x ∧ TripOf D Y x).card : ℝ) ≤ ε * 2 ^ m := by
  obtain ⟨t, ht, k0, low⟩ := low_rare (ε / 48) (by positivity)
  obtain ⟨K, m1, late⟩ := late_rare (ε / 4) (by positivity)
  set δ := t * ε / (8 * (K + 1)) with hδ
  have δ0 : 0 < δ := by positivity
  have sm : Summable fun n => (if base n then H n else 0) + E n := summ.add E_summable
  obtain ⟨s0, hs0⟩ := summable_iff_vanishing_norm.mp sm (δ/2) (half_pos δ0)
  set m2 := max (max m1 (2 * k0)) 300
  refine ⟨max (s0.sup id) (2 ^ (m2 + 1)), δ/2, half_pos δ0, fun D root cap Y hY m => ?_⟩
  have Y1 : 1 ≤ Y := (Nat.one_le_two_pow.trans (le_max_right _ _)).trans hY
  rcases le_or_gt (2 ^ (m + 1)) Y with c | c
  · rw [Finset.filter_eq_empty_iff.mpr]
    · simp; positivity
    · rintro x hx ⟨_, h⟩
      have := h.head; have := (Finset.mem_Ico.mp hx).2
      omega
  have hm : m2 < m + 1 + 0 := by
    have : 2 ^ (m2 + 1) < 2 ^ (m + 1) := ((le_max_right _ _).trans hY).trans_lt c
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp this; omega
  have hm1 : m1 ≤ m := by have := le_max_left (max m1 (2 * k0)) 300; have := le_max_left m1 (2 * k0); omega
  have hmk : 2 * k0 ≤ m := by
    have := le_max_left (max m1 (2 * k0)) 300; have := le_max_right m1 (2 * k0); omega
  have hm300 : 300 ≤ m := by have := le_max_right (max m1 (2 * k0)) 300; omega
  set L := (sh m).filter fun x => ∃ l, K ≤ l ∧ l ≤ m ∧ 2 ^ m ≤ T^[l] x
  set S := ((sh m).filter fun x => ¬ 3 ∣ x ∧ TripOf D Y x) \ L with hSdef
  have Sm : ∀ x ∈ S, x ∈ sh m ∧ ¬ 3 ∣ x ∧ TripOf D Y x ∧ ∀ l, K ≤ l → l ≤ m → T^[l] x < 2 ^ m := by
    intro x hx
    obtain ⟨a, b⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨a, a1, a2⟩ := Finset.mem_filter.mp a
    refine ⟨a, a1, a2, fun l h1 h2 => ?_⟩
    by_contra h3
    exact b (Finset.mem_filter.mpr ⟨a, l, h1, h2, not_lt.mp h3⟩)
  have ex : ∀ x, TripOf D Y x → ∃ N, D (T^[N] x) := fun x hx =>
    let ⟨N, h, _⟩ := hx; ⟨N, h⟩
  -- the stopping time
  set N : ℕ → ℕ := fun x => if h : ∃ N, D (T^[N] x) then Nat.find h else 0 with hN
  have N1 : ∀ x ∈ S, D (T^[N x] x) := fun x hx => by
    have e := ex x (Sm x hx).2.2.1
    simp only [hN, dite_eq_left e]; exact Nat.find_spec e
  have N2 : ∀ x ∈ S, ∀ j, D (T^[j] x) → N x ≤ j := fun x hx j hj => by
    have e : ∃ N, D (T^[N] x) := ⟨j, hj⟩
    simp only [hN, dite_eq_left e]; exact Nat.find_min' e hj
  -- after time `K` the path stays below the shell
  have below : ∀ x ∈ S, ∀ i, K ≤ i → i ≤ N x → T^[i] x < 2 ^ m := by
    intro x hx i h1 h2
    obtain ⟨xs, _, xn, xl⟩ := Sm x hx
    rcases le_or_gt i m with c | c
    · exact xl i h1 c
    · have hcl := (xn.shorter root (N2 x hx)).2
      have q := clear_after Y1 hm300 xs (t := i) (fun j hj => hcl _ (by omega)) c
      omega
  -- vertices of the stopped paths, and the visit count
  set I := S.sigma fun x => Finset.range (N x + 1) with hI
  set V := I.image fun p => T^[p.2] p.1 with hV
  set cnt : (Σ _ : ℕ, ℕ) → ℕ := fun p => ((Finset.range p.2).filter fun i => T^[i] p.1 ∈ S).card
  set g : ℕ → ℕ := fun z => (I.filter fun p => T^[p.2] p.1 = z).sup cnt with hg
  have mI : ∀ x j, (⟨x, j⟩ : Σ _ : ℕ, ℕ) ∈ I ↔ x ∈ S ∧ j ≤ N x := fun x j => by
    rw [hI, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff]
  have VY : ∀ z ∈ V, Y < z := by
    intro z hz
    obtain ⟨⟨x, j⟩, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx, hj⟩ := (mI x j).mp hp
    exact ((Sm x hx).2.2.1.shorter root (N2 x hx)).1 j hj
  have cK : ∀ p ∈ I, cnt p ≤ K := by
    rintro ⟨x, j⟩ hp
    obtain ⟨hx, hj⟩ := (mI x j).mp hp
    calc cnt ⟨x, j⟩ ≤ (Finset.range K).card := Finset.card_le_card fun i hi => by
          obtain ⟨a, b⟩ := Finset.mem_filter.mp hi
          have a' : i < j := Finset.mem_range.mp a
          by_contra c
          have := below x hx i (by simpa using c) (by omega)
          have := (Finset.mem_Ico.mp (Sm _ b).1).1
          simp only at this; omega
      _ = K := Finset.card_range K
  have fl := flow S V D g K (fun z hz => by have := VY z hz; omega)
    (fun x hx hb => by
      obtain ⟨⟨s, j⟩, hp, e⟩ := Finset.mem_image.mp hx
      obtain ⟨hs, hj⟩ := (mI s j).mp hp
      simp only at e
      have : j ≠ N s := by rintro rfl; exact hb (e ▸ N1 s hs)
      refine Finset.mem_image.mpr ⟨⟨s, j + 1⟩, (mI _ _).mpr ⟨hs, by omega⟩, ?_⟩
      simp only [Function.iterate_succ_apply', e])
    (fun x hx => Finset.mem_image.mpr ⟨⟨x, 0⟩, (mI _ _).mpr ⟨hx, Nat.zero_le _⟩, rfl⟩)
    (fun z => Finset.sup_le fun p hp => cK p (Finset.mem_filter.mp hp).1)
    (fun x hx hb => by
      have ne : (I.filter fun p => T^[p.2] p.1 = x).Nonempty := by
        obtain ⟨p, hp, e⟩ := Finset.mem_image.mp hx
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, e⟩⟩
      obtain ⟨⟨s, j⟩, hp, e⟩ := Finset.exists_mem_eq_sup _ ne cnt
      obtain ⟨hp, e'⟩ := Finset.mem_filter.mp hp
      obtain ⟨hs, hj⟩ := (mI s j).mp hp
      simp only at e'
      have hj' : j ≠ N s := by rintro rfl; exact hb (e' ▸ N1 s hs)
      have m' : (⟨s, j + 1⟩ : Σ _ : ℕ, ℕ) ∈ I.filter fun p => T^[p.2] p.1 = T x :=
        Finset.mem_filter.mpr ⟨(mI _ _).mpr ⟨hs, by omega⟩, by
          simp only [Function.iterate_succ_apply', e']⟩
      refine le_trans (le_of_eq ?_) (Finset.le_sup (f := cnt) m')
      change (I.filter fun p => T^[p.2] p.1 = x).sup cnt + _ = _
      rw [e]
      change _ = ((Finset.range (j + 1)).filter fun i => T^[i] s ∈ S).card
      rw [Finset.range_add_one, Finset.filter_insert]
      simp only [e']
      split_ifs
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl)
  have tail : ∑ x ∈ V.filter D, H x + ∑ x ∈ V, E x ≤ δ := by
    have := hs0 V (Finset.disjoint_left.mpr fun z hz h => by
      have h1 := VY z hz
      have h2 : z ≤ s0.sup id := Finset.le_sup (f := id) h
      have := (le_max_left (s0.sup id) (2 ^ (m2 + 1))).trans hY
      omega)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter] at this
    have h : ∑ x ∈ V.filter base, H x + ∑ x ∈ V, E x ≤ δ/2 :=
      (le_abs_self _).trans this.le
    linarith [cap V]
  have HS : ∑ x ∈ S, H x ≤ t * ε / 8 := by
    refine (fl.trans (mul_le_mul_of_nonneg_left tail (by positivity))).trans (le_of_eq ?_)
    rw [hδ]; field_simp
  -- counting `S`
  set k := Nat.log 3 (2 ^ m) + 1 with hk
  have p2 : (0 : ℝ) < 2 ^ m := by positivity
  have kk0 : k0 ≤ k := by
    have : 3 ^ k0 ≤ 2 ^ m := by
      calc 3 ^ k0 ≤ 4 ^ k0 := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ (2 * k0) := by rw [pow_mul]; norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hmk
    have := Nat.le_log_of_pow_le (by norm_num) this
    omega
  have K1 : 2 ^ m < 3 ^ k := Nat.lt_pow_succ_log_self (by norm_num) _
  have K2 : (3 : ℝ) ^ k ≤ 3 * 2 ^ m := by
    have : 3 ^ Nat.log 3 (2 ^ m) ≤ 2 ^ m := Nat.pow_log_le_self 3 (by positivity)
    rw [hk, pow_succ, mul_comm]
    have : (3 : ℝ) ^ Nat.log 3 (2 ^ m) ≤ 2 ^ m := by exact_mod_cast this
    linarith
  have big : ((S.filter fun x => t ≤ h (kk x) x).card : ℝ) ≤ ε / 4 * 2 ^ m := by
    have h1 : ((S.filter fun x => t ≤ h (kk x) x).card : ℝ) * (t / 2 ^ (m + 1)) ≤ ∑ x ∈ S, H x := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine (Finset.sum_le_sum fun x hx => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ => H_nonneg _)
      obtain ⟨a, b⟩ := Finset.mem_filter.mp hx
      obtain ⟨a1, a2⟩ := Finset.mem_Ico.mp (Sm x a).1
      have a2' : (x : ℝ) ≤ 2 ^ (m + 1) := by exact_mod_cast a2.le
      have x0 : (0 : ℝ) < x := by exact_mod_cast (Nat.two_pow_pos m).trans_le a1
      unfold H
      exact div_le_div₀ (h_nonneg _ _) b x0 a2'
    have h2 := h1.trans HS
    rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h2
    refine le_of_mul_le_mul_right (h2.trans (le_of_eq ?_)) ht
    rw [pow_succ]; ring
  have small : ((S.filter fun x => ¬ t ≤ h (kk x) x).card : ℝ) ≤ ε / 4 * 2 ^ m := by
    have sub : (S.filter fun x => ¬ t ≤ h (kk x) x) ⊆
        ((Finset.range (3 ^ k)).filter fun a => ¬ 3 ∣ a ∧ h k a < t) ∪
        ((Finset.range (3 ^ (k + 1))).filter fun a => ¬ 3 ∣ a ∧ h (k + 1) a < t) := by
      intro x hx
      obtain ⟨a, b⟩ := Finset.mem_filter.mp hx
      obtain ⟨a0, a3, _⟩ := Sm x a
      obtain ⟨a1, a2⟩ := Finset.mem_Ico.mp a0
      have k1 : k ≤ kk x := by have := Nat.log_mono_right (b := 3) a1; unfold kk; omega
      have k2 : x < 3 ^ (k + 1) := by rw [pow_succ] at a2 ⊢; omega
      have k3 : kk x ≤ k + 1 := by
        have := Nat.log_lt_of_lt_pow (by have := Nat.two_pow_pos m; omega) k2; unfold kk; omega
      have hb0 : x < 3 ^ kk x := Nat.lt_pow_succ_log_self (by norm_num) _
      rcases (show kk x = k ∨ kk x = k + 1 by omega) with e | e <;> rw [e] at b hb0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb0, a3, not_le.mp b⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb0, a3, not_le.mp b⟩)
    have c1 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have l1 := low k kk0
    have l2 := low (k + 1) (by omega)
    have c2 : ((S.filter fun x => ¬ t ≤ h (kk x) x).card : ℝ) ≤ ε / 48 * 3 ^ k + ε / 48 * 3 ^ (k + 1) :=
      le_trans (by exact_mod_cast c1) (add_le_add l1 l2)
    refine c2.trans ?_
    rw [pow_succ (3 : ℝ) k]
    have := mul_le_mul_of_nonneg_left K2 (show 0 ≤ ε / 48 * 4 by positivity)
    linarith
  have tot : (((sh m).filter fun x => ¬ 3 ∣ x ∧ TripOf D Y x).card : ℝ) ≤ L.card + S.card := by
    have : ((sh m).filter fun x => ¬ 3 ∣ x ∧ TripOf D Y x).card ≤ L.card + S.card := by
      refine (Finset.card_le_card (t := L ∪ S) fun x hx => ?_).trans (Finset.card_union_le _ _)
      by_cases c : x ∈ L
      · exact Finset.mem_union_left _ c
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, c⟩)
    exact_mod_cast this
  have sp : (S.card : ℝ) = (S.filter fun x => t ≤ h (kk x) x).card +
      (S.filter fun x => ¬ t ≤ h (kk x) x).card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not _).symm
  have lt := late m hm1
  have : 0 < ε * 2 ^ m := by positivity
  linarith



open Classical in
/-- One dyadic shell, starts prime to `3`. -/
theorem stopped_shell_rare (D : ℕ → Prop) (root : ∀ x, Bad x → D x)
    (summ : Summable fun n => if D n then H n else 0)
    (ε : ℝ) (hε : 0 < ε) : ∃ Y0 : ℕ, ∀ Y, Y0 ≤ Y → ∀ m,
    (((sh m).filter fun x => ¬ 3 ∣ x ∧ TripOf D Y x).card : ℝ) ≤ ε * 2 ^ m := by
  obtain ⟨Y,d,hd,p⟩ := stopped_shell_family D summ ε hε
  exact ⟨Y,p D root (fun _ => le_add_of_nonneg_right hd.le)⟩

abbrev Trip := TripOf Bad

open Classical in
theorem trip_shell_rare (ε : ℝ) (hε : 0 < ε) : ∃ Y0 : ℕ, ∀ Y, Y0 ≤ Y → ∀ m,
    (((sh m).filter fun x => ¬ 3 ∣ x ∧ Trip Y x).card : ℝ) ≤ ε * 2 ^ m :=
  stopped_shell_rare Bad (fun _ h => h) bad_summable ε hε

end CollatzConjecture.Ceiling

/-!
# A uniform bound for the mass of one target above the stopping floor

The shell summation adapts jtsonis, TaoNaturalDensity.unit_rare
(9e66281331dd). A common budget in the stopped flow argument removes
the dependence of the floor on the individual target or finite family.
-/

namespace CollatzConjecture.Ceiling
open TaoDensity Filter Finset Topology
open scoped Classical

/-- A point carries vanishing weight. We take one atom in the
fine-scale oscillation estimate and then coarsen at a fixed scale. -/
theorem atom_small (δ : ℝ) (hd : 0 < δ) :
    ∃ B, ∀ n ≥ B, H n ≤ δ := by
  obtain ⟨C,hC,osc⟩ := h_osc
  obtain ⟨m,hm⟩ := exists_nat_gt (6*C/δ)
  have hm0 := (show 0 < 6*C/δ by positivity).trans hm
  have hm1 : 1 ≤ m := by exact_mod_cast (show 0 < m by exact_mod_cast hm0)
  have cm : C/(m:ℝ)^6 ≤ δ/6 := by
    rw [div_le_iff₀ (by positivity)]
    have ge : (m:ℝ) ≤ (m:ℝ)^6 := le_self_pow₀ (by exact_mod_cast hm1) (by decide)
    have h := mul_le_mul_of_nonneg_right ge hd.le
    linarith [(div_lt_iff₀ hd).mp hm]
  obtain ⟨L,hL⟩ := exists_nat_gt (2*(3:ℝ)^m/δ)
  refine ⟨max L (3^m),fun n h => ?_⟩
  have hl := (le_max_left ..).trans h
  have hn := (le_max_right ..).trans h
  have n0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have n1 : (0:ℝ) < n := by exact_mod_cast n0
  have lm : m ≤ kk n := (Nat.le_log_of_pow_le (by decide) hn).trans (Nat.le_succ _)
  have e := (single_le_sum (f:=fun a => |TaoDensity.h (kk n) a - TaoDensity.h m a|)
    (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 3) n))).trans
      (osc m (kk n) hm1 lm)
  have k : (3:ℝ)^(kk n) ≤ 3*n := by
    have q : (3:ℝ)^(Nat.log 3 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 3 n0.ne'
    unfold kk
    rw [pow_succ]
    linarith
  have upper := e.trans (mul_le_mul k cm (by positivity) (by positivity))
  have floor := (div_lt_iff₀ hd).mp (hL.trans_le (Nat.cast_le.mpr hl))
  rw [H,div_le_iff₀ n1]
  linarith [h_le m n,le_abs_self (TaoDensity.h (kk n) n - TaoDensity.h m n)]

/-- Any finite set with small enough total weight has small probability
of a visit above the floor, uniformly in the source pool. -/
theorem light_targets (ε : ℝ) (hε : 0 < ε) : ∃ Y : ℕ, ∃ d : ℝ, 0 < d ∧
    ∀ A : Finset ℕ, ∑ n ∈ A, H n ≤ d → ∀ n : ℕ,
    (((Icc 1 n).filter fun x => ¬3 ∣ x ∧ TripOf (· ∈ A) Y x).card:ℝ) ≤ ε*n := by
  obtain ⟨Y,d,hd,g⟩ := stopped_shell_family Bad bad_summable (ε/2) (by positivity)
  refine ⟨Y,d,hd,fun A hA n => ?_⟩
  let D := fun x => Bad x ∨ x ∈ A
  have cap (V : Finset ℕ) :
      ∑ n ∈ @filter ℕ D (fun _ => Classical.propDecidable _) V, H n ≤
      ∑ n ∈ V.filter Bad, H n + d := by
    have q : ∑ n ∈ V.filter (· ∈ A), H n ≤ d :=
      (sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
        (fun _ _ _ => H_nonneg _)).trans hA
    refine le_trans ?_ (add_le_add le_rfl q)
    rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have := H_nonneg x
    unfold D
    split_ifs <;> first | linarith | tauto
  have h := g D (fun _ w => Or.inl w) cap Y le_rfl
  have bigger : ((Icc 1 n).filter fun x => ¬3 ∣ x ∧ TripOf (· ∈ A) Y x) ⊆
      ((Icc 1 n).filter fun x => ¬3 ∣ x ∧ TripOf D Y x) := by
    intro x hx
    obtain ⟨m,u,i,e,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨m,u,i,Or.inr e,b⟩
  refine le_trans (Nat.cast_le.mpr (card_le_card bigger)) ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have sub : ((Finset.Icc 1 n).filter fun x => ¬ 3 ∣ x ∧ TripOf D Y x) ⊆
      (Finset.range (Nat.log 2 n + 1)).biUnion fun m => (sh m).filter fun x => ¬ 3 ∣ x ∧ TripOf D Y x := by
    intro x hx
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hx
    obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp a
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 x, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right a2)), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩, b⟩⟩
  have c := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have c' : (((Finset.Icc 1 n).filter fun x => ¬ 3 ∣ x ∧ TripOf D Y x).card : ℝ) ≤
      ∑ m ∈ Finset.range (Nat.log 2 n + 1), ε / 2 * 2 ^ m :=
    le_trans (by exact_mod_cast c) (Finset.sum_le_sum fun m _ => h m)
  refine c'.trans ?_
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
  have : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  rw [pow_succ]
  nlinarith


def Above (Y z x : ℕ) : Prop := TripOf (· = z) Y x

/-- One floor for every target and every finite pool of starts
prime to three. Apply the set bound to a singleton. -/
theorem single_target_units (ε : ℝ) (hε : 0 < ε) : ∃ Y, ∀ z N : ℕ,
    (((Icc 1 N).filter fun x => ¬ 3 ∣ x ∧ Above Y z x).card:ℝ) ≤ ε*N := by
  obtain ⟨Y,d,hd,u⟩ := light_targets ε hε
  obtain ⟨B,h⟩ := atom_small d hd
  refine ⟨max Y B,fun z N => ?_⟩
  by_cases b : B ≤ z
  · have s : ∑ n ∈ ({z} : Finset ℕ), H n ≤ d := by simpa using h z b
    refine (Nat.cast_le.mpr (card_le_card ?_)).trans (u _ s N)
    intro x hx
    obtain ⟨m,p,i,e,v⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨m,p,i,mem_singleton.mpr e,fun j hj => (le_max_left ..).trans_lt (v j hj)⟩
  have e : ((Icc 1 N).filter fun x => ¬3 ∣ x ∧ Above (max Y B) z x) = ∅ := by
    refine filter_eq_empty_iff.mpr fun x _ q => ?_
    obtain ⟨i,u,v⟩ := q.2
    exact b ((le_max_right ..).trans ((v i le_rfl).le.trans_eq u))
  rw [e,card_empty,Nat.cast_zero];positivity

end CollatzConjecture.Ceiling

/-!
# Translate single-target control to ordinary paths

We keep ordinary intermediate odd peaks. An ordinary target skipped by
the shortcut clock leaves a shortcut visit to half its value.
The last geometric sum follows jtsonis, TaoNaturalDensity.all_rare.
-/

namespace CollatzConjecture.Ceiling
open TaoDensity Finset
open scoped Classical

variable {x z R Y t N : ℕ}

def Guarded (R z x : ℕ) : Prop :=
  ∃ t, collatzStep^[t] x = z ∧ ∀ j ≤ t, R < collatzStep^[j] x

theorem Above.back (a : Above Y z (T x)) (hx : Y < x) : Above Y z x := by
  obtain ⟨k,e,v⟩ := a
  refine ⟨k+1,by rwa [Function.iterate_succ_apply],fun i hi => ?_⟩
  cases i with
  | zero => exact hx
  | succ i => rw [Function.iterate_succ_apply]; exact v _ (by omega)

theorem shortcut_ordinary (x : ℕ) :
    ∃ k, (k = 1 ∨ k = 2 ∧ collatzStep x = 2 * T x) ∧ collatzStep^[k] x = T x := by
  rcases Nat.even_or_odd x with he | ho
  · exact ⟨1,Or.inl rfl,by simp [collatzStep,T,he]⟩
  have e : collatzStep x = 2*T x := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr ho),T_odd ho]
  exact ⟨2,Or.inr ⟨rfl,e⟩,by
    rw [Function.iterate_succ_apply',Function.iterate_one,e]
    simp [collatzStep]⟩

theorem shortcut_target (hz : 2*Y < z) (e : collatzStep^[t] x = z)
    (v : ∀ j ≤ t, Y < collatzStep^[j] x) :
    Above Y z x ∨ Above Y (z/2) x := by
  induction t using Nat.strong_induction_on generalizing x with
  | _ t ih =>
    have hx : Y < x := v 0 (by omega)
    by_cases h : t = 0
    · subst t
      exact Or.inl ⟨0,e,fun j hj => by rw [show j = 0 by omega];exact hx⟩
    obtain ⟨k,clock,p⟩ := shortcut_ordinary x
    by_cases b : k ≤ t
    · have l : collatzStep^[t-k] (T x) = z := by
        rwa [← p,← Function.iterate_add_apply,Nat.sub_add_cancel b]
      have g : ∀ j ≤ t-k, Y < collatzStep^[j] (T x) := by
        intro j hj
        rw [← p,← Function.iterate_add_apply]
        exact v _ (by omega)
      have a := ih (t-k) (by omega) l g
      exact a.imp (fun q => q.back hx) (fun q => q.back hx)
    · have c : t = 1 := by omega
      rw [c,Function.iterate_one] at e
      have u : collatzStep x = 2*T x := (clock.resolve_left (by omega)).2
      have p' : T x = z/2 := by omega
      refine Or.inr (Above.back ?_ hx)
      exact ⟨0,p',fun j hj => by rw [show j = 0 by omega,Function.iterate_zero_apply];omega⟩

/-- After an odd start the new unit is an injective function of the start. -/
theorem first_odd_target (ho : Odd x) (hY : Y ≤ R) (hz : 2*Y < z)
    (g : Guarded R z x) :
    x = z ∨ Above Y z (T x) ∨ Above Y (z/2) (T x) := by
  obtain ⟨t,e,v⟩ := g
  have a : collatzStep x = 2*T x := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr ho),T_odd ho]
  rcases t with _|(_|t)
  · exact Or.inl e
  · rw [Function.iterate_one] at e
    have p : T x = z/2 := by omega
    exact Or.inr (Or.inr ⟨0,p,fun j hj => by
      rw [show j = 0 by omega,Function.iterate_zero_apply];omega⟩)
  · have u : collatzStep^[2] x = T x := by
      rw [Function.iterate_succ_apply',Function.iterate_one,a]
      simp [collatzStep]
    right
    refine shortcut_target (t:=t) hz ?_ ?_
    · rwa [← u,← Function.iterate_add_apply]
    · intro j hj
      rw [← u,← Function.iterate_add_apply]
      exact hY.trans_lt (v _ (by omega))

noncomputable def guardedOdds (R z N : ℕ) :=
  (Icc 1 N).filter fun x => Odd x ∧ Guarded R z x

/-- Uniform in the sample size, including samples smaller than the target. -/
theorem guarded_odds (ε : ℝ) (he : 0 < ε) : ∃ R₀, ∀ R ≥ R₀, ∀ z > R, ∀ N,
    ((guardedOdds R z N).card : ℝ) ≤ ε*N := by
  obtain ⟨Y,h⟩ := single_target_units (ε/8) (by positivity)
  obtain ⟨M,hM⟩ := exists_nat_gt (2/ε)
  refine ⟨max (2*Y) M,fun R hR z hz N => ?_⟩
  let starter := (Icc 1 N).filter (· = z)
  have st : (starter.card:ℝ) ≤ (ε/2)*N := by
    by_cases p : z ≤ N
    · have l : (2:ℝ)/ε < N := hM.trans_le (Nat.cast_le.mpr (by omega))
      have c : starter ⊆ {z} := fun a ha => mem_singleton.mpr (mem_filter.mp ha).2
      have b : (starter.card:ℝ) ≤ 1 := by exact_mod_cast (card_le_card c).trans (card_singleton _).le
      linarith [(div_lt_iff₀ he).mp l]
    · have e : starter = ∅ := by
        refine filter_eq_empty_iff.mpr fun x m g => ?_
        exact p (g ▸ (mem_Icc.mp m).2)
      rw [e,card_empty,Nat.cast_zero];positivity
  let U := fun w => (Icc 1 (2*N)).filter fun y => ¬3 ∣ y ∧ Above Y w y
  let f := fun y : ℕ => (2*y-1)/3
  have sub : guardedOdds R z N ⊆ starter ∪ (U z ∪ U (z/2)).image f := by
    intro x hx
    obtain ⟨m,o,g⟩ := mem_filter.mp hx
    have v := T_odd o
    obtain ⟨a,b⟩ := mem_Icc.mp m
    have t : T x ∈ Icc 1 (2*N) := mem_Icc.mpr ⟨by omega,by omega⟩
    rcases first_odd_target (Y:=Y) o (by omega) (by omega) g with r | q
    · exact mem_union_left _ (mem_filter.mpr ⟨m,r⟩)
    refine mem_union_right _ (mem_image.mpr ⟨T x,?_,by dsimp [f];omega⟩)
    rcases q with u|u
    · exact mem_union_left _ (mem_filter.mpr ⟨t,by omega,u⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨t,by omega,u⟩)
  have b := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_image_le.trans (card_union_le ..)) _))
  have b' : ((guardedOdds R z N).card:ℝ) ≤
      starter.card + ((U z).card:ℝ) + (U (z/2)).card := by
    rw [add_assoc]
    exact_mod_cast b
  have h1 : ((U z).card:ℝ) ≤ ε/8*(2*N:ℕ) := h _ _
  have h2 : ((U (z/2)).card:ℝ) ≤ ε/8*(2*N:ℕ) := h _ _
  push_cast at h1 h2
  linarith


/-- Stripping one even step preserves a guarded visit to any later
target. If the high even target itself is the start, charge a multiple. -/
theorem split_twos (v u : ℕ) (g : Guarded R z (2^v*u)) :
    z ∣ 2^v*u ∨ Guarded R z u := by
  induction v with
  | zero => exact Or.inr (by simpa using g)
  | succ v ih =>
    rw [pow_succ', mul_assoc] at g ⊢
    obtain ⟨t,e,p⟩ := g
    cases t with
    | zero => exact Or.inl (dvd_of_eq e.symm)
    | succ t =>
      have f : collatzStep (2*(2^v*u)) = 2^v*u := by simp [collatzStep]
      rw [Function.iterate_succ_apply,f] at e
      have l : Guarded R z (2^v*u) := by
        refine ⟨t,e,fun j hj => ?_⟩
        have q := p (j+1) (by omega)
        rwa [Function.iterate_succ_apply,f] at q
      exact (ih l).imp_left (fun h => dvd_mul_of_dvd_right h _)

theorem multiple_bound (hz : 0 < z) :
    ((Icc 1 N).filter (z ∣ ·)).card * z ≤ N := by
  have b : ((Icc 1 N).filter (z ∣ ·)).card ≤ ((range N).filter (fun i => z ∣ i+1)).card := by
    refine card_le_card_of_injOn (fun x => x-1) ?_ ?_
    · intro x hx
      obtain ⟨m,d⟩ := mem_filter.mp hx
      obtain ⟨a,b⟩ := mem_Icc.mp m
      exact mem_filter.mpr ⟨mem_range.mpr (show x - 1 < N by omega),by rwa [Nat.sub_add_cancel a]⟩
    · intro x hx y hy e
      have a := (mem_Icc.mp (mem_filter.mp hx).1).1
      have a' := (mem_Icc.mp (mem_filter.mp hy).1).1
      dsimp at e
      omega
  rw [Nat.card_multiples] at b
  exact (Nat.le_div_iff_mul_le hz).mp b

/-- All starts, all high targets, every sample size. -/
theorem guarded_all (ε : ℝ) (he : 0 < ε) : ∃ R₀, ∀ R ≥ R₀, ∀ z > R, ∀ N,
    (((Icc 1 N).filter (Guarded R z)).card:ℝ) ≤ ε*N := by
  obtain ⟨Y,h⟩ := guarded_odds (ε/4) (by positivity)
  obtain ⟨M,hM⟩ := exists_nat_gt (2/ε)
  refine ⟨max Y M,fun R hR z hz N => ?_⟩
  let L := (Icc 1 N).filter (z ∣ ·)
  let U := fun v => (guardedOdds R z (N/2^v)).image (fun u => 2^v*u)
  have st : (L.card:ℝ) ≤ (ε/2)*N := by
    have l : (2:ℝ)/ε < z := hM.trans_le (Nat.cast_le.mpr (by omega))
    have c : (2:ℝ) ≤ ε*z := by linarith [(div_lt_iff₀ he).mp l]
    have b : (L.card:ℝ)*z ≤ N := by exact_mod_cast multiple_bound (by omega : 0 < z)
    linarith [mul_le_mul_of_nonneg_left b he.le,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg L.card)]
  have sub : (Icc 1 N).filter (Guarded R z) ⊆ L ∪ (range (N+1)).biUnion U := by
    intro x hx
    obtain ⟨m,g⟩ := mem_filter.mp hx
    obtain ⟨a,b⟩ := mem_Icc.mp m
    obtain ⟨v,u,o,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show x ≠ 0 by omega)
    rcases split_twos v u g with d | p
    · exact mem_union_left _ (mem_filter.mpr ⟨m,d⟩)
    have uv := o.pos
    have vv : v < 2^v := Nat.lt_two_pow_self
    have lt : v < N+1 := by nlinarith
    have ut : u ≤ N/2^v := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm])
    exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_range.mpr lt,mem_image.mpr
      ⟨u,mem_filter.mpr ⟨mem_Icc.mpr ⟨uv,ut⟩,o,p⟩,rfl⟩⟩)
  have b : (((Icc 1 N).filter (Guarded R z)).card:ℝ) ≤
      L.card + ∑ v ∈ range (N+1), ((U v).card : ℝ) := by
    exact_mod_cast (card_le_card sub).trans
      ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  have g : ∑ v ∈ range (N+1), (1/2:ℝ)^v ≤ 2 :=
    (summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq tsum_geometric_two
  have u : ∑ v ∈ range (N+1), ((U v).card:ℝ) ≤ (ε/4*N)*2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left g (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    have w : ((N/2^v:ℕ):ℝ) ≤ N/(2:ℝ)^v := Nat.cast_div_le.trans (le_of_eq (by push_cast;rfl))
    refine le_trans (Nat.cast_le.mpr card_image_le) ((h R (by omega) z hz (N/2^v)).trans ?_)
    refine (mul_le_mul_of_nonneg_left w (by positivity)).trans (le_of_eq ?_)
    rw [one_div_pow]; ring
  linarith

end CollatzConjecture.Ceiling

/-!
# The first odd landing as a label

Its value survives all doublings and all shortcut steps above the floor.
An exact finite identity recovers the contribution of the odd starts.
-/

namespace CollatzConjecture.Ceiling
open TaoDensity InvariantDensity Filter Topology Finset
open scoped Classical

variable {R x a : ℕ}

theorem cell_iff : firstOddLanding R x = some a ↔
    ∃ t, collatzStep^[t] x = a ∧ a ≤ R ∧ Odd a ∧
      ∀ i < t, ¬ (collatzStep^[i] x ≤ R ∧ Odd (collatzStep^[i] x)) := by
  by_cases h : ∃ t, collatzStep^[t] x ≤ R ∧ Odd (collatzStep^[t] x)
  · simp only [firstOddLanding,dite_eq_left h,Option.some.injEq]
    constructor
    · rintro rfl
      obtain ⟨l,o⟩ := Nat.find_spec h
      exact ⟨_,rfl,l,o,fun _ hi => Nat.find_min h hi⟩
    · rintro ⟨t,rfl,l,o,q⟩
      have eq : Nat.find h = t := le_antisymm (Nat.find_min' h ⟨l,o⟩)
        (le_of_not_gt fun lt => q _ lt (Nat.find_spec h))
      rw [eq]
  · simp only [firstOddLanding,dite_eq_right h]
    exact ⟨by simp,fun ⟨t,e,l,o,_⟩ => (h ⟨t,by rw [e];exact ⟨l,o⟩⟩).elim⟩

theorem cell_step (h : ¬ (x ≤ R ∧ Odd x)) :
    firstOddLanding R (collatzStep x) = some a ↔ firstOddLanding R x = some a := by
  rw [cell_iff,cell_iff]
  constructor
  · rintro ⟨t,e,l,o,q⟩
    refine ⟨t+1,by rwa [Function.iterate_succ_apply],l,o,fun i hi => ?_⟩
    cases i with
    | zero => exact h
    | succ i => rw [Function.iterate_succ_apply];exact q _ (by omega)
  · rintro ⟨t,e,l,o,q⟩
    cases t with
    | zero =>
      have u : x = a := e
      exact (h (u.symm ▸ (show a ≤ R ∧ Odd a from ⟨l,o⟩))).elim
    | succ t =>
      refine ⟨t,by rwa [Function.iterate_succ_apply] at e,l,o,fun i hi => ?_⟩
      have b := q (i+1) (by omega)
      rwa [Function.iterate_succ_apply] at b

theorem cell_double (x : ℕ) :
    firstOddLanding R (2*x) = some a ↔ firstOddLanding R x = some a := by
  have b := cell_step (x:=2*x) (R:=R) (a:=a) (by simp)
  rw [show collatzStep (2*x) = x by simp [collatzStep]] at b
  exact b.symm

theorem cell_late (hx : R < x) :
    firstOddLanding R (T x) = some a ↔ firstOddLanding R x = some a := by
  rcases Nat.even_or_odd x with ⟨y,e⟩ | o
  · rw [e,← two_mul,T_even]
    exact (cell_double y).symm
  have p := cell_step (x:=x) (R:=R) (a:=a) (by omega)
  rw [show collatzStep x = 2*T x by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o),T_odd o],cell_double] at p
  exact p

noncomputable def flagOf (P : ℕ → Prop) (n : ℕ) : ℝ := if P n then 1 else 0

theorem odd_sum (P : ℕ → Prop) (e2 : ∀ x, P (2*x) ↔ P x) (N : ℕ) :
    (((range N).filter fun j => Odd (j+1) ∧ P (j+1)).card:ℝ) =
    (∑ x ∈ range (N+1), flagOf P x) - ∑ x ∈ range (N/2+1), flagOf P x := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [range_add_one,filter_insert, sum_range_succ _ (n+1)]
    rcases Nat.even_or_odd n with ⟨k,e⟩|⟨k,e⟩
    · have a : Odd (n+1) := by rw [e,← two_mul];exact odd_two_mul_add_one k
      rw [show (n+1)/2+1 = n/2+1 by omega]
      by_cases h : P (n+1)
      · rw [ite_eq_left ⟨a,h⟩,card_insert_of_notMem (by simp),Nat.cast_add,Nat.cast_one,ih,
          show flagOf P (n+1) = 1 from ite_eq_left h]
        ring
      rw [ite_eq_right (by tauto),show flagOf P (n+1) = 0 from ite_eq_right h,add_zero,ih]
    · have a : ¬ Odd (n+1) := by rw [show n+1 = 2*(k+1) by omega];simp
      have b : flagOf P (n+1) = flagOf P (n/2+1) := by
        rw [show n+1 = 2*(n/2+1) by omega]
        exact if_congr (e2 _) rfl rfl
      rw [ite_eq_right (by tauto),ih,show (n+1)/2+1 = n/2+1+1 by omega,
        sum_range_succ _ (n/2+1),b]
      ring

end CollatzConjecture.Ceiling

/-!
# Fixed shifts for a label that is invariant only above a floor

The fixed-time extraction adapts the last step of jtsonis's MergingTheorem
(4c3b647bf113). The discrepancy proof follows InvariantDensity. We discard
the bounded initial interval where an arm could hit the floor too soon.
-/

namespace CollatzConjecture.Ceiling
open MergingTheorem NeighbourSlopeWalk AdjacentMergeFraction TaoDensity InvariantDensity
open Filter Topology
open scoped Classical

def MeetAt (k u x : ℕ) : Prop := shortcutStep^[k] x = shortcutStep^[k] (x+u)

lemma witness_time {u k r : ℕ} (h : state u k r = (0, 0)) (n : ℕ) : 
    MeetAt k u (2 ^ k * n + r) := by
  have key : odds k r = odds k (r + u) ∧ shortcutStep^[k] r = shortcutStep^[k] (r + u) := by
    unfold state stt nrm at h
    split_ifs at h with h1 h2 h2
    · have e : odds k r = odds k (r + u) := by omega
      refine ⟨e, ?_⟩
      have := (Prod.mk.inj h).2
      rw [h2, pow_zero, one_mul, abs_eq_zero] at this
      omega
    · exact absurd (Prod.mk.inj h).1 h2
    · omega
    · exact absurd (Prod.mk.inj h).1 h2
  unfold MeetAt
  rw [show 2 ^ k * n + r + u = r + u + 2 ^ k * n by ring, add_comm (2 ^ k * n),
    (iterate_shift k r n).2, (iterate_shift k (r + u) n).2, key.1, key.2]

theorem merged_by_fixed_time (u : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ k N0 : ℕ, ∀ N, N0 ≤ N →
    (((Finset.range N).filter fun x => ¬ MeetAt k u x).card : ℝ) ≤ ε * N := by
  obtain ⟨k, hk⟩ : ∃ k, pr k (0, (u : ℤ)) < ε / 2 := by
    have := lim_tendsto (0, (u : ℤ))
    rw [lim_eq_zero] at this
    exact (this.eventually (gt_mem_nhds (half_pos hε))).exists
  set R := (Finset.range (2 ^ k)).filter fun r => state u k r = (0, 0)
  have hR : (1 - ε / 2) * 2 ^ k ≤ (R.card : ℝ) := by
    have h1 := sum_state u k 0
    rw [zero_add] at h1
    have h2 : ∑ r ∈ Finset.range (2 ^ k), pr 0 (state u k r) =
        (((Finset.range (2 ^ k)).filter fun r => ¬ state u k r = (0, 0)).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun r _ => by unfold pr; split_ifs <;> simp_all
    have h3 := Finset.card_filter_add_card_filter_not (s := Finset.range (2 ^ k))
      fun r => state u k r = (0, 0)
    rw [Finset.card_range] at h3
    have h4 : (R.card : ℝ) +
        ((Finset.range (2 ^ k)).filter fun r => ¬ state u k r = (0, 0)).card = 2 ^ k := by
      exact_mod_cast h3
    have p : (0 : ℝ) < 2 ^ k := by positivity
    rw [h2] at h1
    nlinarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * 2 ^ k / ε)
  refine ⟨k,N0, fun N hN => ?_⟩
  have c := card_ge (MeetAt k u) (2 ^ k) R
    (fun r hr => Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    (fun r hr n => witness_time (Finset.mem_filter.mp hr).2 n) N
  have s := Finset.card_filter_add_card_filter_not (s := Finset.range N) (MeetAt k u)
  rw [Finset.card_range] at s
  have d : N < 2 ^ k * (N / 2 ^ k + 1) := Nat.lt_mul_div_succ N (by positivity)
  have c' : (R.card : ℝ) * (N / 2 ^ k : ℕ) ≤ ((Finset.range N).filter (MeetAt k u)).card := by
    exact_mod_cast c
  have s' : (((Finset.range N).filter (MeetAt k u)).card : ℝ) +
      ((Finset.range N).filter fun x => ¬ MeetAt k u x).card = N := by exact_mod_cast s
  have d' : (N : ℝ) < 2 ^ k * ((N / 2 ^ k : ℕ) + 1) := by exact_mod_cast d
  have q : (2 : ℝ) ^ k * (N / 2 ^ k : ℕ) ≤ N := by exact_mod_cast Nat.mul_div_le N (2 ^ k)
  have e : 2 * 2 ^ k < ε * N := by
    have : (N0 : ℝ) ≤ N := by exact_mod_cast hN
    have := hN0.trans_le this
    rwa [div_lt_iff₀ hε, mul_comm (N : ℝ)] at this
  have m := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α := ℝ) (N / 2 ^ k))
  have m2 := mul_le_mul_of_nonneg_left q (half_pos hε).le
  nlinarith

/-- Eventual invariance is enough for any fixed shift. -/
theorem late_shift {f : ℕ → ℝ} (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1) (R : ℕ)
    (late : ∀ x > R, f (T x) = f x) (u : ℕ) : Tendsto (dis f u) atTop (𝓝 0) := by
  have it : ∀ k x : ℕ, 2^k*R < x → f (shortcutStep^[k] x) = f x := by
    intro k
    induction k with
    | zero => intro x _;rfl
    | succ k ih =>
      intro x hx
      have l : x ≤ 2*T x := by
        rcases Nat.even_or_odd x with ⟨v,hv⟩ | ho
        · rw [hv,← two_mul,T_even]
        · rw [T_odd ho];omega
      rw [pow_succ',mul_assoc] at hx
      have b : R ≤ 2^k*R := Nat.le_mul_of_pos_left _ (by positivity)
      rw [Function.iterate_succ_apply,ih (shortcutStep x) (show 2^k*R < T x by omega)]
      exact late _ (by omega)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k,N0,h⟩ := merged_by_fixed_time u (ε/4) (by positivity)
  let a := 2^k * R + 1
  obtain ⟨B,hB⟩ := exists_nat_gt ((a:ℝ)/(ε/4))
  refine ⟨max N0 (B+1),fun N hN => ?_⟩
  have N1 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have nn : 0 ≤ dis f u N := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) N1.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg nn, dis, div_lt_iff₀ N1]
  have ba : (a:ℝ) < ε/4*N := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp (hB.trans_le (Nat.cast_le.mpr (by omega)))
  have err : (((Finset.range N).filter (· < a)).card:ℝ) ≤ a := by
    exact_mod_cast (Finset.card_le_card (t:=Finset.range a)
      (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)).trans (Finset.card_range a).le
  have bound : ∑ x ∈ Finset.range N, |f (x+u) - f x| ≤
      (((Finset.range N).filter fun x => ¬ MeetAt k u x).card:ℝ) +
      ((Finset.range N).filter (· < a)).card := by
    rw [Finset.card_filter,Finset.card_filter,Nat.cast_sum,Nat.cast_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have d : |f (x+u) - f x| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [f0 x, f1 x, f0 (x+u), f1 (x+u)]
    by_cases c : x < a
    · rw [ite_eq_left c,Nat.cast_one]
      exact d.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    by_cases m : MeetAt k u x
    · have h : 2^k*R < x := by dsimp [a] at c;omega
      unfold MeetAt at m
      rw [← it k (x+u) (by omega), ← m, it k x h, sub_self, abs_zero]
      positivity
    rw [ite_eq_left m,Nat.cast_one]
    exact d.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  linarith [h N (by omega),mul_pos hε N1]

end CollatzConjecture.Ceiling

/-!
# The boundary correction for a label that changes at finitely many odd inputs

Adapted from jtsonis's InvariantDensity.lean. Doubling invariance is
exact. Each exceptional odd edge contributes to a finite correction,
which survives in the flux but vanishes in a normalized dilation.
-/

namespace CollatzConjecture.Ceiling
open TaoDensity InvariantDensity Filter Topology

noncomputable def diff3 (f : ℕ → ℝ) (s : ℕ) := f (3*s+2) - f (2*s+1)

noncomputable def correction (f : ℕ → ℝ) (s : ℕ) := diff3 f s * H (2*s+1)

lemma amended_flux (f : ℕ → ℝ) (e2 : ∀ x, f (2*x) = f x) (M : ℕ) :
    (∑ x ∈ Finset.range (6 * M), f x * D x) + (∑ s ∈ Finset.range (2*M), correction f s) =
      ∑ j ∈ Finset.Ico (2 * M) (3 * M), f (2 * j + 1) * H (2 * j + 1) -
        ∑ j ∈ Finset.Ico (3 * M) (6 * M), f (2 * j) * H (2 * j) := by
  have a : ∑ x ∈ Finset.range (6 * M), f x * D x =
      ∑ x ∈ Finset.range (6 * M), f x * H x - ∑ x ∈ Finset.range (6 * M), f (2 * x) * H (2 * x) -
        ∑ x ∈ Finset.range (6 * M), (if x % 3 = 2 then f x * H ((2 * x - 1) / 3) else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [e2]; unfold D; split_ifs <;> ring
  have b : ∑ x ∈ Finset.range (6 * M), f x * H x = ∑ s ∈ Finset.range (3 * M), f (2 * s) * H (2 * s) +
      ∑ s ∈ Finset.range (3 * M), f (2 * s + 1) * H (2 * s + 1) := by
    rw [show 6 * M = 2 * (3 * M) by ring, sum_two_mul, Finset.sum_add_distrib]
  have c : ∑ x ∈ Finset.range (6 * M), (if x % 3 = 2 then f x * H ((2 * x - 1) / 3) else 0) =
      (∑ s ∈ Finset.range (2 * M), f (2 * s + 1) * H (2 * s + 1)) +
        ∑ s ∈ Finset.range (2*M), correction f s := by
    rw [show 6 * M = 3 * (2 * M) by ring, sum_three_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show (2 * (3 * s + 2) - 1) / 3 = 2 * s + 1 by omega]
    unfold correction diff3
    ring
  rw [a, b, c, ← Finset.sum_range_add_sum_Ico (fun s => f (2 * s + 1) * H (2 * s + 1)) (show 2 * M ≤ 3 * M by omega),
    ← Finset.sum_range_add_sum_Ico (fun x => f (2 * x) * H (2 * x)) (show 3 * M ≤ 6 * M by omega)]
  ring

lemma almost_three {f : ℕ → ℝ} (hs : Tendsto (dis f 1) atTop (𝓝 0)) (e2 : ∀ x, f (2 * x) = f x)
    :
    Tendsto (fun n => Av f (3 * n) - (∑ s ∈ Finset.range n, (f s + diff3 f s))/n) atTop (𝓝 0) := by
  have t := ((hs.comp (tendsto_mul_nat (c := 3) three_pos)).const_mul 2).add
    ((hs.comp (tendsto_mul_nat (c := 2) two_pos)).const_mul 2)
  rw [mul_zero, add_zero] at t
  refine squeeze_zero_norm (fun n => ?_) t
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Av, dis]
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, dis, Av, Real.norm_eq_abs]
  push_cast
  have k : ∀ s : ℝ, s / (3 * n) - (∑ x ∈ Finset.range n, (f x + diff3 f x)) / n =
      (s - 3 * ∑ x ∈ Finset.range n, (f x + diff3 f x)) / (3 * n) := fun s => by field_simp
  have k' : ∀ s t : ℝ, 2 * (s / (3 * n)) + 2 * (t / (2 * n)) = (2 * s + 3 * t) / (3 * n) :=
    fun s t => by field_simp
  rw [k, k', abs_div, abs_of_pos (show (0 : ℝ) < 3 * n by positivity)]
  gcongr
  have two : ∀ g : ℕ → ℝ, ∑ r ∈ Finset.range (2 * n), g r =
      ∑ s ∈ Finset.range n, (g (2 * s) + g (2 * s + 1)) := fun g => by
    clear * - ; induction n with
    | zero => simp
    | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
  have three : ∀ g : ℕ → ℝ, ∑ r ∈ Finset.range (3 * n), g r =
      ∑ s ∈ Finset.range n, (g (3 * s) + g (3 * s + 1) + g (3 * s + 2)) := fun g => by
    clear * - ; induction n with
    | zero => simp
    | succ n ih => rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
  rw [three, three, two, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have a1 := abs_le.mp (le_refl |f (3 * s + 1) - f (3 * s)|)
  have a2 := abs_le.mp (le_refl |f (3 * s + 2) - f (3 * s + 1)|)
  have a3 := abs_nonneg (f (3 * s + 2 + 1) - f (3 * s + 2))
  have a4 := abs_le.mp (le_refl |f (2 * s + 1) - f (2 * s)|)
  have a5 := abs_nonneg (f (2 * s + 1 + 1) - f (2 * s + 1))
  unfold diff3
  have a7 := e2 s
  rw [show 3 * s + 1 + 1 = 3 * s + 2 from rfl]
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a4.1, a4.2]

lemma finite_defect {g : ℕ → ℝ} {a n : ℕ} (h : ∀ i ≥ a, g i = 0) (hn : a ≤ n) :
    ∑ i ∈ Finset.range n, g i = ∑ i ∈ Finset.range a, g i := by
  rw [← Finset.sum_range_add_sum_Ico g hn]
  rw [Finset.sum_eq_zero (s:=Finset.Ico a n) (fun i hi => h i (Finset.mem_Ico.mp hi).1),add_zero]

theorem late_three {f : ℕ → ℝ} (hs : Tendsto (dis f 1) atTop (𝓝 0)) (e2 : ∀ x, f (2*x) = f x)
    {R : ℕ} (e3 : ∀ s ≥ R, diff3 f s = 0) :
    Tendsto (fun n => Av f (3*n) - Av f n) atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range R, diff3 f i) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have q := (almost_three hs e2).add t
  rw [zero_add] at q
  refine q.congr' ?_
  filter_upwards [eventually_ge_atTop R] with n hn
  rw [Finset.sum_add_distrib,finite_defect e3 hn,add_div]
  unfold Av
  ring

end CollatzConjecture.Ceiling

/-!
# A mean for functions that respect every doubling and every sufficiently high odd step

Adapted from the last two steps of jtsonis's InvariantDensity proof.
The functions needed here can change at low odd starts. Their finite
boundary term enters the limit through amended_flux.
-/

namespace CollatzConjecture.Ceiling
open TaoDensity InvariantDensity Filter Topology

lemma corrected_limit {f : ℕ → ℝ} (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1)
    (e2 : ∀ x, f (2*x) = f x) {R : ℕ} (e3 : ∀ s ≥ R, diff3 f s = 0)
    (hd : ∀ u, Tendsto (dis f u) atTop (𝓝 0)) : ∃ σ, Tendsto (fun M : ℕ =>
      Av f M * (∑ j ∈ Finset.Ico (2 * M) (3 * M), 1 / (j : ℝ) -
        ∑ j ∈ Finset.Ico (3 * M) (6 * M), 1 / (j : ℝ))) atTop (𝓝 σ) := by
  obtain ⟨σ, hσ⟩ := fD_tendsto f f0 f1
  have c : ∀ s ≥ R, correction f s = 0 := by
    intro s hs
    rw [correction,e3 s hs,zero_mul]
  have F := (hσ.comp (tendsto_mul_nat (c := 6) (by norm_num))).add_const
    (∑ s ∈ Finset.range R, correction f s)
  have w1 := window f0 f1 e2 hd (a := 2) (b := 3) (e := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl
  have w2 := window f0 f1 e2 hd (a := 3) (b := 6) (e := 0) (by norm_num) (by norm_num) (by norm_num)
    zero_le_one
  have g := (F.sub (w1.sub w2)).const_mul 2
  have ab : Tendsto (fun M : ℕ => (∑ j ∈ Finset.Ico (2 * M) (3 * M), f j / j -
      ∑ j ∈ Finset.Ico (3 * M) (6 * M), f j / j) - Av f M * (∑ j ∈ Finset.Ico (2 * M) (3 * M), 1 / (j : ℝ) -
        ∑ j ∈ Finset.Ico (3 * M) (6 * M), 1 / (j : ℝ))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [near f0 f1 ⟨two_pos, dil_two (hd 1) e2⟩ ⟨three_pos, late_three (hd 1) e2 e3⟩
      (ε / 17) (by positivity), eventually_gt_atTop 0] with M hM M0
    have a1 := abel (Av f M) (ε / 17) M (2 * M) (3 * M) M0 (by omega) (by omega) (by omega) hM
    have a2 := abel (Av f M) (ε / 17) M (3 * M) (6 * M) M0 (by omega) (by omega) (by omega) hM
    rw [Real.dist_eq, sub_zero, abs_lt]
    rw [abs_le] at a1 a2
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  refine ⟨_, (g.sub ab).congr' ?_⟩
  filter_upwards [eventually_ge_atTop R] with M hM
  simp only [Function.comp, add_zero]
  rw [← finite_defect c (by omega : R ≤ 2*M),amended_flux f e2 M]
  ring

theorem eventual_mean {f : ℕ → ℝ} (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1)
    (e2 : ∀ x, f (2*x) = f x) (R : ℕ) (late : ∀ x > R, f (T x) = f x) : ∃ d, Tendsto (Av f) atTop (𝓝 d) := by
  have e3 : ∀ s ≥ R, diff3 f s = 0 := by
    intro s hs
    have := T_odd (odd_two_mul_add_one s)
    rw [diff3,← late (2*s+1) (by omega),show T (2*s+1) = 3*s+2 by omega,sub_self]
  obtain ⟨σ,hσ⟩ := corrected_limit f0 f1 e2 e3 (late_shift f0 f1 R late)
  obtain ⟨τ, hτ⟩ := flux_limit (f := fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun _ => rfl) (fun u => by
      have : dis (fun _ => (1 : ℝ)) u = fun _ => 0 := by funext n; simp [dis]
      rw [this]; exact tendsto_const_nhds)
  have one : ∀ᶠ M : ℕ in atTop, Av (fun _ => 1) M = 1 := by
    filter_upwards [eventually_gt_atTop 0] with M hM
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    simp [Av, this]
  have hc : Tendsto (fun M : ℕ => ∑ j ∈ Finset.Ico (2 * M) (3 * M), 1 / (j : ℝ) -
        ∑ j ∈ Finset.Ico (3 * M) (6 * M), 1 / (j : ℝ)) atTop (𝓝 τ) :=
    hτ.congr' (by filter_upwards [one] with M hM; rw [hM, one_mul])
  have τ0 : τ ≠ 0 := by
    have := le_of_tendsto hc (by filter_upwards [eventually_gt_atTop 0] with M hM using harm_const hM)
    linarith
  refine ⟨σ / τ, (hσ.div hc τ0).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with M hM
  exact mul_div_cancel_right₀ _ ((harm_const hM).trans_lt (by norm_num)).ne

end CollatzConjecture.Ceiling

/-!
# Convergence of the physical first odd landing cells

The denominator here is the total number of positive starts, as in
the ledger. The odd indices contribute half of the full density.
-/

namespace CollatzConjecture.Ceiling
open TaoDensity InvariantDensity Filter Topology Finset
open scoped Classical

lemma scaled_length (c : ℕ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => ((n/c+1 : ℕ):ℝ)/n) atTop (𝓝 ((1:ℝ)/c)) := by
  have t : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have q := t.const_add ((1:ℝ)/c)
  rw [add_zero] at q
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds q ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_div_iff₀ (by exact_mod_cast hc) (by exact_mod_cast hn),one_mul,mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ n hc).le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have r : 0 < (n:ℝ) := by exact_mod_cast hn
    have b : ((n/c:ℕ):ℝ) ≤ n/(c:ℝ) := Nat.cast_div_le
    push_cast
    rw [add_div]
    refine add_le_add_left ?_ _
    exact (div_le_div_of_nonneg_right b r.le).trans (le_of_eq (by field_simp))

lemma scaled_sum {f : ℕ → ℝ} {d : ℝ} (hd : Tendsto (Av f) atTop (𝓝 d)) (c : ℕ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (∑ i ∈ range (n/c+1), f i) / n) atTop (𝓝 (d*(1/c))) := by
  have a : Tendsto (fun n : ℕ => n/c+1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b*c)] with n hn
    exact (Nat.le_div_iff_mul_le hc |>.mpr hn).trans (Nat.le_succ _)
  refine ((hd.comp a).mul (scaled_length c hc)).congr (fun n => ?_)
  simp only [Function.comp_apply,Av]
  have p : ((n/c+1:ℕ):ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc,div_mul_cancel₀ _ p]

theorem odd_limit {P : ℕ → Prop} (e2 : ∀ x, P (2*x) ↔ P x) (R : ℕ)
    (late : ∀ x > R, P (T x) ↔ P x) :
    ∃ d : ℝ, Tendsto (positiveStartsFraction P) atTop (𝓝 d) ∧
      Tendsto (positiveStartsFraction (fun x => Odd x ∧ P x)) atTop (𝓝 (d/2)) := by
  obtain ⟨d,h⟩ := eventual_mean (f:=flagOf P)
    (fun x => ite_nonneg zero_le_one le_rfl) (fun x => ite_le_one le_rfl zero_le_one)
    (fun x => if_congr (e2 x) rfl rfl) R (fun x hx => if_congr (late x hx) rfl rfl)
  have a := scaled_sum h 1 (by decide)
  simp only [Nat.div_one,Nat.cast_one,div_one,mul_one] at a
  refine ⟨d,?_,?_⟩
  · have c : Tendsto (fun n : ℕ => flagOf P 0 / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have q := a.sub c
    rw [sub_zero] at q
    refine q.congr (fun n => ?_)
    rw [← sub_div,sum_range_succ',add_sub_cancel_right]
    unfold positiveStartsFraction flagOf
    rw [sum_boole]
  · have b := a.sub (scaled_sum h 2 (by decide))
    rw [show d-d*(1/((2:ℕ):ℝ)) = d/2 by push_cast;ring] at b
    refine b.congr (fun n => ?_)
    rw [← sub_div,← odd_sum P e2]
    unfold positiveStartsFraction
    congr 4

theorem landing_limits :
    ∃ w : ℕ → ℕ → ℝ, ∀ R a,
      Tendsto (positiveStartsFraction (fun x => Odd x ∧ firstOddLanding R x = some a))
        atTop (𝓝 (w R a)) := by
  have h (R a : ℕ) := odd_limit (P:=fun x => firstOddLanding R x = some a)
    cell_double R (fun _ hx => cell_late hx)
  choose d _ u using h
  exact ⟨fun R a => d R a/2,u⟩

end CollatzConjecture.Ceiling

/-!
# Discharging both inputs to the ledger's uniform odd-target theorem

The target may vary with the sample. This answers the analytic inputs in
UniformRawExitDensity (Anton Shakov, n-313ff7c0cc). It does not bound
what a moving target inherits along a possible escaping ray.
-/

namespace CollatzConjecture.Ceiling
open Filter Topology Finset
open scoped Classical

variable {R z x : ℕ}

theorem before_guarded (hz : R < z) :
    reachesTargetBeforeLow R z x ↔ Guarded R z x := by
  constructor
  · rintro ⟨t,e,v⟩
    refine ⟨t,e,fun i hi => ?_⟩
    by_contra! h
    have low (j : ℕ) (hj : i ≤ j) : j ≤ t → collatzStep^[j] x ≤ R := by
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => h
      | succ j _ ih =>
        intro u
        have b := ih (by omega)
        have ev : Even (collatzStep^[j] x) :=
          Nat.not_odd_iff_even.mp fun o => v j (by omega) ⟨b,o⟩
        rw [Function.iterate_succ_apply',collatzStep,ite_eq_left ev]
        omega
    exact hz.not_ge (e ▸ low t hi le_rfl)
  · rintro ⟨t,e,v⟩
    exact ⟨t,e,fun i hi p => (v i hi).not_ge p.1⟩

theorem before_all (ε : ℝ) (he : 0 < ε) : ∃ R₀, ∀ R ≥ R₀, ∀ z > R, ∀ X,
    positiveStartsFraction (reachesTargetBeforeLow R z) X ≤ ε := by
  obtain ⟨R₀,h⟩ := guarded_all ε he
  refine ⟨R₀,fun R hr z hz X => ?_⟩
  rcases Nat.eq_zero_or_pos X with rfl | hp
  · simpa [positiveStartsFraction] using he.le
  unfold positiveStartsFraction
  rw [div_le_iff₀ (by exact_mod_cast hp)]
  refine (Nat.cast_le.mpr (card_le_card_of_injOn (·+1) ?_ ?_)).trans (h R hr z hz X)
  · intro j hj
    obtain ⟨m,q⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp m⟩,(before_guarded hz).mp q⟩
  · exact fun _ _ _ _ e => Nat.succ.inj e

/-- The exact before-low input to UniformRawExitDensity. -/
theorem before_input (e : ℝ) (he : 0 < e) : ∃ R M : ℕ, ∀ X z, M ≤ X → M ≤ z → Odd z →
    oddBeforeLowFraction R z X ≤ e := by
  obtain ⟨R,p⟩ := before_all e he
  exact ⟨R,R+1,fun X z _ hz _ => (positiveStartsFraction_mono
    (fun _ q => q.2) X).trans (p R le_rfl z hz X)⟩

/-- No external limit or before-landing estimate is assumed. -/
theorem uniform_odd_ancestors : ∃ w : ℕ → ℕ → ℝ,
    (∀ R a, Tendsto (oddLandingCellFraction R a) atTop (𝓝 (w R a))) ∧
    (∀ e : ℝ, 0 < e → ∀ᶠ X in atTop, ∀ z, Odd z →
      |oddPredecessorFraction z X - oddLandingLimitSum w z z| < e) ∧
    (∀ y, ∀ e : ℝ, 0 < e → ∀ᶠ z in atTop, Odd z → reachesTarget y z →
      oddLandingLimitSum w z z ≤ e) := by
  obtain ⟨w,h⟩ := landing_limits
  exact ⟨w,h,oddPredecessorFraction_uniform_tendsto_of_beforeLow w h before_input,
    oddLandingLimitSum_tends_to_zero_on_high_prehistory w h before_input⟩

theorem high_prehistory (y : ℕ) :
    ∀ e : ℝ, 0 < e → ∃ M : ℕ, ∀ X z, M ≤ X → M ≤ z → Odd z → reachesTarget y z →
      oddPredecessorFraction z X ≤ e :=
  oddPredecessorFraction_small_on_high_prehistory before_input y

end CollatzConjecture.Ceiling
