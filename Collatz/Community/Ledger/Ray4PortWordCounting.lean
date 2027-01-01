import Mathlib

namespace CollatzConjecture.Ray4PortWordCounting

/-- The word numerator `c_w = ∑_{k} 3^{o-1-k} · 2^{j_k}` for a list of odd-step
positions, defined by peeling the first position. -/
def cw : List ℕ → ℕ
  | [] => 0
  | j :: js => 3 ^ js.length * 2 ^ j + cw js

theorem cw_nil : cw [] = 0 := rfl

theorem cw_cons (j : ℕ) (js : List ℕ) :
    cw (j :: js) = 3 ^ js.length * 2 ^ j + cw js := rfl

/-- Every tail term is divisible by `2^{j+1}` when all tail positions exceed `j`. -/
theorem two_pow_succ_dvd_cw {j : ℕ} {l : List ℕ} (h : ∀ x ∈ l, j < x) :
    2 ^ (j + 1) ∣ cw l := by
  induction l with
  | nil => exact dvd_zero _
  | cons x xs ih =>
    have hx : j < x := h x (by simp)
    have hxs : ∀ y ∈ xs, j < y := fun y hy => h y (by simp [hy])
    rw [cw_cons]
    exact dvd_add ((pow_dvd_pow 2 hx).mul_left _) (ih hxs)

/-- `cw (j :: js) = 2^j * (odd)` when the whole list is strictly increasing. -/
theorem cw_cons_eq_two_pow_mul_odd {j : ℕ} {js : List ℕ}
    (h : List.Pairwise (· < ·) (j :: js)) :
    ∃ m, Odd m ∧ cw (j :: js) = 2 ^ j * m := by
  have hhead : ∀ x ∈ js, j < x := (List.pairwise_cons.mp h).1
  obtain ⟨t, ht⟩ := two_pow_succ_dvd_cw hhead
  refine ⟨3 ^ js.length + 2 * t, ?_, ?_⟩
  · exact Odd.add_even (Odd.pow (⟨1, rfl⟩ : Odd (3 : ℕ))) ⟨t, by ring⟩
  · rw [cw_cons, ht, pow_succ]
    ring

/-- Powers of two times odd factors are uniquely determined by their product. -/
theorem eq_and_eq_of_two_pow_mul_odd_eq {a b u v : ℕ} (hu : Odd u) (hv : Odd v)
    (h : 2 ^ a * u = 2 ^ b * v) : a = b ∧ u = v := by
  have key : ∀ {a b u v : ℕ}, a ≤ b → Odd u → Odd v → 2 ^ a * u = 2 ^ b * v →
      a = b ∧ u = v := by
    intro a b u v hab hu hv h
    obtain ⟨k, rfl⟩ := Nat.le.dest hab
    rw [pow_add, mul_assoc] at h
    have h2 : u = 2 ^ k * v := mul_left_cancel₀ (by positivity) h
    have hk : k = 0 := by
      by_contra hk0
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hev : Even (2 ^ (k' + 1) * v) := ⟨2 ^ k' * v, by rw [pow_succ]; ring⟩
      have hne : ¬ Even u := by
        obtain ⟨t, ht⟩ := hu
        rintro ⟨s, hs⟩
        omega
      exact hne (h2 ▸ hev)
    subst hk
    simp only [pow_zero, one_mul] at h2
    exact ⟨rfl, h2⟩
  rcases le_total a b with hab | hab
  · exact key hab hu hv h
  · have h' := key hab hv hu h.symm
    exact ⟨h'.1.symm, h'.2.symm⟩

/-- Recoverability at the head: equality of `cw` at the same length forces equal
tails recursively, hence equal position lists. -/
theorem cw_inj_of_pairwise : ∀ {l₁ l₂ : List ℕ},
    List.Pairwise (· < ·) l₁ → List.Pairwise (· < ·) l₂ → l₁.length = l₂.length →
    cw l₁ = cw l₂ → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hlen _
    have : l₂ = [] := List.length_eq_zero_iff.mp hlen.symm
    subst this
    rfl
  | cons j js ih =>
    intro l₂ h₁ h₂ hlen h
    cases l₂ with
    | nil => simp at hlen
    | cons j' js' =>
      have hlen' : js.length = js'.length := by
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        exact hlen
      have hp₁ := List.pairwise_cons.mp h₁
      have hp₂ := List.pairwise_cons.mp h₂
      rw [cw_cons, cw_cons, hlen'] at h
      obtain ⟨s, hs⟩ := two_pow_succ_dvd_cw hp₁.1
      obtain ⟨t, ht⟩ := two_pow_succ_dvd_cw hp₂.1
      have hodd₁ : Odd (3 ^ js'.length + 2 * s) :=
        Odd.add_even (Odd.pow (⟨1, rfl⟩ : Odd (3 : ℕ))) ⟨s, by ring⟩
      have hodd₂ : Odd (3 ^ js'.length + 2 * t) :=
        Odd.add_even (Odd.pow (⟨1, rfl⟩ : Odd (3 : ℕ))) ⟨t, by ring⟩
      have heq : 3 ^ js'.length * 2 ^ j + 2 ^ (j + 1) * s
          = 3 ^ js'.length * 2 ^ j' + 2 ^ (j' + 1) * t := by
        rw [← hs, ← ht]; exact h
      have heq' : 2 ^ j * (3 ^ js'.length + 2 * s)
          = 2 ^ j' * (3 ^ js'.length + 2 * t) := by
        have e1 : 3 ^ js'.length * 2 ^ j + 2 ^ (j + 1) * s
            = 2 ^ j * (3 ^ js'.length + 2 * s) := by rw [pow_succ]; ring
        have e2 : 3 ^ js'.length * 2 ^ j' + 2 ^ (j' + 1) * t
            = 2 ^ j' * (3 ^ js'.length + 2 * t) := by rw [pow_succ]; ring
        rw [← e1, ← e2]; exact heq
      obtain ⟨hjj, hst⟩ := eq_and_eq_of_two_pow_mul_odd_eq hodd₁ hodd₂ heq'
      have hcw : cw js = cw js' := by
        have hst : s = t := by
          rw [hjj] at heq'
          have h2 := mul_left_cancel₀ (by positivity) heq'
          omega
        rw [hs, ht, hjj, hst]
      have htail : js = js' := ih hp₁.2 hp₂.2 hlen' hcw
      rw [hjj, htail]

/-- Clause (1), valuation part: `v₂(cw (j :: js)) = j` as a `Nat.factorization`. -/
theorem factorization_two_cw_cons {j : ℕ} {js : List ℕ}
    (h : List.Pairwise (· < ·) (j :: js)) :
    (cw (j :: js)).factorization 2 = j := by
  obtain ⟨m, hm_odd, hm_eq⟩ := cw_cons_eq_two_pow_mul_odd h
  have hm0 : m ≠ 0 := by
    obtain ⟨k, hk⟩ := hm_odd
    omega
  have h2nm : ¬ (2 ∣ m) := by
    rw [← even_iff_two_dvd]
    rintro ⟨s, hs⟩
    obtain ⟨t, ht⟩ := hm_odd
    omega
  rw [hm_eq, Nat.factorization_mul (by positivity) hm0, Nat.factorization_pow]
  simp [Nat.factorization_eq_zero_of_not_dvd h2nm, Nat.prime_two.factorization_self]

/-- Distinct positions below `a` and above `j` number at most `a - (j+1)`. -/
theorem length_le_of_forall_gt_lt {j a : ℕ} {l : List ℕ} (hnd : l.Nodup)
    (h1 : ∀ x ∈ l, j < x) (h2 : ∀ x ∈ l, x < a) : l.length ≤ a - (j + 1) := by
  have hsub : l.toFinset ⊆ Finset.Ioo j a := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_Ioo.mpr ⟨h1 x hx, h2 x hx⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ioo, List.toFinset_card_of_nodup hnd] at hcard
  omega

/-- Clause (2): `cw l ≤ 2^{a-o} · (3^o - 2^o)` for `o` distinct positions below `a`. -/
theorem cw_le {a : ℕ} {l : List ℕ} (h : List.Pairwise (· < ·) l)
    (hlt : ∀ x ∈ l, x < a) :
    cw l ≤ 2 ^ (a - l.length) * (3 ^ l.length - 2 ^ l.length) := by
  induction l with
  | nil => simp [cw_nil]
  | cons j js ih =>
    have hp := List.pairwise_cons.mp h
    have hlt' : ∀ x ∈ js, x < a := fun x hx => hlt x (by simp [hx])
    have ih' := ih hp.2 hlt'
    have hj : j < a := hlt j (by simp)
    have hnd : js.Nodup := hp.2.nodup
    have hlen : js.length ≤ a - (j + 1) := length_le_of_forall_gt_lt hnd hp.1 hlt'
    have hjle : j ≤ a - (js.length + 1) := by omega
    have hexp : a - js.length = (a - (js.length + 1)) + 1 := by omega
    rw [cw_cons, List.length_cons]
    calc 3 ^ js.length * 2 ^ j + cw js
        ≤ 3 ^ js.length * 2 ^ (a - (js.length + 1))
          + 2 ^ (a - js.length) * (3 ^ js.length - 2 ^ js.length) :=
          Nat.add_le_add (by gcongr) ih'
      _ = 2 ^ (a - (js.length + 1)) * (3 ^ (js.length + 1) - 2 ^ (js.length + 1)) := by
          have hge : 2 ^ js.length ≤ 3 ^ js.length :=
            Nat.pow_le_pow_left (by norm_num) _
          have e : 3 ^ (js.length + 1) - 2 ^ (js.length + 1)
              = 3 ^ js.length + 2 * (3 ^ js.length - 2 ^ js.length) := by
            rw [pow_succ, pow_succ]; omega
          rw [e, hexp, pow_succ]; ring

/-- Appending a block changes `cw` modulo `3^{length of appended block}` by
nothing: the last block alone determines `cw` modulo that power. -/
theorem cw_append_mod (l₁ l₂ : List ℕ) :
    cw (l₁ ++ l₂) % 3 ^ l₂.length = cw l₂ % 3 ^ l₂.length := by
  induction l₁ with
  | nil => simp
  | cons j js ih =>
    rw [List.cons_append, cw_cons, List.length_append]
    have hdvd : 3 ^ l₂.length ∣ 3 ^ (js.length + l₂.length) * 2 ^ j :=
      Dvd.dvd.mul_right (pow_dvd_pow 3 (Nat.le_add_left _ _)) _
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_add, Nat.mod_mod, ih]

/-- A nondecreasing nodup list is strictly increasing. -/
theorem pairwise_lt_of_pairwise_le_nodup : ∀ {l : List ℕ},
    List.Pairwise (· ≤ ·) l → l.Nodup → List.Pairwise (· < ·) l := by
  intro l
  induction l with
  | nil =>
    intro _ _
    exact List.Pairwise.nil
  | cons x xs ih =>
    intro h hd
    obtain ⟨hle, htail⟩ := List.pairwise_cons.mp h
    obtain ⟨hxnot, htailnd⟩ := List.nodup_cons.mp hd
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih htail htailnd⟩
    exact lt_of_le_of_ne (hle y hy) (fun heq => hxnot (by rw [heq]; exact hy))

/-- The least element of a finset, read from its sorted list (0 if empty). -/
def minVal (S : Finset ℕ) : ℕ :=
  match S.sort (· ≤ ·) with
  | [] => 0
  | x :: _ => x

theorem sort_eq_minVal_cons {S : Finset ℕ} (hS : S.Nonempty) :
    ∃ xs, S.sort (· ≤ ·) = minVal S :: xs := by
  have hlen : 0 < (S.sort (· ≤ ·)).length := by
    rw [Finset.length_sort]
    exact Finset.card_pos.mpr hS
  have hex : ∃ x xs, S.sort (· ≤ ·) = x :: xs := List.exists_cons_of_ne_nil (by
    intro hnil
    simp [hnil] at hlen)
  obtain ⟨x, xs, hx⟩ := hex
  have hmv : minVal S = x := by
    unfold minVal
    rw [hx]
  exact ⟨xs, by rw [hx, hmv]⟩

theorem minVal_mem {S : Finset ℕ} (hS : S.Nonempty) : minVal S ∈ S := by
  obtain ⟨xs, hx⟩ := sort_eq_minVal_cons hS
  rw [← Finset.mem_sort (· ≤ ·), hx]
  exact List.mem_cons_self

theorem minVal_le {S : Finset ℕ} (hS : S.Nonempty) {x : ℕ} (hx : x ∈ S) :
    minVal S ≤ x := by
  obtain ⟨xs, hxsort⟩ := sort_eq_minVal_cons hS
  have hle : List.Pairwise (· ≤ ·) (S.sort (· ≤ ·)) := Finset.pairwise_sort S (· ≤ ·)
  rw [hxsort] at hle
  have hxmem : x ∈ minVal S :: xs := by
    rw [← hxsort]
    exact (Finset.mem_sort (· ≤ ·)).mpr hx
  rcases List.mem_cons.mp hxmem with rfl | hmem
  · exact le_refl _
  · exact (List.pairwise_cons.mp hle).1 x hmem

theorem sort_pairwise_lt (S : Finset ℕ) :
    List.Pairwise (· < ·) (S.sort (· ≤ ·)) :=
  pairwise_lt_of_pairwise_le_nodup (Finset.pairwise_sort S (· ≤ ·)) (Finset.sort_nodup S _)

/-- `cw` of the sorted list of a finset of positions. -/
def cwFinset (S : Finset ℕ) : ℕ := cw (S.sort (· ≤ ·))

theorem cwFinset_le {a : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range a) :
    cwFinset S ≤ 2 ^ (a - S.card) * (3 ^ S.card - 2 ^ S.card) := by
  have h := cw_le (sort_pairwise_lt S) (by
    intro x hx
    rw [Finset.mem_sort (· ≤ ·)] at hx
    exact Finset.mem_range.mp (hS hx))
  rw [Finset.length_sort] at h
  exact h

theorem toFinset_sort_le (S : Finset ℕ) : (S.sort (· ≤ ·)).toFinset = S := by
  ext x
  simp only [List.mem_toFinset, Finset.mem_sort (· ≤ ·)]

theorem cwFinset_inj_of_card_eq {S₁ S₂ : Finset ℕ} (hcard : S₁.card = S₂.card)
    (h : cwFinset S₁ = cwFinset S₂) : S₁ = S₂ := by
  have hsort : S₁.sort (· ≤ ·) = S₂.sort (· ≤ ·) :=
    cw_inj_of_pairwise (sort_pairwise_lt S₁) (sort_pairwise_lt S₂)
      (by rw [Finset.length_sort, Finset.length_sort, hcard]) h
  have hfin := congrArg List.toFinset hsort
  rwa [toFinset_sort_le, toFinset_sort_le] at hfin

theorem cwFinset_eq_two_pow_mul_odd {S : Finset ℕ} (hS : S.Nonempty) :
    ∃ m, Odd m ∧ cwFinset S = 2 ^ minVal S * m := by
  obtain ⟨xs, hx⟩ := sort_eq_minVal_cons hS
  have hpw : List.Pairwise (· < ·) (minVal S :: xs) := by
    rw [← hx]
    exact sort_pairwise_lt S
  obtain ⟨m, hm, hmeq⟩ := cw_cons_eq_two_pow_mul_odd hpw
  exact ⟨m, hm, by unfold cwFinset; rw [hx]; exact hmeq⟩

/-- Cancellation of a common dyadic factor modulo `3^16` (odd modulus). -/
theorem mod_eq_of_two_pow_mul_mod_eq {p d₁ d₂ T : ℕ}
    (h₁ : (2 ^ p * d₁) % 3 ^ 16 = T) (h₂ : (2 ^ p * d₂) % 3 ^ 16 = T) :
    d₁ % 3 ^ 16 = d₂ % 3 ^ 16 := by
  haveI : NeZero (3 ^ 16 : ℕ) := ⟨by norm_num⟩
  haveI : Nontrivial (ZMod (3 ^ 16)) := ⟨0, 1, by decide⟩
  have hcop : Nat.Coprime (2 ^ p) (3 ^ 16) := by
    apply Nat.Coprime.pow
    exact (Nat.coprime_primes Nat.prime_two (by norm_num)).mpr (by norm_num)
  have hcast : ((2 ^ p * d₁ : ℕ) : ZMod (3 ^ 16)) = ((2 ^ p * d₂ : ℕ) : ZMod (3 ^ 16)) := by
    rw [ZMod.natCast_eq_natCast_iff]
    show (2 ^ p * d₁) % 3 ^ 16 = (2 ^ p * d₂) % 3 ^ 16
    rw [h₁, h₂]
  have hunit : IsUnit ((2 ^ p : ℕ) : ZMod (3 ^ 16)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact hcop
  rw [Nat.cast_mul, Nat.cast_mul] at hcast
  have hd : (d₁ : ZMod (3 ^ 16)) = (d₂ : ZMod (3 ^ 16)) :=
    (hunit.mul_right_inj).mp hcast
  have hmod : d₁ ≡ d₂ [MOD 3 ^ 16] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hd
  exact hmod

/-- Clause (3): at `o = 16`, at most `2^{a-16}` position sets below `a` land in
the ray-4 target class `2^a · 32853323 mod 3^16`. -/
theorem card16_count_le {a : ℕ} (ha : 16 ≤ a) :
    (((Finset.range a).powersetCard 16).filter
      (fun S => cwFinset S % 3 ^ 16 = (2 ^ a * 32853323) % 3 ^ 16)).card
      ≤ 2 ^ (a - 16) := by
  have hM : 0 < 3 ^ 16 := by positivity
  rw [← Finset.card_range (2 ^ (a - 16))]
  apply Finset.card_le_card_of_injOn (fun S => cwFinset S / 3 ^ 16)
  · intro S hS
    change cwFinset S / 3 ^ 16 ∈ Finset.range (2 ^ (a - 16))
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS
    obtain ⟨⟨hsub, hcard⟩, -⟩ := hS
    rw [Finset.mem_range]
    have hle := cwFinset_le hsub
    rw [hcard] at hle
    have hK : 0 < 2 ^ (a - 16) := by positivity
    have hpos2 : 0 < 2 ^ 16 := by positivity
    have hlt : cwFinset S < 2 ^ (a - 16) * 3 ^ 16 := by
      refine hle.trans_lt (mul_lt_mul_of_pos_left ?_ hK)
      omega
    exact (Nat.div_lt_iff_lt_mul hM).mpr hlt
  · intro S₁ hS₁ S₂ hS₂ hdiv
    change cwFinset S₁ / 3 ^ 16 = cwFinset S₂ / 3 ^ 16 at hdiv
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS₁ hS₂
    obtain ⟨⟨hsub₁, hcard₁⟩, hmod₁⟩ := hS₁
    obtain ⟨⟨hsub₂, hcard₂⟩, hmod₂⟩ := hS₂
    have hmod : cwFinset S₁ % 3 ^ 16 = cwFinset S₂ % 3 ^ 16 := by rw [hmod₁, hmod₂]
    have hcw : cwFinset S₁ = cwFinset S₂ := by
      conv_lhs => rw [← Nat.div_add_mod (cwFinset S₁) (3 ^ 16)]
      conv_rhs => rw [← Nat.div_add_mod (cwFinset S₂) (3 ^ 16)]
      rw [hdiv, hmod]
    exact cwFinset_inj_of_card_eq (by rw [hcard₁, hcard₂]) hcw

/-- Two nondecreasing nodup lists with the same elements are equal. -/
theorem eq_of_pairwise_le_nodup_toFinset_eq : ∀ {l₁ l₂ : List ℕ},
    List.Pairwise (· ≤ ·) l₁ → List.Pairwise (· ≤ ·) l₂ → l₁.Nodup → l₂.Nodup →
    l₁.toFinset = l₂.toFinset → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ _ _ htf
    have hnil : l₂ = [] := by
      by_contra hne
      obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
      have hymem : y ∈ l₂.toFinset := by
        rw [hy]; simp [List.mem_toFinset]
      rw [← htf] at hymem
      simp at hymem
    rw [hnil]
  | cons x xs ih =>
    intro l₂ h₁ h₂ nd₁ nd₂ htf
    cases l₂ with
    | nil =>
      have hxmem : x ∈ (x :: xs).toFinset := by simp [List.mem_toFinset]
      rw [htf] at hxmem
      simp at hxmem
    | cons y ys =>
      obtain ⟨hle1, ht1⟩ := List.pairwise_cons.mp h₁
      obtain ⟨hle2, ht2⟩ := List.pairwise_cons.mp h₂
      obtain ⟨hxnot, hnd1⟩ := List.nodup_cons.mp nd₁
      obtain ⟨hynot, hnd2⟩ := List.nodup_cons.mp nd₂
      have hx_le : x ≤ y := by
        have hymem : y ∈ (x :: xs).toFinset := by
          rw [htf]; simp [List.mem_toFinset]
        rw [List.mem_toFinset, List.mem_cons] at hymem
        rcases hymem with rfl | hyxs
        · exact le_refl _
        · exact hle1 y hyxs
      have hy_le : y ≤ x := by
        have hxmem : x ∈ (y :: ys).toFinset := by
          rw [← htf]; simp [List.mem_toFinset]
        rw [List.mem_toFinset, List.mem_cons] at hxmem
        rcases hxmem with hxy | hxys
        · exact hxy.ge
        · exact hle2 x hxys
      have hxy : x = y := le_antisymm hx_le hy_le
      have htailfin : xs.toFinset = ys.toFinset := by
        ext z
        simp only [List.mem_toFinset]
        have hmem : z ∈ (x :: xs) ↔ z ∈ (y :: ys) := by
          have hcongr := congrArg (fun s : Finset ℕ => z ∈ s) htf
          simp only [List.mem_toFinset] at hcongr
          exact eq_iff_iff.mp hcongr
        constructor
        · intro hz
          have hz1 : z ∈ x :: xs := List.mem_cons_of_mem x hz
          rw [hmem, List.mem_cons] at hz1
          rcases hz1 with heq | hz2
          · rw [heq, ← hxy] at hz
            exact absurd hz hxnot
          · exact hz2
        · intro hz
          have hz1 : z ∈ y :: ys := List.mem_cons_of_mem y hz
          rw [← hmem, List.mem_cons] at hz1
          rcases hz1 with heq | hz2
          · rw [heq, hxy] at hz
            exact absurd hz hynot
          · exact hz2
      rw [hxy, ih ht1 ht2 hnd1 hnd2 htailfin]

/-- The first (least) element of the last 16 positions of `S` (0 if none). -/
def dropHead (S : Finset ℕ) : ℕ :=
  match (S.sort (· ≤ ·)).drop (S.card - 16) with
  | [] => 0
  | x :: _ => x

/-- The last 16 positions of `S`: elements at least `dropHead S`. -/
def last16 (S : Finset ℕ) : Finset ℕ := S.filter (fun x => dropHead S ≤ x)

theorem drop_length_eq {S : Finset ℕ} (hcard : 16 ≤ S.card) :
    ((S.sort (· ≤ ·)).drop (S.card - 16)).length = 16 := by
  rw [List.length_drop, Finset.length_sort]; omega

theorem sort_drop_eq_cons {S : Finset ℕ} (hcard : 16 ≤ S.card) :
    ∃ tl, (S.sort (· ≤ ·)).drop (S.card - 16) = dropHead S :: tl ∧ tl.length = 15 := by
  have hlen := drop_length_eq hcard
  have hex : ∃ x tl, (S.sort (· ≤ ·)).drop (S.card - 16) = x :: tl :=
    List.exists_cons_of_ne_nil (by
      intro hnil
      simp [hnil] at hlen)
  obtain ⟨x, tl, hx⟩ := hex
  have hdh : dropHead S = x := by
    unfold dropHead
    rw [hx]
  refine ⟨tl, by rw [hx, hdh], by rw [hx, List.length_cons] at hlen; omega⟩

theorem dropHead_mem {S : Finset ℕ} (hcard : 16 ≤ S.card) : dropHead S ∈ S := by
  obtain ⟨tl, hx, -⟩ := sort_drop_eq_cons hcard
  rw [← Finset.mem_sort (· ≤ ·), ← List.take_append_drop (S.card - 16) (S.sort (· ≤ ·)),
    List.mem_append]
  exact Or.inr (by rw [hx]; exact List.mem_cons_self)

theorem dropHead_le {S : Finset ℕ} (hcard : 16 ≤ S.card) {x : ℕ}
    (hx : x ∈ (S.sort (· ≤ ·)).drop (S.card - 16)) : dropHead S ≤ x := by
  obtain ⟨tl, hdrop, -⟩ := sort_drop_eq_cons hcard
  have hle : List.Pairwise (· ≤ ·) ((S.sort (· ≤ ·)).drop (S.card - 16)) :=
    (Finset.pairwise_sort S (· ≤ ·)).sublist (List.drop_sublist _ _)
  rw [hdrop] at hle
  rw [hdrop] at hx
  rcases List.mem_cons.mp hx with rfl | hxmem
  · exact le_refl _
  · exact (List.pairwise_cons.mp hle).1 x hxmem

theorem take_lt_dropHead {S : Finset ℕ} (hcard : 16 ≤ S.card) {x : ℕ}
    (hx : x ∈ (S.sort (· ≤ ·)).take (S.card - 16)) : x < dropHead S := by
  have hsort : List.Pairwise (· ≤ ·) (S.sort (· ≤ ·)) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S _
  rw [← List.take_append_drop (S.card - 16) (S.sort (· ≤ ·))] at hsort hnd
  obtain ⟨-, -, hcross⟩ := List.pairwise_append.mp hsort
  obtain ⟨-, -, hdisj⟩ := List.nodup_append.mp hnd
  obtain ⟨tl, hdrop, -⟩ := sort_drop_eq_cons hcard
  have hp_mem : dropHead S ∈ (S.sort (· ≤ ·)).drop (S.card - 16) := by
    rw [hdrop]; exact List.mem_cons_self
  have hle : x ≤ dropHead S := hcross x hx _ hp_mem
  have hne : x ≠ dropHead S := by
    intro heq
    exact hdisj x hx (dropHead S) hp_mem heq
  exact lt_of_le_of_ne hle hne

theorem last16_eq_toFinset_drop {S : Finset ℕ} (hcard : 16 ≤ S.card) :
    last16 S = ((S.sort (· ≤ ·)).drop (S.card - 16)).toFinset := by
  ext x
  simp only [last16, Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hxS, hp0x⟩
    have hxsort : x ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hxS
    rw [← List.take_append_drop (S.card - 16) (S.sort (· ≤ ·)), List.mem_append] at hxsort
    rcases hxsort with hxtake | hxdrop
    · exact absurd (take_lt_dropHead hcard hxtake) (not_lt.mpr hp0x)
    · exact hxdrop
  · intro hxdrop
    exact ⟨(Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop hxdrop), dropHead_le hcard hxdrop⟩

theorem card_last16 {S : Finset ℕ} (hcard : 16 ≤ S.card) : (last16 S).card = 16 := by
  rw [last16_eq_toFinset_drop hcard,
    List.toFinset_card_of_nodup
      ((Finset.sort_nodup S _).sublist (List.drop_sublist _ _)),
    drop_length_eq hcard]

theorem sort_last16 {S : Finset ℕ} (hcard : 16 ≤ S.card) :
    (last16 S).sort (· ≤ ·) = (S.sort (· ≤ ·)).drop (S.card - 16) := by
  apply eq_of_pairwise_le_nodup_toFinset_eq (Finset.pairwise_sort _ (· ≤ ·))
    ((Finset.pairwise_sort S (· ≤ ·)).sublist (List.drop_sublist _ _))
    (Finset.sort_nodup _ _) ((Finset.sort_nodup S _).sublist (List.drop_sublist _ _))
  rw [toFinset_sort_le, last16_eq_toFinset_drop hcard]

theorem dropHead_eq_minVal_last16 {S : Finset ℕ} (hcard : 16 ≤ S.card) :
    dropHead S = minVal (last16 S) := by
  obtain ⟨tl, hdrop, -⟩ := sort_drop_eq_cons hcard
  have hmv : minVal (last16 S) = dropHead S := by
    simp only [minVal, sort_last16 hcard, hdrop]
  exact hmv.symm

/-- The last-16 reduction: `cwFinset` modulo `3^16` depends only on the last
16 positions. -/
theorem cwFinset_last16_mod {S : Finset ℕ} (hcard : 16 ≤ S.card) :
    cwFinset (last16 S) % 3 ^ 16 = cwFinset S % 3 ^ 16 := by
  have hlen := drop_length_eq hcard
  have happ := cw_append_mod ((S.sort (· ≤ ·)).take (S.card - 16))
    ((S.sort (· ≤ ·)).drop (S.card - 16))
  rw [List.take_append_drop, hlen] at happ
  unfold cwFinset
  rw [sort_last16 hcard]
  exact happ.symm

theorem minVal_le_of_subset_range {a : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.range a)
    (hcard : S.card = 16) : minVal S ≤ a - 16 := by
  by_contra hlt
  push_neg at hlt
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsubIco : S ⊆ Finset.Ico (minVal S) a := by
    intro x hx
    rw [Finset.mem_Ico]
    exact ⟨minVal_le hne hx, Finset.mem_range.mp (hsub hx)⟩
  have hle := Finset.card_le_card hsubIco
  rw [Nat.card_Ico, hcard] at hle
  have hle2 : minVal S ≤ a := le_of_lt (Finset.mem_range.mp (hsub (minVal_mem hne)))
  omega

/-- Valid 16-position sets at length `a` for the ray-4 target class. -/
def validP16 (a : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range a).powersetCard 16).filter
    (fun S => cwFinset S % 3 ^ 16 = (2 ^ a * 32853323) % 3 ^ 16)

/-- Counting step for clause (4): valid 16-sets with least element `p` number
at most `2^{a-16-p}`. -/
theorem card_filter_minVal_eq_le {a : ℕ} (ha : 16 ≤ a) (p : ℕ) :
    ((validP16 a).filter (fun S => minVal S = p)).card ≤ 2 ^ (a - 16 - p) := by
  by_cases hp : p ≤ a - 16
  · rw [← Finset.card_range (2 ^ (a - 16 - p))]
    apply Finset.card_le_card_of_injOn (fun S => (cwFinset S / 2 ^ p) / 3 ^ 16)
    · intro S hS
      change (cwFinset S / 2 ^ p) / 3 ^ 16 ∈ Finset.range (2 ^ (a - 16 - p))
      rw [Finset.mem_coe, Finset.mem_filter] at hS
      obtain ⟨hSvalid, hmin⟩ := hS
      simp only [validP16, Finset.mem_filter, Finset.mem_powersetCard] at hSvalid
      obtain ⟨⟨hsub, hcard⟩, hmod⟩ := hSvalid
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, -, hm⟩ := cwFinset_eq_two_pow_mul_odd hne
      rw [hmin] at hm
      have hd : cwFinset S / 2 ^ p = m := by
        rw [hm]
        exact Nat.mul_div_cancel_left m (by positivity)
      rw [Finset.mem_range, hd]
      have hle := cwFinset_le hsub
      rw [hcard] at hle
      have hexp : a - 16 = p + (a - 16 - p) := by omega
      rw [hexp, pow_add, hm, mul_assoc] at hle
      have hmle : m ≤ 2 ^ (a - 16 - p) * (3 ^ 16 - 2 ^ 16) :=
        Nat.le_of_mul_le_mul_left hle (by positivity)
      have hM : 0 < 3 ^ 16 := by positivity
      have hlt : m < 2 ^ (a - 16 - p) * 3 ^ 16 := by
        refine hmle.trans_lt (mul_lt_mul_of_pos_left ?_ (by positivity))
        have hpos2 : 0 < 2 ^ 16 := by positivity
        omega
      exact (Nat.div_lt_iff_lt_mul hM).mpr hlt
    · intro S₁ hS₁ S₂ hS₂ hdiv
      change (cwFinset S₁ / 2 ^ p) / 3 ^ 16 = (cwFinset S₂ / 2 ^ p) / 3 ^ 16 at hdiv
      rw [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
      obtain ⟨hS₁v, hmin₁⟩ := hS₁
      obtain ⟨hS₂v, hmin₂⟩ := hS₂
      simp only [validP16, Finset.mem_filter, Finset.mem_powersetCard] at hS₁v hS₂v
      obtain ⟨⟨hsub₁, hcard₁⟩, hmod₁⟩ := hS₁v
      obtain ⟨⟨hsub₂, hcard₂⟩, hmod₂⟩ := hS₂v
      have hne₁ : S₁.Nonempty := Finset.card_pos.mp (by omega)
      have hne₂ : S₂.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m₁, -, hm₁⟩ := cwFinset_eq_two_pow_mul_odd hne₁
      obtain ⟨m₂, -, hm₂⟩ := cwFinset_eq_two_pow_mul_odd hne₂
      rw [hmin₁] at hm₁
      rw [hmin₂] at hm₂
      have hd₁ : cwFinset S₁ / 2 ^ p = m₁ := by
        rw [hm₁]; exact Nat.mul_div_cancel_left _ (by positivity)
      have hd₂ : cwFinset S₂ / 2 ^ p = m₂ := by
        rw [hm₂]; exact Nat.mul_div_cancel_left _ (by positivity)
      rw [hd₁, hd₂] at hdiv
      have hmodm : m₁ % 3 ^ 16 = m₂ % 3 ^ 16 := by
        apply mod_eq_of_two_pow_mul_mod_eq (T := (2 ^ a * 32853323) % 3 ^ 16)
        · rw [← hm₁]; exact hmod₁
        · rw [← hm₂]; exact hmod₂
      have hmeq : m₁ = m₂ := by
        conv_lhs => rw [← Nat.div_add_mod m₁ (3 ^ 16)]
        conv_rhs => rw [← Nat.div_add_mod m₂ (3 ^ 16)]
        rw [hdiv, hmodm]
      have hcw : cwFinset S₁ = cwFinset S₂ := by rw [hm₁, hm₂, hmeq]
      exact cwFinset_inj_of_card_eq (by rw [hcard₁, hcard₂]) hcw
  · have hempty : (validP16 a).filter (fun S => minVal S = p) = ∅ := by
      apply Finset.filter_false_of_mem
      intro S hS hmin
      simp only [validP16, Finset.mem_filter, Finset.mem_powersetCard] at hS
      obtain ⟨⟨hsub, hcard⟩, -⟩ := hS
      have hle := minVal_le_of_subset_range hsub hcard
      omega
    rw [hempty]
    simp

/-- Valid position sets at length `a` (any `o ≥ 16`) for the ray-4 target class. -/
def validSets (a : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range a).powerset).filter
    (fun S => 16 ≤ S.card ∧ cwFinset S % 3 ^ 16 = (2 ^ a * 32853323) % 3 ^ 16)

/-- Clause (4): the last-16 reduction counting bound. Valid sets at length `a`
with `o ≥ 16` number at most `(a-15)·2^{a-16} + 2^{a-15}`, i.e. density at most
`(a-15)/65536 + 1/32768`. -/
theorem count_o_ge_16_le {a : ℕ} (ha : 16 ≤ a) :
    (validSets a).card ≤ (a - 15) * 2 ^ (a - 16) + 2 ^ (a - 15) := by
  have hmaps : ∀ S ∈ validSets a, last16 S ∈ validP16 a := by
    intro S hS
    simp only [validSets, Finset.mem_filter, Finset.mem_powerset] at hS
    obtain ⟨hSsub, hcardS, hmodS⟩ := hS
    simp only [validP16, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, card_last16 hcardS⟩, ?_⟩
    · show S.filter (fun x => dropHead S ≤ x) ⊆ Finset.range a
      exact (Finset.filter_subset _ _).trans hSsub
    · rw [cwFinset_last16_mod hcardS]; exact hmodS
  have hfib : ∀ P ∈ validP16 a,
      ((validSets a).filter (fun S => last16 S = P)).card ≤ 2 ^ minVal P := by
    intro P hP
    simp only [validP16, Finset.mem_filter, Finset.mem_powersetCard] at hP
    obtain ⟨⟨hPsub, hPcard⟩, -⟩ := hP
    have htarget : ((Finset.range (minVal P)).powerset).card = 2 ^ minVal P := by
      rw [Finset.card_powerset, Finset.card_range]
    rw [← htarget]
    apply Finset.card_le_card_of_injOn (fun S => S.filter (· < dropHead S))
    · intro S hS
      change S.filter (· < dropHead S) ∈ (Finset.range (minVal P)).powerset
      rw [Finset.mem_coe, Finset.mem_filter] at hS
      obtain ⟨hSvalid, hlast⟩ := hS
      simp only [validSets, Finset.mem_filter, Finset.mem_powerset] at hSvalid
      obtain ⟨hSsub, hcardS, -⟩ := hSvalid
      have hdrop : dropHead S = minVal P := by
        rw [dropHead_eq_minVal_last16 hcardS, hlast]
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_range.mpr (hdrop ▸ hx.2)
    · intro S₁ hS₁ S₂ hS₂ hfeq
      change S₁.filter (· < dropHead S₁) = S₂.filter (· < dropHead S₂) at hfeq
      rw [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
      obtain ⟨hS₁valid, hlast₁⟩ := hS₁
      obtain ⟨hS₂valid, hlast₂⟩ := hS₂
      have hcard₁ : 16 ≤ S₁.card := by
        simp only [validSets, Finset.mem_filter] at hS₁valid
        exact hS₁valid.2.1
      have hcard₂ : 16 ≤ S₂.card := by
        simp only [validSets, Finset.mem_filter] at hS₂valid
        exact hS₂valid.2.1
      have e1 : ∀ S : Finset ℕ, S = S.filter (· < dropHead S) ∪ last16 S := by
        intro S
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, last16]
        constructor
        · intro hx
          rcases lt_or_ge x (dropHead S) with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
        · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
      rw [e1 S₁, e1 S₂, hfeq, hlast₁, hlast₂]
  have hsum : (validSets a).card ≤ ∑ P ∈ validP16 a, 2 ^ minVal P := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact Finset.sum_le_sum hfib
  have hgroup : ∑ P ∈ validP16 a, 2 ^ minVal P ≤ (a - 15) * 2 ^ (a - 16) := by
    have hmaps2 : ∀ P ∈ validP16 a, minVal P ∈ Finset.range a := by
      intro P hP
      simp only [validP16, Finset.mem_filter, Finset.mem_powersetCard] at hP
      obtain ⟨⟨hPsub, hPcard⟩, -⟩ := hP
      have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
      exact Finset.mem_range.mpr (Finset.mem_range.mp (hPsub (minVal_mem hPne)))
    have hsplit := Finset.sum_fiberwise_of_maps_to hmaps2 (fun P => 2 ^ minVal P)
    rw [← hsplit]
    calc ∑ p ∈ Finset.range a,
          ∑ P ∈ (validP16 a).filter (fun P => minVal P = p), 2 ^ minVal P
        ≤ ∑ p ∈ Finset.range a, (if p ≤ a - 16 then 2 ^ (a - 16) else 0) := by
          apply Finset.sum_le_sum
          intro p _
          by_cases hp16 : p ≤ a - 16
          · rw [if_pos hp16]
            have hterm : ∀ P ∈ (validP16 a).filter (fun P => minVal P = p),
                2 ^ minVal P = 2 ^ p := by
              intro P hP
              rw [Finset.mem_filter] at hP
              rw [hP.2]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
            have hcardle := card_filter_minVal_eq_le ha p
            have hpow : 2 ^ (a - 16 - p) * 2 ^ p = 2 ^ (a - 16) := by
              rw [← pow_add]
              congr 1
              omega
            calc ((validP16 a).filter (fun P => minVal P = p)).card * 2 ^ p
                ≤ 2 ^ (a - 16 - p) * 2 ^ p := by gcongr
              _ = 2 ^ (a - 16) := hpow
          · rw [if_neg hp16]
            have hempty : (validP16 a).filter (fun P => minVal P = p) = ∅ := by
              apply Finset.filter_false_of_mem
              intro P hP hmin
              simp only [validP16, Finset.mem_filter, Finset.mem_powersetCard] at hP
              obtain ⟨⟨hsub, hcard⟩, -⟩ := hP
              have hle := minVal_le_of_subset_range hsub hcard
              omega
            rw [hempty]
            simp
      _ = (a - 15) * 2 ^ (a - 16) := by
          have hsub : Finset.range (a - 15) ⊆ Finset.range a :=
            by
              intro x hx
              rw [Finset.mem_range] at hx ⊢
              omega
          have h1 : ∀ p ∈ Finset.range (a - 15),
              (if p ≤ a - 16 then 2 ^ (a - 16) else 0) = 2 ^ (a - 16) := by
            intro p hp
            rw [Finset.mem_range] at hp
            rw [if_pos (by omega)]
          have h2 : ∀ p ∈ Finset.range a, p ∉ Finset.range (a - 15) →
              (if p ≤ a - 16 then 2 ^ (a - 16) else 0) = 0 := by
            intro p _ hpnot
            rw [Finset.mem_range] at hpnot
            rw [if_neg (by omega)]
          rw [← Finset.sum_subset hsub h2, Finset.sum_congr rfl h1, Finset.sum_const,
            Finset.card_range, smul_eq_mul]
  exact hsum.trans (hgroup.trans (Nat.le_add_right _ _))

/-- Clause (4) in density form over `ℚ`. -/
theorem density_o_ge_16_le_rat {a : ℕ} (ha : 16 ≤ a) :
    ((validSets a).card : ℚ) / 2 ^ a ≤ ((a : ℚ) - 15) / 65536 + 1 / 32768 := by
  have hcount := count_o_ge_16_le ha
  have hpos : (0 : ℚ) < 2 ^ a := by positivity
  have hcast : ((validSets a).card : ℚ)
      ≤ (((a - 15) * 2 ^ (a - 16) + 2 ^ (a - 15) : ℕ) : ℚ) := by
    exact_mod_cast hcount
  have hdiv : ((validSets a).card : ℚ) / 2 ^ a
      ≤ (((a - 15) * 2 ^ (a - 16) + 2 ^ (a - 15) : ℕ) : ℚ) / 2 ^ a := by
    gcongr
  refine hdiv.trans_eq ?_
  have h15 : ((a - 15 : ℕ) : ℚ) = (a : ℚ) - 15 := by
    rw [Nat.cast_sub (by omega : 15 ≤ a)]
    norm_num
  have hpow : (2 ^ a : ℚ) = 2 ^ (a - 16) * 65536 := by
    have e : a = (a - 16) + 16 := by omega
    conv_lhs => rw [e]
    rw [pow_add]
    norm_num
  have e1 : (((a - 15) * 2 ^ (a - 16) + 2 ^ (a - 15) : ℕ) : ℚ)
      = ((a : ℚ) - 15) * 2 ^ (a - 16) + 2 ^ (a - 16) * 2 := by
    have h15' : a - 15 = (a - 16) + 1 := by omega
    push_cast [h15]
    rw [h15', pow_succ]
  rw [e1, hpow]
  have hK : (2 : ℚ) ^ (a - 16) ≠ 0 := by positivity
  have hfact : ((a : ℚ) - 15) * 2 ^ (a - 16) + 2 ^ (a - 16) * 2
      = 2 ^ (a - 16) * (((a : ℚ) - 15) + 2) := by ring
  rw [hfact, mul_div_mul_left _ _ hK, add_div,
    show (2 : ℚ) / 65536 = 1 / 32768 by norm_num]

end CollatzConjecture.Ray4PortWordCounting
