import Collatz.Community.Ledger.TriplingProfile214Tree

/-! # Profile (2;1,4) leaves the M9 callback

`accepted` (the kernel-checked certificate of `TriplingProfile214Tree`) and `check_sound` give the comparison at
every target parent `B = 10 + 144 k` from comparisons at helpers below `17261 B`: helpers in the eight other M9
profile classes, and target helpers earlier in the order (tier, parent).

* `relative`: if `Q P c` holds at every admitted parent of the eight other M9 profiles, it holds at every target
  parent. This is the relative theorem of "A reduction of Collatz profile (2; 1, 4)".
* `rank`: `K^tier · n` on target parents, `n` on the other free M9 parents, `K^7 · 152 n` on charged parents. It
  is at most `K^7` times the M9 rank, so every charged parent keeps the M9 interval proof (`below_charged`).
* `agreement`, `collatz`: with the M9 interval (`TriplingClockTwoNine.Certified`), `ReachesOne n` for every
  positive `n` follows from the EIGHT comparisons `Remaining` (the M9 nine without (2;1,4)), each with the
  induction hypothesis below its own parent at `rank`. Note: that hypothesis is weaker than the M9 one at those
  parents (charged helpers cost `K^7 · 152` times more), so a proof of a remaining profile that buys charged
  helpers at their M9 price has to be re-priced at `rank`. -/

namespace CollatzConjecture.TriplingProfile214
open TriplingAffineRoute TriplingClockTwoNine

/-! ## Tiers are between 1 and 7 -/

def tiersOK : Cert → Bool
  | .leaf t _ _ => decide (1 ≤ t ∧ t ≤ 7)
  | .two x y => tiersOK x && tiersOK y
  | .three x y z => tiersOK x && tiersOK y && tiersOK z

theorem tierAt_bounds : ∀ (c : Cert), tiersOK c = true → ∀ s k, 1 ≤ tierAt c s k ∧ tierAt c s k ≤ 7
  | .leaf t _ _, h, _, _ => by simpa [tiersOK, tierAt] using h
  | .two x y, h, s, k => by
    simp only [tiersOK, Bool.and_eq_true] at h
    simp only [tierAt]; split_ifs
    · exact tierAt_bounds x h.1 _ _
    · exact tierAt_bounds y h.2 _ _
  | .three x y z, h, s, k => by
    simp only [tiersOK, Bool.and_eq_true] at h
    simp only [tierAt]; split_ifs
    · exact tierAt_bounds x h.1.1 _ _
    · exact tierAt_bounds y h.1.2 _ _
    · exact tierAt_bounds z h.2 _ _

theorem root_tiers : tiersOK root = true := by decide +kernel

/-- The tier of a target parent. -/
def tierOf (n : ℕ) : ℕ := tierAt root 1 (n / 144)

theorem tierOf_bounds (n : ℕ) : 1 ≤ tierOf n ∧ tierOf n ≤ 7 := tierAt_bounds root root_tiers 1 _

/-! ## The order (tier, parent) as a number -/

theorem K_pos : 0 < K := by decide

theorem lex_lt {ℓ ℓ' c B : ℕ} (pos : 0 < c) (big : c < K*B)
    (ord : ℓ' < ℓ ∨ (ℓ' ≤ ℓ ∧ c < B)) : K^ℓ' * c < K^ℓ * B := by
  have kp : 0 < K^ℓ' := pow_pos K_pos _
  rcases ord with lt | ⟨le, lt⟩
  · calc K^ℓ' * c < K^ℓ' * (K*B) := Nat.mul_lt_mul_of_pos_left big kp
      _ = K^(ℓ'+1) * B := by ring
      _ ≤ K^ℓ * B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right K_pos lt)
  · calc K^ℓ' * c ≤ K^ℓ * c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right K_pos le)
      _ < K^ℓ * B := Nat.mul_lt_mul_of_pos_left lt (pow_pos K_pos _)

theorem target_eq {c : ℕ} (h : c % 144 = 10) : c = 10 + 144*(c/144) := by
  have := Nat.div_add_mod c 144; omega

/-- The comparison at every target parent, from the comparisons the certificate uses. -/
theorem target_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {k : ℕ}
    (H : Hyps P root (tierAt root 1 k) (10+144*k)) : Q P (10+144*k) :=
  check_sound hp root look root 0 1 k accepted Nat.one_pos (Nat.mod_one k) H

/-! ## The relative theorem -/

theorem relative {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (prof : ∀ c, 0 < c → c % 9 = 1 → inU c = true → Q P c) (k : ℕ) : Q P (10+144*k) := by
  have key : ∀ m k, K^(tierAt root 1 k) * (10+144*k) < m → Q P (10+144*k) := by
    intro m
    induction m with
    | zero => intro k h; exact absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro k h
      apply target_step hp
      refine ⟨fun c pc ac hu _ => prof c pc ac hu, fun c pc hc big ord => ?_⟩
      have hl := lex_lt pc big ord
      rw [target_eq hc]
      apply ih
      rw [← target_eq hc]
      exact hl.trans_le (Nat.lt_succ_iff.mp h)
  exact key _ k (Nat.lt_succ_self _)

/-! ## The new rank -/

abbrev Free9 := TriplingChargedClassRank.Free marks
abbrev rank9 := TriplingChargedClassRank.rank marks

def rank (n : ℕ) : ℕ :=
  if n % 144 = 10 then K^(tierOf n) * n else if Free9 n then n else K^7 * (152*n)

theorem free_mod (n : ℕ) : Free9 n ↔ Free9 (n % 1152) := by
  have dv : ∀ c ∈ marks, c.1 ∣ 1152 := by
    have t : marks.all (fun c => decide (c.1 ∣ 1152)) = true := by decide +kernel
    exact fun c hc => of_decide_eq_true (List.all_eq_true.mp t c hc)
  unfold Free9 TriplingChargedClassRank.Free
  constructor
  · intro h c hc; rw [Nat.mod_mod_of_dvd _ (dv c hc)]; exact h c hc
  · intro h c hc; have := h c hc; rwa [Nat.mod_mod_of_dvd _ (dv c hc)] at this

theorem inU_mod (n : ℕ) : inU (n % 1152) = inU n := by
  simp only [inU, Nat.mod_mod_of_dvd n (by decide : 144 ∣ 1152),
    Nat.mod_mod_of_dvd n (by decide : 288 ∣ 1152), Nat.mod_mod_of_dvd n (by decide : 576 ∣ 1152)]

private theorem free_table : ∀ r : Fin 1152, r.val % 9 = 1 → (inU r.val = true ∨ r.val % 144 = 10) →
    Free9 r.val := by decide +kernel

/-- Every admitted parent of the nine M9 profile classes is free. -/
theorem free_of_class {n : ℕ} (adm : n % 9 = 1) (h : inU n = true ∨ n % 144 = 10) : Free9 n := by
  rw [free_mod]
  apply free_table ⟨n % 1152, Nat.mod_lt _ (by decide)⟩
  · simpa [Nat.mod_mod_of_dvd n (by decide : 9 ∣ 1152)] using adm
  · rcases h with h | h
    · exact Or.inl (by simpa [inU_mod] using h)
    · exact Or.inr (by simpa [Nat.mod_mod_of_dvd n (by decide : 144 ∣ 1152)] using h)

theorem inU_not_target {n : ℕ} (h : inU n = true) : n % 144 ≠ 10 := by
  simp only [inU, Bool.or_eq_true, beq_iff_eq] at h
  omega

theorem rank_le (n : ℕ) : rank n ≤ K^7 * rank9 n := by
  have big : 1 ≤ K^7 := Nat.one_le_pow _ _ K_pos
  unfold rank
  split_ifs with h1 h2
  · have := (tierOf_bounds n).2
    calc K^(tierOf n) * n ≤ K^7 * n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right K_pos this)
      _ ≤ K^7 * rank9 n := Nat.mul_le_mul_left _ (by unfold rank9 TriplingChargedClassRank.rank; split_ifs <;> omega)
  · rw [show rank9 n = n from TriplingChargedClassRank.rank_free h2]
    exact Nat.le_mul_of_pos_left _ (pow_pos K_pos _)
  · rw [show rank9 n = 152*n from TriplingChargedClassRank.rank_charged h2]

/-- A charged parent keeps every M9 helper. -/
theorem below_charged {P : ℕ → Prop} {B : ℕ} (adm : B % 9 = 1) (free : ¬Free9 B)
    (below : TriplingAgreementBelowWith rank P B) : TriplingAgreementBelowWith rank9 P B := by
  have notT : B % 144 ≠ 10 := fun h => free (free_of_class adm (Or.inr h))
  have rB : rank B = K^7 * rank9 B := by
    rw [rank, if_neg notT, if_neg free, show rank9 B = 152*B from TriplingChargedClassRank.rank_charged free]
  intro c pc ac lt
  apply below c pc ac
  calc rank c ≤ K^7 * rank9 c := rank_le c
    _ < K^7 * rank9 B := Nat.mul_lt_mul_of_pos_left lt (pow_pos K_pos _)
    _ = rank B := rB.symm

/-- At a target parent, the induction hypothesis at `rank` supplies everything the certificate uses. -/
theorem hyps_of_below {P : ℕ → Prop} {k : ℕ}
    (below : TriplingAgreementBelowWith rank P (10+144*k)) :
    Hyps P root (tierAt root 1 k) (10+144*k) := by
  have tk : tierOf (10+144*k) = tierAt root 1 k := by
    unfold tierOf; congr 1; omega
  have rB : rank (10+144*k) = K^(tierAt root 1 k) * (10+144*k) := by
    rw [rank, if_pos (by omega), tk]
  have ℓpos : 1 ≤ tierAt root 1 k := (tierAt_bounds root root_tiers 1 k).1
  refine ⟨fun c pc ac hu big => ?_, fun c pc hc big ord => ?_⟩
  · apply below c pc ac
    rw [rB, rank, if_neg (inU_not_target hu), if_pos (free_of_class ac (Or.inl hu))]
    calc c < K * (10+144*k) := big
      _ = K^1 * (10+144*k) := by rw [pow_one]
      _ ≤ K^(tierAt root 1 k) * (10+144*k) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right K_pos ℓpos)
  · have ac : c % 9 = 1 := by omega
    apply below c pc ac
    rw [rB, rank, if_pos hc]
    exact lex_lt pc big ord

/-! ## The eight remaining comparisons -/

def profiles8 : List (ℕ × ℕ × ℕ) :=
  [(2,1,3),(2,2,4),(2,2,5),(2,3,5),(3,0,3),(3,1,3),(3,1,4),(3,2,5)]

/-- The M9 callback without (2;1,4), each below its own parent at `rank`. -/
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ d D g u v : ℕ, (g,d,D) ∈ profiles8 → Free9 (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v →
    TriplingAgreementBelowWith rank P (2^d*u) → (P u ↔ P v)

end CollatzConjecture.TriplingProfile214

namespace CollatzConjecture.TriplingClockTwoNine
open private parameters free_false from Collatz.Community.Ledger.TriplingClockTwoNineReduction
open private finiteUpper_phase_cases from Collatz.Ledger.TriplingFiniteUpperComplement

private theorem profiles_sub : ∀ x ∈ profiles, x ≠ (2,1,4) → x ∈ TriplingProfile214.profiles8 := by decide

/-- A free admitted parent outside the target class has one of the eight other profiles. -/
theorem profile214_free_parent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : TriplingProfile214.Remaining P) {b : ℕ} (pb : 0<b) (adm : b%9=1) (free : Free b)
    (notT : b % 144 ≠ 10) (below : TriplingAgreementBelowWith TriplingProfile214.rank P b) :
    P b ↔ P (9*b-1) := by
  obtain ⟨d,u,g,v,pr⟩ := parameters pb adm free
  apply (triplingFiniteUpper_comparison hp pr).mpr
  have base := pr.base
  rw [pr.base] at adm free below
  have prof := (free_iff_profile (Nat.odd_iff.mp pr.odd_u) (Nat.odd_iff.mp pr.odd_v) adm pr.halving_ge
    (finiteUpper_phase_cases d u) pr.upper).mp (free_false free)
  have mem : (g, d, triplingFiniteUpperPhase d u) ∈ TriplingProfile214.profiles8 := by
    have ne : (g, d, triplingFiniteUpperPhase d u) ≠ (2,1,4) := by
      intro e
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, hD⟩ := e
      have up := pr.upper
      rw [hD] at up
      obtain ⟨w, hw⟩ := pr.odd_v
      apply notT
      rw [base]
      norm_num at up adm ⊢
      omega
    exact profiles_sub _ prof ne
  exact low d _ g u v mem free adm pr.odd_u pr.odd_v pr.upper below

end CollatzConjecture.TriplingClockTwoNine

namespace CollatzConjecture.TriplingProfile214
open TriplingClockTwoNine

/-- With the M9 interval, the eight remaining comparisons give every admitted comparison. -/
theorem agreement (cert : Certified) {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Remaining P) {b : ℕ} (pos : 0<b) (adm : b%9=1) : P b ↔ P (9*b-1) := by
  obtain ⟨t, passed⟩ := cert
  refine TriplingLowClockRank.agreement_of_rank_step (V := rank) ?_ pos adm
  intro c pc ac below
  by_cases hT : c % 144 = 10
  · rw [target_eq hT] at below ⊢
    exact target_step hp (hyps_of_below below)
  by_cases free : Free9 c
  · exact profile214_free_parent hp low pc ac free hT below
  · exact TriplingLowClockRank.charged hp pc (TriplingChargedClassRank.rank_charged free).ge
      (fun _ pn fee => TriplingChargedClassRank.interval_of passed hp (TriplingChargedClassRank.prices marks)
        (below_charged ac free below) pn fee)

/-- Once the M9 interval is certified, only the eight comparisons `Remaining` stand between this and Collatz. -/
theorem collatz (cert : Certified) (low : Remaining ReachesOne) (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact collatz_of_shallow_weighted_tripling (fun b hb hb9 _ _ => agreement cert hp low hb hb9) n pos

#print axioms relative
#print axioms agreement
#print axioms collatz

end CollatzConjecture.TriplingProfile214
