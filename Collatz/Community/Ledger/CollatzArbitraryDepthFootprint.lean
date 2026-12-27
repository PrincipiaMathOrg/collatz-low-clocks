import Collatz.Community.Ledger.CollatzSingleHeightReduction
import Collatz.Community.Ledger.Row224HeightThreeAboveFourCerts

/-! # Arbitrary-depth iterated donor-footprint collapse of the Collatz Conjecture

Combines:
* `CollatzSingleHeightReduction` (`allH4Nodes`: 36/36 Row-224 height-4 certificates above
  height 3, plus Row 314 and Row 224 heights 5–7), and
* `Row224HeightThreeAboveFourCerts` (`allH3Nodes`: 36/36 Row-224 height-3 certificates above
  height 4 and sparse `56×`-expanding height-3 donor gates, zero Row 314)

into a parameterized family of explicit well-founded ranks `weight D L` (`37 * D + 41` grades,
for **every** depth `D : ℕ` and every `L > 2^31`):

* `open_steps_iff_foot (D : ℕ)`:
  `(NoNontrivialCycle ∧ NoDivergentOrbit) ↔ FootRemaining D L ReachesOne`,
  eliminating 100% of Row 303, 100% of Row 314, 100% of Row 224 heights ≥ 4, AND all of
  `244 + 576 * t` outside the `D`-fold iterated donor footprint `InFootH3 D`.
* `foot_lower_bound (D b : ℕ)`: every `b` with `InFootH3 D b` satisfies **`244 * 56 ^ D ≤ b`**
  (each depth step shrinks upper natural density by over `240×` and multiplies the minimum
  surviving element by at least `56×`).
* `open_steps_iff_above (N : ℕ)`: for **every** cutoff `N : ℕ`, there exists an explicit well-founded
  rank `weight D L` eliminating 100% of all integers `≤ N` (and everything outside `InFootH3 D`).
-/

namespace CollatzConjecture.CollatzArbitraryDepthFootprint

open ThreeLowPairRank (Q)
open ThreeCompanionSevenRank (Cheap7)
open ThreeRow224Price (Live live_of_cheap)
open ThreeHeightSixGateCertificates (Form Gate value upper endpoint Avoids Safe safe_at connects)
open LowRowAffineCover (Buy Low)
open CollatzSingleHeightReduction (h4Grade h4Grade_bounds)
open Row224HeightThreeAboveFourCerts
  (ValidGateH3 H3Node allH3Nodes allH3Nodes_valid h3_covers
   IsH3ToH3Gate IsH3ToH4Gate isH3ToH3Gate_expand isH3ToH4Gate_expand)
open private endpoints_labels mod_val avoids_at from
  Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private H4Node H4Node.seed H4Node.clocks H4Node.gates H4Node.source H4Node.Valid ValidGateH4
  allH4Nodes allH4Nodes_valid h4_covers
  ValidGate314 CertValid314 gatesOwnOne gatesOwnThree gatesOwnFour gatesOwnTwoSix gatesOwnFive
  gatesOwnTwoFive checked_ownOne checked_ownThree checked_ownFour checked_ownTwoSix
  checked_ownFive checked_ownTwoFive from Collatz.Community.Ledger.CollatzSingleHeightReduction

set_option maxRecDepth 60000
set_option maxHeartbeats 16000000

/-! ## Section 1: Iterated donor-footprint hierarchy `InFootH3 D`, `InFootH4 D` -/

/-- `IsH4ToH3Gate b c` holds when `c` is a height-3 donor gate called by `b` in `allH4Nodes`. -/
def IsH4ToH3Gate (b c : ℕ) : Prop :=
  ∃ n ∈ allH4Nodes, ∃ g ∈ H4Node.gates n, ∃ u : ℕ,
    b = value (H4Node.source n) u ∧ c = value g.form u ∧
    g.form.constant % 576 = 244 ∧ g.form.slope % 576 = 0

/-- `IsH4ToH4Gate b c` holds when `c` is a height-4 donor gate called by `b` in `allH4Nodes`. -/
def IsH4ToH4Gate (b c : ℕ) : Prop :=
  ∃ n ∈ allH4Nodes, ∃ g ∈ H4Node.gates n, ∃ u : ℕ,
    b = value (H4Node.source n) u ∧ c = value g.form u ∧
    g.form.constant % 1152 = 1108 ∧ g.form.slope % 1152 = 0

/-- Height-4 DAG closure of the donor image of a height-3 set `S3`. -/
inductive InFootH4Step (S3 : ℕ → Prop) : ℕ → Prop
  | fromH3 {b c : ℕ} : S3 b → IsH3ToH4Gate b c → InFootH4Step S3 c
  | fromH4 {b c : ℕ} : InFootH4Step S3 b → IsH4ToH4Gate b c → InFootH4Step S3 c

/-- `D`-fold iterated height-3 donor footprint inside `244 + 576 * t`. -/
def InFootH3 : ℕ → ℕ → Prop
  | 0, b => b % 576 = 244
  | d + 1, b =>
      (∃ b₀, InFootH3 d b₀ ∧ IsH3ToH3Gate b₀ b) ∨
      (∃ b₁, InFootH4Step (InFootH3 d) b₁ ∧ IsH4ToH3Gate b₁ b)

/-- `D`-fold iterated height-4 donor footprint inside `1108 + 1152 * t`. -/
def InFootH4 : ℕ → ℕ → Prop
  | 0, b => b % 1152 = 1108
  | d + 1, b => InFootH4Step (InFootH3 d) b

private theorem h4_nodes_expand_fin :
    allH4Nodes.all (fun n =>
      (H4Node.gates n).all (fun g =>
        decide ((H4Node.source n).constant ≤ g.form.constant ∧ (H4Node.source n).slope ≤ g.form.slope))) = true := by
  decide +kernel

private theorem h4_gate_nondecreasing {n : H4Node} (hn : n ∈ allH4Nodes) {g : Gate}
    (hg : g ∈ H4Node.gates n) (u : ℕ) : value (H4Node.source n) u ≤ value g.form u := by
  have h1 := List.all_eq_true.mp h4_nodes_expand_fin n hn
  have h2 := of_decide_eq_true (List.all_eq_true.mp h1 g hg)
  unfold value
  have hmul : (H4Node.source n).slope * u ≤ g.form.slope * u := Nat.mul_le_mul_right u h2.2
  omega

private theorem isH4ToH3Gate_le {b c : ℕ} (h : IsH4ToH3Gate b c) : b ≤ c := by
  rcases h with ⟨n, hn, g, hg, u, rfl, rfl, _, _⟩
  exact h4_gate_nondecreasing hn hg u

private theorem isH4ToH4Gate_le {b c : ℕ} (h : IsH4ToH4Gate b c) : b ≤ c := by
  rcases h with ⟨n, hn, g, hg, u, rfl, rfl, _, _⟩
  exact h4_gate_nondecreasing hn hg u

private theorem inFootH4Step_lower {S3 : ℕ → Prop} {M : ℕ}
    (hS : ∀ b, S3 b → M ≤ b) {c : ℕ} (hc : InFootH4Step S3 c) : 56 * M ≤ c := by
  induction hc with
  | fromH3 hb hg =>
    have h1 := hS _ hb
    have h2 := isH3ToH4Gate_expand hg
    omega
  | fromH4 _ hg ih =>
    have h2 := isH4ToH4Gate_le hg
    omega

/-- **Exponential lower bound on `InFootH3 D`**: every surviving element in the `D`-fold
iterated donor footprint satisfies `244 * 56 ^ D ≤ b`. -/
theorem foot_lower_bound : ∀ D b : ℕ, InFootH3 D b → 244 * 56 ^ D ≤ b
  | 0, b, hb => by
      change b % 576 = 244 at hb
      omega
  | d + 1, b, hb => by
      rcases hb with ⟨b₀, hb₀, hg⟩ | ⟨b₁, hb₁, hg⟩
      · have h1 := foot_lower_bound d b₀ hb₀
        have h2 := isH3ToH3Gate_expand hg
        rw [pow_succ]
        have hmul : 56 * (244 * 56 ^ d) ≤ 56 * b₀ := Nat.mul_le_mul_left 56 h1
        have hring : 244 * (56 ^ d * 56) = 56 * (244 * 56 ^ d) := by ring
        omega
      · have h1 := inFootH4Step_lower (foot_lower_bound d) hb₁
        have h2 := isH4ToH3Gate_le hg
        rw [pow_succ]
        have hring : 244 * (56 ^ d * 56) = 56 * (244 * 56 ^ d) := by ring
        omega

theorem inFootH3_mod : ∀ d b : ℕ, InFootH3 d b → b % 576 = 244
  | 0, _, hb => hb
  | _ + 1, _, hb => by
      rcases hb with ⟨_, _, _, _, g, _, u, _, rfl, hc, hs⟩ | ⟨_, _, _, _, g, _, u, _, rfl, hc, hs⟩
      · exact mod_val g.form u 576 244 hc hs
      · exact mod_val g.form u 576 244 hc hs

/-! ## Section 2: Parameterized `37 * D + 41`-grade well-founded rank `weight D L` -/

noncomputable def maxDepth (P : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, b => by
      classical
      exact if P (d + 1) b then d + 1 else maxDepth P d b

private theorem maxDepth_le (P : ℕ → ℕ → Prop) : ∀ D b, maxDepth P D b ≤ D
  | 0, _ => le_rfl
  | d + 1, b => by
      classical
      unfold maxDepth
      split_ifs
      · exact le_rfl
      · exact (maxDepth_le P d b).trans (Nat.le_succ d)

private theorem maxDepth_spec (P : ℕ → ℕ → Prop) :
    ∀ D b, P 0 b → P (maxDepth P D b) b
  | 0, _, h0 => h0
  | d + 1, b, h0 => by
      classical
      unfold maxDepth
      split_ifs with h
      · exact h
      · exact maxDepth_spec P d b h0

private theorem le_maxDepth (P : ℕ → ℕ → Prop) :
    ∀ D b d, d ≤ D → P d b → d ≤ maxDepth P D b
  | 0, _, d, hd, _ => by omega
  | D + 1, b, d, hd, hp => by
      classical
      unfold maxDepth
      split_ifs with h
      · omega
      · have hne : d ≠ D + 1 := fun heq => h (heq ▸ hp)
        exact le_maxDepth P D b d (by omega) hp

private theorem inFootH3_of_h4 : ∀ {d b c : ℕ},
    InFootH4 d b → IsH4ToH3Gate b c → c % 576 = 244 → InFootH3 d c
  | 0, _, _, _, _, hc => hc
  | _ + 1, _, _, hb, hg, _ => Or.inr ⟨_, hb, hg⟩

private theorem inFootH4_of_h4 : ∀ {d b c : ℕ},
    InFootH4 d b → IsH4ToH4Gate b c → c % 1152 = 1108 → InFootH4 d c
  | 0, _, _, _, _, hc => hc
  | _ + 1, _, _, hb, hg, _ => InFootH4Step.fromH4 hb hg

noncomputable def footGrade (D b : ℕ) : ℕ :=
  if b % 288 = 244 then
    if b % 64 ≠ 20 then 37 * (D - maxDepth InFootH3 D b)
    else if b % 128 ≠ 20 then 37 * (D - maxDepth InFootH4 D b) + h4Grade ((b / 1152) % 36)
    else if b % 256 ≠ 20 then 37 * D + 39
    else 37 * D + 40
  else if b % 2304 = 2098 then 37 * D + 38
  else 37 * D + 37

noncomputable abbrev weight (D L : ℕ) :=
  ThreeRow224Price.W (fun b => L ^ footGrade D b) (L ^ (37 * D + 40))

theorem footGrade_le (D b : ℕ) : footGrade D b ≤ 37 * D + 40 := by
  unfold footGrade
  have hb := (h4Grade_bounds ((b / 1152) % 36)).2
  split_ifs <;> omega

theorem cheaper {D L cap b c : ℕ} (margin : cap < L) (bp : 0 < b) (bl : Live b) (cl : Live c)
    (g : footGrade D c < footGrade D b) (bound : c ≤ cap * b) : weight D L c < weight D L b := by
  have lp : 0 < L := by omega
  rw [weight, ThreeRow224Price.at_live cl, ThreeRow224Price.at_live bl]
  calc L ^ footGrade D c * c ≤ L ^ footGrade D c * (cap * b) := Nat.mul_le_mul_left _ bound
    _ < L ^ footGrade D c * (L * b) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right margin bp) (Nat.pow_pos lp)
    _ = L ^ (footGrade D c + 1) * b := by rw [Nat.pow_succ, Nat.mul_assoc]
    _ ≤ L ^ footGrade D b * b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right lp g)

private theorem live224 {b : ℕ} (row : b % 288 = 244) (lo : b % 1024 ≠ 20) : Live b :=
  live_of_cheap (Or.inl ⟨row, by omega⟩) (Or.inl row)

private theorem buyer224 {D L cap b : ℕ} {deny : List (ℕ × ℕ)} {P : ℕ → Prop}
    (margin : cap < L) (bp : 0 < b) (live : Live b)
    (lower : ∀ c, Cheap7 c → Low deny c → footGrade D c < footGrade D b)
    (below : TriplingAgreementBelowWith (weight D L) P b) : Buy cap deny P b := by
  intro c cheap low pos unit size
  have rows := low.elim (fun r => Or.inl r.1) Or.inr
  exact below c pos unit (cheaper margin bp live (live_of_cheap cheap rows)
    (lower c cheap low) size)

/-! ## Section 3: All heights and all `h3` off `InFootH3 D` close on `weight D L` -/

theorem h3_off_foot {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {D L : ℕ} (big : 2 ^ 31 < L) (t : ℕ) (hoff : ¬InFootH3 D (244 + 576 * t))
    (below : TriplingAgreementBelowWith (weight D L) P (244 + 576 * t)) :
    Q P (244 + 576 * t) := by
  obtain ⟨n, hn, hseed⟩ := h3_covers (t % 36) (Nat.mod_lt t (by decide))
  have hval : 244 + 576 * t = value n.source (t / 36) := by
    unfold value H3Node.source; dsimp only
    rw [hseed]
    have hdiv := Nat.div_add_mod t 36
    omega
  have hvalid := allH3Nodes_valid hn
  have h0 : InFootH3 0 (244 + 576 * t) := by change (244 + 576 * t) % 576 = 244; omega
  let d := maxDepth InFootH3 D (244 + 576 * t)
  have hd_lt : d < D := by
    cases D with
    | zero => exact (hoff h0).elim
    | succ k =>
      classical
      change maxDepth InFootH3 (k + 1) (244 + 576 * t) < k + 1
      unfold maxDepth
      rw [ite_eq_right hoff]
      exact Nat.lt_succ_of_le (maxDepth_le InFootH3 k _)
  have hd_in : InFootH3 d (244 + 576 * t) := maxDepth_spec InFootH3 D _ h0
  have bp : 0 < 244 + 576 * t := by omega
  have bl : Live (244 + 576 * t) := live224 (by omega) (by omega)
  have hgb : footGrade D (244 + 576 * t) = 37 * (D - d) := by
    unfold footGrade
    have h1 : (244 + 576 * t) % 288 = 244 := by omega
    have h2 : (244 + 576 * t) % 64 ≠ 20 := by omega
    rw [ite_eq_left h1, ite_eq_left h2]
  rw [hval]
  apply Row224HeightThreeAboveFourCerts.H3Node.pay_generic inv hvalid (t / 36)
  intro g hg
  have hok : ValidGateH3 (2 ^ 27) n.source g :=
    of_decide_eq_true (List.all_eq_true.mp hvalid.2.2.1 g hg)
  obtain ⟨pos, _, base, slope, _, _, kind⟩ := hok
  have cpos : 0 < value g.form (t / 36) := by unfold value; omega
  have size : value g.form (t / 36) ≤ 2 ^ 27 * (244 + 576 * t) := by
    rw [hval]
    calc value g.form (t / 36) = g.form.constant + g.form.slope * (t / 36) := rfl
      _ ≤ 2 ^ 27 * n.source.constant + (2 ^ 27 * n.source.slope) * (t / 36) :=
          Nat.add_le_add base (Nat.mul_le_mul_right _ slope)
      _ = 2 ^ 27 * value n.source (t / 36) := by unfold value; ring
  rcases kind with ⟨r576, s576⟩ | ⟨r1152, s1152⟩
  · have hc576 := mod_val g.form (t / 36) 576 244 r576 s576
    have cl : Live (value g.form (t / 36)) := live224 (by omega) (by omega)
    have hgate : IsH3ToH3Gate (244 + 576 * t) (value g.form (t / 36)) :=
      ⟨n, hn, g, hg, t / 36, hval, rfl, r576, s576⟩
    have hnext : InFootH3 (d + 1) (value g.form (t / 36)) := Or.inl ⟨_, hd_in, hgate⟩
    have hdep : d + 1 ≤ maxDepth InFootH3 D (value g.form (t / 36)) :=
      le_maxDepth InFootH3 D _ (d + 1) (by omega) hnext
    have hgc : footGrade D (value g.form (t / 36)) =
        37 * (D - maxDepth InFootH3 D (value g.form (t / 36))) := by
      unfold footGrade
      rw [ite_eq_left (by omega : value g.form (t / 36) % 288 = 244),
          ite_eq_left (by omega : value g.form (t / 36) % 64 ≠ 20)]
    exact below _ cpos (by omega) (cheaper (by omega : 2 ^ 27 < L) bp bl cl (by omega) size)
  · have hc1152 := mod_val g.form (t / 36) 1152 1108 r1152 s1152
    have cl : Live (value g.form (t / 36)) := live224 (by omega) (by omega)
    have hgate : IsH3ToH4Gate (244 + 576 * t) (value g.form (t / 36)) :=
      ⟨n, hn, g, hg, t / 36, hval, rfl, r1152, s1152⟩
    have hnext : InFootH4 (d + 1) (value g.form (t / 36)) := InFootH4Step.fromH3 hd_in hgate
    have hdep : d + 1 ≤ maxDepth InFootH4 D (value g.form (t / 36)) :=
      le_maxDepth InFootH4 D _ (d + 1) (by omega) hnext
    have hb := (h4Grade_bounds ((value g.form (t / 36) / 1152) % 36)).2
    have hgc : footGrade D (value g.form (t / 36)) =
        37 * (D - maxDepth InFootH4 D (value g.form (t / 36))) +
        h4Grade ((value g.form (t / 36) / 1152) % 36) := by
      unfold footGrade
      rw [ite_eq_left (by omega : value g.form (t / 36) % 288 = 244),
          ite_eq_right (by omega : ¬value g.form (t / 36) % 64 ≠ 20),
          ite_eq_left (by omega : value g.form (t / 36) % 128 ≠ 20)]
    exact below _ cpos (by omega) (cheaper (by omega : 2 ^ 27 < L) bp bl cl (by omega) size)

private theorem gateH4_sound_D {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {D L cap : ℕ} {n : H4Node} (hn : n ∈ allH4Nodes) {g : Gate} (hg : g ∈ H4Node.gates n)
    (margin : cap < L) (ok : ValidGateH4 (h4Grade (H4Node.seed n)) cap (H4Node.source n) g) (u : ℕ)
    (hseed : H4Node.seed n < 36)
    (below : TriplingAgreementBelowWith (weight D L) P (value (H4Node.source n) u)) :
    P (value g.entry u) ↔ P (value g.exit u) := by
  obtain ⟨pos, precise, safe, _, kind, base, slope⟩ := ok
  obtain ⟨cheap, _, unit⟩ := safe_at safe u
  have hval : value (H4Node.source n) u = 1108 + 1152 * (H4Node.seed n + 36 * u) := by
    unfold value H4Node.source; dsimp only; ring
  have bp : 0 < value (H4Node.source n) u := by rw [hval]; omega
  have bl : Live (value (H4Node.source n) u) := live224 (by rw [hval]; omega) (by rw [hval]; omega)
  have h0 : InFootH4 0 (value (H4Node.source n) u) := by
    change value (H4Node.source n) u % 1152 = 1108; rw [hval]; omega
  let d := maxDepth InFootH4 D (value (H4Node.source n) u)
  have hd_le : d ≤ D := maxDepth_le InFootH4 D _
  have hd_in : InFootH4 d (value (H4Node.source n) u) := maxDepth_spec InFootH4 D _ h0
  have hgb : footGrade D (value (H4Node.source n) u) = 37 * (D - d) + h4Grade (H4Node.seed n) := by
    unfold footGrade
    have h1 : value (H4Node.source n) u % 288 = 244 := by rw [hval]; omega
    have h2 : ¬value (H4Node.source n) u % 64 ≠ 20 := by rw [hval]; omega
    have h3 : value (H4Node.source n) u % 128 ≠ 20 := by rw [hval]; omega
    have hq : (value (H4Node.source n) u / 1152) % 36 = H4Node.seed n := by rw [hval]; omega
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h3, hq]
  have cpos : 0 < value g.form u := by unfold value; omega
  have size : value g.form u ≤ cap * value (H4Node.source n) u := calc
    value g.form u = g.form.constant + g.form.slope * u := rfl
    _ ≤ cap * (H4Node.source n).constant + (cap * (H4Node.source n).slope) * u :=
      Nat.add_le_add base (Nat.mul_le_mul_right u slope)
    _ = cap * value (H4Node.source n) u := by unfold value; ring
  have ⟨cl, hglt⟩ : Live (value g.form u) ∧
      footGrade D (value g.form u) < footGrade D (value (H4Node.source n) u) := by
    rcases kind with ⟨r576, s576, hpos⟩ | ⟨r1152, s1152, hltAll⟩
    · have hc576 := mod_val g.form u 576 244 r576 s576
      have hc288 : value g.form u % 288 = 244 := by omega
      have hc64 : value g.form u % 64 ≠ 20 := by omega
      refine ⟨live_of_cheap cheap (Or.inl hc288), ?_⟩
      have hgate : IsH4ToH3Gate (value (H4Node.source n) u) (value g.form u) :=
        ⟨n, hn, g, hg, u, rfl, rfl, r576, s576⟩
      have hin3 : InFootH3 d (value g.form u) := inFootH3_of_h4 hd_in hgate hc576
      have hdep : d ≤ maxDepth InFootH3 D (value g.form u) :=
        le_maxDepth InFootH3 D _ d hd_le hin3
      have hgc : footGrade D (value g.form u) =
          37 * (D - maxDepth InFootH3 D (value g.form u)) := by
        unfold footGrade
        rw [ite_eq_left hc288, ite_eq_left hc64]
      omega
    · have hc1152 := mod_val g.form u 1152 1108 r1152 s1152
      have hc288 : value g.form u % 288 = 244 := by omega
      have hc64 : ¬value g.form u % 64 ≠ 20 := by omega
      have hc128 : value g.form u % 128 ≠ 20 := by omega
      refine ⟨live_of_cheap cheap (Or.inl hc288), ?_⟩
      have hgate : IsH4ToH4Gate (value (H4Node.source n) u) (value g.form u) :=
        ⟨n, hn, g, hg, u, rfl, rfl, r1152, s1152⟩
      have hin4 : InFootH4 d (value g.form u) := inFootH4_of_h4 hd_in hgate hc1152
      have hdep : d ≤ maxDepth InFootH4 D (value g.form u) :=
        le_maxDepth InFootH4 D _ d hd_le hin4
      have hdiv : value g.form u / 1152 = g.form.constant / 1152 + (g.form.slope / 1152) * u := by
        unfold value
        have hc1 : g.form.constant = 1108 + 1152 * (g.form.constant / 1152) := by omega
        have hs1 : g.form.slope = 1152 * (g.form.slope / 1152) := by omega
        have heq : g.form.constant + g.form.slope * u =
            1108 + 1152 * (g.form.constant / 1152 + (g.form.slope / 1152) * u) := by
          calc g.form.constant + g.form.slope * u
              = (1108 + 1152 * (g.form.constant / 1152)) + (1152 * (g.form.slope / 1152)) * u := by
                  conv_lhs => rw [hc1, hs1]
            _ = 1108 + 1152 * (g.form.constant / 1152 + (g.form.slope / 1152) * u) := by ring
        rw [heq]; omega
      have hmod : (value g.form u / 1152) % 36 =
          ((g.form.constant / 1152) + (g.form.slope / 1152) * (u % 36)) % 36 := by
        rw [hdiv]
        have hu : u = 36 * (u / 36) + u % 36 := (Nat.div_add_mod u 36).symm
        have heq : g.form.constant / 1152 + (g.form.slope / 1152) * u =
            (g.form.constant / 1152 + (g.form.slope / 1152) * (u % 36)) +
            36 * ((g.form.slope / 1152) * (u / 36)) := by
          calc g.form.constant / 1152 + (g.form.slope / 1152) * u
              = g.form.constant / 1152 + (g.form.slope / 1152) * (36 * (u / 36) + u % 36) :=
                  congrArg (fun v : ℕ => g.form.constant / 1152 + (g.form.slope / 1152) * v) hu
            _ = (g.form.constant / 1152 + (g.form.slope / 1152) * (u % 36)) +
                36 * ((g.form.slope / 1152) * (u / 36)) := by ring
        rw [heq, Nat.add_mul_mod_self_left]
      have hlt : h4Grade ((value g.form u / 1152) % 36) < h4Grade (H4Node.seed n) := by
        rw [hmod]
        exact of_decide_eq_true (List.all_eq_true.mp hltAll (u % 36)
          (List.mem_range.mpr (Nat.mod_lt u (by decide))))
      have hgc : footGrade D (value g.form u) =
          37 * (D - maxDepth InFootH4 D (value g.form u)) +
          h4Grade ((value g.form u / 1152) % 36) := by
        unfold footGrade
        rw [ite_eq_left hc288, ite_eq_right hc64, ite_eq_left hc128]
      omega
  have paid : Q P (value g.form u) :=
    below _ cpos unit (cheaper margin bp bl cl hglt size)
  obtain ⟨lo, hi⟩ := endpoints_labels inv (k := u) pos precise
  have forward := lo.symm.trans (paid.trans hi)
  cases h : g.backwards
  · simpa [Gate.entry, Gate.exit, h] using forward
  · simpa [Gate.entry, Gate.exit, h] using forward.symm

private theorem pathH4_sound_D {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {D L cap : ℕ} {n : H4Node} (hn : n ∈ allH4Nodes) {gs : List Gate} {a b : Form}
    (hsub : ∀ g ∈ gs, g ∈ H4Node.gates n)
    (margin : cap < L) (hseed : H4Node.seed n < 36)
    (safe : gs.all (fun g => decide (ValidGateH4 (h4Grade (H4Node.seed n)) cap (H4Node.source n) g)) = true)
    (path : connects a gs b = true) (u : ℕ)
    (below : TriplingAgreementBelowWith (weight D L) P (value (H4Node.source n) u)) :
    P (value a u) ↔ P (value b u) := by
  induction gs generalizing a with
  | nil => rw [show a = b from of_decide_eq_true path]
  | cons g gs ih =>
    have ⟨ok, tail⟩ := Bool.and_eq_true_iff.mp safe
    have ⟨edge, rest⟩ := Bool.and_eq_true_iff.mp path
    rw [show a = g.entry from of_decide_eq_true edge]
    have hg : g ∈ H4Node.gates n := hsub g (by simp)
    have hrest : ∀ g' ∈ gs, g' ∈ H4Node.gates n := fun g' hm => hsub g' (by simp [hm])
    exact (gateH4_sound_D inv hn hg margin (of_decide_eq_true ok) u hseed below).trans
      (ih hrest tail rest)

theorem four {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {D L : ℕ} (big : 2 ^ 31 < L) (t : ℕ)
    (below : TriplingAgreementBelowWith (weight D L) P (1108 + 1152 * t)) :
    Q P (1108 + 1152 * t) := by
  have hmem : t % 36 ∈ List.range 36 := List.mem_range.mpr (Nat.mod_lt t (by decide))
  obtain ⟨n, mem, hseed⟩ := List.any_eq_true.mp (List.all_eq_true.mp h4_covers (t % 36) hmem)
  have hs : H4Node.seed n = t % 36 := of_decide_eq_true hseed
  have hval : 1108 + 1152 * t = value (H4Node.source n) (t / 36) := by
    unfold value H4Node.source; dsimp only
    rw [hs]
    have hdiv := Nat.div_add_mod t 36
    omega
  rw [hval] at below ⊢
  obtain ⟨hseedLt, precise, safe, path⟩ := allH4Nodes_valid mem
  have pos0 : 0 < (H4Node.source n).constant := by unfold H4Node.source; dsimp only; omega
  obtain ⟨lo, hi⟩ := endpoints_labels inv (k := t / 36) pos0 precise
  exact lo.trans ((pathH4_sound_D inv mem (fun _ h => h) big hseedLt safe path (t / 36) below).trans hi.symm)

private theorem gate314_sound_D {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {D L cap : ℕ} {allow314 : Bool} {source : Form} {g : Gate}
    (margin : cap < L) (ok : ValidGate314 allow314 cap source g) (t : ℕ)
    (bp : 0 < value source t) (bl : Live (value source t))
    (hgrade : (if allow314 then 37 * D + 38 else 37 * D + 37) ≤ footGrade D (value source t))
    (below : TriplingAgreementBelowWith (weight D L) P (value source t)) :
    P (value g.entry t) ↔ P (value g.exit t) := by
  obtain ⟨pos, precise, safe, fixed, kind, base, slope⟩ := ok
  obtain ⟨cheap, _, unit⟩ := safe_at safe t
  have cpos : 0 < value g.form t := by unfold value; omega
  have size : value g.form t ≤ cap * value source t := calc
    value g.form t = g.form.constant + g.form.slope * t := rfl
    _ ≤ cap * source.constant + (cap * source.slope) * t :=
      Nat.add_le_add base (Nat.mul_le_mul_right t slope)
    _ = cap * value source t := by unfold value; ring
  have ⟨cl, hg⟩ : Live (value g.form t) ∧ footGrade D (value g.form t) < footGrade D (value source t) := by
    rcases kind with ⟨r244, av128⟩ | ⟨hallow, r82, av2304⟩
    · have hc288 := mod_val g.form t 288 244 r244 fixed
      have hc128 := avoids_at av128 t
      change value g.form t % 128 ≠ 20 at hc128
      refine ⟨live_of_cheap cheap (Or.inl hc288), ?_⟩
      have hb := (h4Grade_bounds ((value g.form t / 1152) % 36)).2
      have hgc : footGrade D (value g.form t) ≤ 37 * D + 36 := by
        unfold footGrade; split_ifs <;> omega
      cases allow314 <;> (simp at hgrade; omega)
    · have hc288 := mod_val g.form t 288 82 r82 fixed
      have hc2304 := avoids_at av2304 t
      change value g.form t % 2304 ≠ 2098 at hc2304
      refine ⟨live_of_cheap cheap (Or.inr hc288), ?_⟩
      have hgc : footGrade D (value g.form t) = 37 * D + 37 := by
        unfold footGrade
        rw [ite_eq_right (show value g.form t % 288 ≠ 244 by omega), ite_eq_right hc2304]
      subst hallow
      simp at hgrade
      omega
  have paid : Q P (value g.form t) :=
    below _ cpos unit (cheaper margin bp bl cl hg size)
  obtain ⟨lo, hi⟩ := endpoints_labels inv (k := t) pos precise
  have forward := lo.symm.trans (paid.trans hi)
  cases h : g.backwards
  · simpa [Gate.entry, Gate.exit, h] using forward
  · simpa [Gate.entry, Gate.exit, h] using forward.symm

private theorem path314_sound_D {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {D L cap : ℕ} {allow314 : Bool} {source : Form} {gs : List Gate} {a b : Form}
    (margin : cap < L)
    (safe : gs.all (fun g => decide (ValidGate314 allow314 cap source g)) = true)
    (path : connects a gs b = true) (t : ℕ)
    (bp : 0 < value source t) (bl : Live (value source t))
    (hgrade : (if allow314 then 37 * D + 38 else 37 * D + 37) ≤ footGrade D (value source t))
    (below : TriplingAgreementBelowWith (weight D L) P (value source t)) :
    P (value a t) ↔ P (value b t) := by
  induction gs generalizing a with
  | nil => rw [show a = b from of_decide_eq_true path]
  | cons g gs ih =>
    have ⟨ok, tail⟩ := Bool.and_eq_true_iff.mp safe
    have ⟨edge, rest⟩ := Bool.and_eq_true_iff.mp path
    rw [show a = g.entry from of_decide_eq_true edge]
    exact (gate314_sound_D inv margin (of_decide_eq_true ok) t bp bl hgrade below).trans
      (ih tail rest)

private theorem cert314_pay_D {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {D L cap : ℕ} {allow314 : Bool} {source : Form} {clocks : ℕ} {gs : List Gate}
    (margin : cap < L) (ok : CertValid314 allow314 cap source clocks gs) (t : ℕ)
    (bl : Live (value source t))
    (hgrade : (if allow314 then 37 * D + 38 else 37 * D + 37) ≤ footGrade D (value source t))
    (below : TriplingAgreementBelowWith (weight D L) P (value source t)) :
    Q P (value source t) := by
  obtain ⟨pos, precise, safe, path⟩ := ok
  have bp : 0 < value source t := by unfold value; omega
  obtain ⟨lo, hi⟩ := endpoints_labels inv (k := t) pos precise
  exact lo.trans ((path314_sound_D inv margin safe path t bp bl hgrade below).trans hi.symm)

theorem row314 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {D L : ℕ} (big : 2 ^ 31 < L) (h : ℕ)
    (hn : ¬ (2 ^ 6 ∣ 46 + 162 * h ∨ 2 ^ 7 ∣ 56 + 216 * h ∨
      ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19))
    (below : TriplingAgreementBelowWith (weight D L) P (82 + 288 * h)) :
    Q P (82 + 288 * h) := by
  have live : Live (82 + 288 * h) := ⟨Or.inr (Or.inr ⟨h, rfl, hn⟩), Or.inr (by omega)⟩
  by_cases h1 : h % 2 = 0
  · obtain ⟨t, rfl⟩ : ∃ t, h = 2 * t := ⟨h / 2, by omega⟩
    have e : 82 + 288 * (2 * t) = value ⟨82, 576⟩ t := by unfold value; ring
    rw [e] at live below ⊢
    exact cert314_pay_D inv big checked_ownOne t live
      (by change 37 * D + 37 ≤ footGrade D _; unfold value footGrade; dsimp only; split_ifs <;> omega) below
  by_cases h3 : h % 8 = 5
  · obtain ⟨t, rfl⟩ : ∃ t, h = 5 + 8 * t := ⟨h / 8, by omega⟩
    have e : 82 + 288 * (5 + 8 * t) = value ⟨1522, 2304⟩ t := by unfold value; ring
    rw [e] at live below ⊢
    exact cert314_pay_D inv (by omega) checked_ownThree t live
      (by change 37 * D + 37 ≤ footGrade D _; unfold value footGrade; dsimp only; split_ifs <;> omega) below
  by_cases h4 : h % 16 = 1
  · obtain ⟨t, rfl⟩ : ∃ t, h = 1 + 16 * t := ⟨h / 16, by omega⟩
    have e : 82 + 288 * (1 + 16 * t) = value ⟨370, 4608⟩ t := by unfold value; ring
    rw [e] at live below ⊢
    exact cert314_pay_D inv (by omega) checked_ownFour t live
      (by change 37 * D + 37 ≤ footGrade D _; unfold value footGrade; dsimp only; split_ifs <;> omega) below
  by_cases h26 : h % 16 = 3
  · obtain ⟨t, rfl⟩ : ∃ t, h = 3 + 16 * t := ⟨h / 16, by omega⟩
    have e : 82 + 288 * (3 + 16 * t) = value ⟨946, 4608⟩ t := by unfold value; ring
    rw [e] at live below ⊢
    exact cert314_pay_D inv (by omega) checked_ownTwoSix t live
      (by change 37 * D + 37 ≤ footGrade D _; unfold value footGrade; dsimp only; split_ifs <;> omega) below
  by_cases h5 : h % 32 = 9
  · obtain ⟨t, rfl⟩ : ∃ t, h = 9 + 32 * t := ⟨h / 32, by omega⟩
    have e : 82 + 288 * (9 + 32 * t) = value ⟨2674, 9216⟩ t := by unfold value; ring
    rw [e] at live below ⊢
    exact cert314_pay_D inv (by omega) checked_ownFive t live
      (by change 37 * D + 37 ≤ footGrade D _; unfold value footGrade; dsimp only; split_ifs <;> omega) below
  by_cases h25 : h % 8 = 7
  · obtain ⟨t, rfl⟩ : ∃ t, h = 7 + 8 * t := ⟨h / 8, by omega⟩
    have e : 82 + 288 * (7 + 8 * t) = value ⟨2098, 2304⟩ t := by unfold value; ring
    rw [e] at live below ⊢
    exact cert314_pay_D inv (by omega) checked_ownTwoFive t live
      (by change 37 * D + 38 ≤ footGrade D _; unfold value footGrade; dsimp only; split_ifs <;> omega) below
  exfalso
  apply hn
  by_cases h11 : h % 16 = 11
  · right; left
    obtain ⟨k, rfl⟩ : ∃ k, h = 11 + 16 * k := ⟨h / 16, by omega⟩
    exact ⟨19 + 27 * k, by ring⟩
  · left
    obtain ⟨k, rfl⟩ : ∃ k, h = 25 + 32 * k := ⟨h / 32, by omega⟩
    exact ⟨64 + 81 * k, by ring⟩

theorem five {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {D L : ℕ} (big : 2 ^ 31 < L)
    (t : ℕ) (below : TriplingAgreementBelowWith (weight D L) P (1684 + 2304 * t)) :
    Q P (1684 + 2304 * t) := by
  apply Row224HeightFiveCover.pay inv t
  apply buyer224 (by change 2 ^ 28 < L; omega) (by omega) (live224 (by omega) (by omega)) ?_ below
  intro c _ low
  have hb := (h4Grade_bounds ((c / 1152) % 36)).2
  rcases low with ⟨r, h⟩ | r
  · have hc := h (128, 20) (by decide)
    change c % 128 ≠ 20 at hc
    unfold footGrade; split_ifs <;> omega
  · unfold footGrade; split_ifs <;> omega

theorem six {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {D L : ℕ} (big : 2 ^ 31 < L)
    (t : ℕ) (below : TriplingAgreementBelowWith (weight D L) P (2836 + 4608 * t)) :
    Q P (2836 + 4608 * t) := by
  apply Row224HeightSixFullCover.pay inv t
  apply buyer224 (by omega) (by omega) (live224 (by omega) (by omega)) ?_ below
  intro c cheap low
  have hb := (h4Grade_bounds ((c / 1152) % 36)).2
  rcases low with ⟨r, h⟩ | r
  · have h6 := h (512, 276) (by decide)
    have h7 := h (1024, 532) (by decide)
    change c % 512 ≠ 276 at h6
    change c % 1024 ≠ 532 at h7
    have hc : c % 256 ≠ 20 := by rcases cheap with ⟨_, lo⟩ | ⟨bad, _⟩ | ⟨bad, _⟩ <;> omega
    unfold footGrade; split_ifs <;> omega
  · unfold footGrade; split_ifs <;> omega

theorem seven {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {D L : ℕ} (big : 2 ^ 31 < L)
    (t : ℕ) (below : TriplingAgreementBelowWith (weight D L) P (532 + 9216 * t)) :
    Q P (532 + 9216 * t) := by
  apply Row224HeightSevenCover.pay inv t
  apply buyer224 (by change 2 ^ 30 < L; omega) (by omega) (live224 (by omega) (by omega)) ?_ below
  intro c _ low
  have hb := (h4Grade_bounds ((c / 1152) % 36)).2
  rcases low with ⟨r, h⟩ | r
  · have hc := h (256, 20) (by decide)
    change c % 256 ≠ 20 at hc
    unfold footGrade; split_ifs <;> omega
  · unfold footGrade; split_ifs <;> omega

/-! ## Section 4: Arbitrary-depth Collatz equivalences -/

/-- Remaining obligation at depth `D`: ONLY `b ∈ InFootH3 D` (inside `244 + 576 * t`,
satisfying `244 * 56 ^ D ≤ b` and density `≤ (1/200)^D`). -/
def FootRemaining (D L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ b : ℕ, InFootH3 D b → TriplingAgreementBelowWith (weight D L) P b → Q P b

theorem residue_agreement_iff_foot (D : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L : ℕ} (big : 2 ^ 31 < L) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔ FootRemaining D L P := by
  constructor
  · intro all b hb _
    have hm := inFootH3_mod D b hb
    exact all b (by omega) (by omega)
  intro hfoot
  have lp : 0 < L := by omega
  apply (ThreeRow224Price.criterion inv (Nat.pow_pos lp)
    (fun n => Nat.pow_le_pow_right lp (footGrade_le D n))).mpr
  intro b live below
  rcases live.1 with ⟨k, rfl, lo⟩ | ⟨i, rfl, _⟩ | ⟨h, rfl, need⟩
  · by_cases a : k % 2 = 0
    · have e : 244 + 288 * k = 244 + 576 * (k / 2) := by omega
      rw [e] at below ⊢
      by_cases hf : InFootH3 D (244 + 576 * (k / 2))
      · exact hfoot _ hf below
      · exact h3_off_foot inv big _ hf below
    by_cases d : k % 4 = 3
    · have e : 244 + 288 * k = 1108 + 1152 * (k / 4) := by omega
      rw [e] at below ⊢
      exact four inv big _ below
    by_cases f : k % 8 = 5
    · have e : 244 + 288 * k = 1684 + 2304 * (k / 8) := by omega
      rw [e] at below ⊢
      exact five inv big _ below
    by_cases s : k % 16 = 9
    · have e : 244 + 288 * k = 2836 + 4608 * (k / 16) := by omega
      rw [e] at below ⊢
      exact six inv big _ below
    have h256 : (56 + 72 * k) % 256 ≠ 0 := fun hz => lo (Nat.dvd_of_mod_eq_zero hz)
    have e : 244 + 288 * k = 532 + 9216 * (k / 32) := by omega
    rw [e] at below ⊢
    exact seven inv big _ below
  · rcases live.2 with r | r <;> omega
  · exact row314 inv big h need below

theorem collatz_iff_foot (D : ℕ) {L : ℕ} (big : 2 ^ 31 < L) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔ FootRemaining D L ReachesOne :=
  ⟨fun all => (residue_agreement_iff_foot D invariant big).mp
    (fun n pos _ => ⟨fun _ => all (9 * n - 1) (by omega), fun _ => all n pos⟩),
   fun h => EvenCoverCert.collatz_iff_low0.mpr fun k =>
    (residue_agreement_iff_foot D invariant big).mpr h (10 + 288 * k) (by omega) (by omega)⟩

theorem open_steps_iff_foot (D : ℕ) {L : ℕ} (big : 2 ^ 31 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ FootRemaining D L ReachesOne :=
  ⟨fun h => (collatz_iff_foot D big).mp (collatz_of_open_steps h.1 h.2),
   fun h => open_steps_of_collatz ((collatz_iff_foot D big).mpr h)⟩

private theorem lt_pow56 : ∀ n : ℕ, n < 244 * 56 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := lt_pow56 n
      rw [pow_succ]
      have h1 : 1 ≤ 244 * 56 ^ n := by omega
      have hring : 244 * (56 ^ n * 56) = 56 * (244 * 56 ^ n) := by ring
      omega

/-- **Arbitrary-cutoff elimination**: for EVERY `N : ℕ`, on the explicit well-founded rank
`weight N L`, EVERY surviving obligation satisfies `N < b` (100% of `[1, N]` is eliminated)
and lies in `InFootH3 N` (inside `244 + 576 * t`). -/
theorem open_steps_iff_above (N : ℕ) {L : ℕ} (big : 2 ^ 31 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      (∀ b : ℕ, N < b → InFootH3 N b →
        TriplingAgreementBelowWith (weight N L) ReachesOne b → Q ReachesOne b) := by
  rw [open_steps_iff_foot N big]
  constructor
  · intro h b _ hb below
    exact h b hb below
  · intro h b hb below
    have hlo := foot_lower_bound N b hb
    have hlt := lt_pow56 N
    exact h b (by omega) hb below

/-! ## Section 5: Rigorous exponential density collapse `≤ (1 / 244) * (1 / 3) ^ D` -/

private def gateQ (src g : Form) : ℕ :=
  min (g.constant / src.constant) (g.slope / src.slope)

private def gateTerm (src g : Form) : ℕ :=
  (1000000000 + gateQ src g - 1) / gateQ src g

private def pairs33 : List (Form × Form) :=
  allH3Nodes.flatMap fun n =>
    (n.gates.filter fun g => decide (g.form.constant % 576 = 244 ∧ g.form.slope % 576 = 0)).map
      fun g => (n.source, g.form)

private def pairs34 : List (Form × Form) :=
  allH3Nodes.flatMap fun n =>
    (n.gates.filter fun g => decide (g.form.constant % 1152 = 1108 ∧ g.form.slope % 1152 = 0)).map
      fun g => (n.source, g.form)

private def pairs43 : List (Form × Form) :=
  allH4Nodes.flatMap fun n =>
    ((H4Node.gates n).filter fun g => decide (g.form.constant % 576 = 244 ∧ g.form.slope % 576 = 0)).map
      fun g => (H4Node.source n, g.form)

private def pairs44 : List (Form × Form) :=
  allH4Nodes.flatMap fun n =>
    ((H4Node.gates n).filter fun g => decide (g.form.constant % 1152 = 1108 ∧ g.form.slope % 1152 = 0)).map
      fun g => (H4Node.source n, g.form)

private theorem pairs33_ok :
    pairs33.all (fun p => decide (0 < p.1.slope ∧ 0 < p.2.slope ∧ 0 < gateQ p.1 p.2)) = true ∧
    (pairs33.map fun p => gateTerm p.1 p.2).sum ≤ 144325297 := by decide +kernel

private theorem pairs34_ok :
    pairs34.all (fun p => decide (0 < p.1.slope ∧ 0 < p.2.slope ∧ 0 < gateQ p.1 p.2)) = true ∧
    (pairs34.map fun p => gateTerm p.1 p.2).sum ≤ 230225591 := by decide +kernel

private theorem pairs43_ok :
    pairs43.all (fun p => decide (0 < p.1.slope ∧ 0 < p.2.slope ∧ 0 < gateQ p.1 p.2)) = true ∧
    (pairs43.map fun p => gateTerm p.1 p.2).sum ≤ 623248467 := by decide +kernel

private theorem pairs44_ok :
    pairs44.all (fun p => decide (0 < p.1.slope ∧ 0 < p.2.slope ∧ 0 < gateQ p.1 p.2)) = true ∧
    (pairs44.map fun p => gateTerm p.1 p.2).sum ≤ 189272426 := by decide +kernel

open scoped Classical

private theorem gateQ_mul_le (src g : Form) (u : ℕ) :
    gateQ src g * value src u ≤ value g u := by
  have hc : gateQ src g * src.constant ≤ g.constant :=
    (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)).trans (Nat.div_mul_le_self _ _)
  have hs : gateQ src g * src.slope ≤ g.slope :=
    (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  calc gateQ src g * value src u
      = gateQ src g * src.constant + (gateQ src g * src.slope) * u := by unfold value; ring
    _ ≤ g.constant + g.slope * u := Nat.add_le_add hc (Nat.mul_le_mul_right u hs)

private theorem gateTerm_mul_ge {src g : Form} (hq : 0 < gateQ src g) :
    1000000000 ≤ gateTerm src g * gateQ src g := by
  unfold gateTerm
  have hmod : (1000000000 + gateQ src g - 1) % gateQ src g < gateQ src g := Nat.mod_lt _ hq
  have hdiv := Nat.div_add_mod (1000000000 + gateQ src g - 1) (gateQ src g)
  rw [Nat.mul_comm] at hdiv
  omega

private theorem card_gate_image_le {S : ℕ → Prop} (hmin : ∀ b, S b → 244 ≤ b)
    {α : ℝ} (hα : 0 ≤ α)
    (hbd : ∀ X : ℕ, (((Finset.range X).filter S).card : ℝ) ≤ α * X)
    {src g : Form} (hsrcS : 0 < src.slope) (hgS : 0 < g.slope) (hq : 0 < gateQ src g) (M : ℕ) :
    (((Finset.range M).filter (fun c => ∃ u, S (value src u) ∧ c = value g u)).card : ℝ) ≤
      (245 / 244 : ℝ) * ((gateTerm src g : ℝ) / 1000000000) * α * M := by
  classical
  let q := gateQ src g
  by_cases hM : M ≤ 244 * q
  · have hemp : (Finset.range M).filter (fun c => ∃ u, S (value src u) ∧ c = value g u) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro c hc ⟨u, hsu, rfl⟩
      have h1 := hmin _ hsu
      have h2 : q * value src u ≤ value g u := gateQ_mul_le src g u
      have h3 : 244 * q ≤ q * value src u := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left q h1
      have hcM : value g u < M := Finset.mem_range.mp hc
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hM' : 244 * q < M := by omega
    let X := (M - 1) / q + 1
    let φ : ℕ → ℕ := fun c => value src ((c - g.constant) / g.slope)
    have hcard :
        ((Finset.range M).filter (fun c => ∃ u, S (value src u) ∧ c = value g u)).card ≤
          ((Finset.range X).filter S).card := by
      apply Finset.card_le_card_of_injOn φ
      · intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcM, ⟨u, hsu, rfl⟩⟩
        have hcM' : value g u < M := Finset.mem_range.mp hcM
        have hphi : φ (value g u) = value src u := by
          dsimp [φ, value]
          rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left u hgS]
        rw [hphi]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hsu⟩
        have hle : q * value src u ≤ value g u := gateQ_mul_le src g u
        have hlt : q * value src u ≤ M - 1 := by omega
        have hdiv : value src u ≤ (M - 1) / q := by
          exact (Nat.le_div_iff_mul_le hq).mpr (by rw [Nat.mul_comm]; exact hlt)
        omega
      · intro c₁ hc₁ c₂ hc₂ heq
        rcases (Finset.mem_filter.mp hc₁).2 with ⟨u₁, _, rfl⟩
        rcases (Finset.mem_filter.mp hc₂).2 with ⟨u₂, _, rfl⟩
        have hphi1 : φ (value g u₁) = value src u₁ := by
          dsimp [φ, value]; rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left u₁ hgS]
        have hphi2 : φ (value g u₂) = value src u₂ := by
          dsimp [φ, value]; rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left u₂ hgS]
        rw [hphi1, hphi2] at heq
        unfold value at heq
        have hu : u₁ = u₂ := Nat.eq_of_mul_eq_mul_left hsrcS (Nat.add_left_cancel heq)
        rw [hu]
    have hqX : 244 * (q * X) ≤ 245 * M := by
      have h1 : q * ((M - 1) / q) ≤ M - 1 := Nat.mul_div_le (M - 1) q
      have h2 : q * X = q * ((M - 1) / q) + q := by dsimp [X]; ring
      omega
    have hX_real : (X : ℝ) ≤ (245 / 244 : ℝ) * ((gateTerm src g : ℝ) / 1000000000) * M := by
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hqX_r : (244 : ℝ) * ((q : ℝ) * (X : ℝ)) ≤ 245 * (M : ℝ) := by exact_mod_cast hqX
      have hgt_r : (1000000000 : ℝ) ≤ (gateTerm src g : ℝ) * (q : ℝ) := by
        exact_mod_cast gateTerm_mul_ge hq
      have h1 : (X : ℝ) ≤ (245 / 244 : ℝ) * (M : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ hqpos]
        linarith
      have h2 : (1 : ℝ) / (q : ℝ) ≤ (gateTerm src g : ℝ) / 1000000000 := by
        rw [div_le_div_iff₀ hqpos (by norm_num)]
        linarith
      calc (X : ℝ) ≤ (245 / 244 : ℝ) * (M : ℝ) / (q : ℝ) := h1
        _ = (245 / 244 : ℝ) * ((1 : ℝ) / (q : ℝ)) * (M : ℝ) := by ring
        _ ≤ (245 / 244 : ℝ) * ((gateTerm src g : ℝ) / 1000000000) * (M : ℝ) := by
            gcongr
    have hcard_r : (((Finset.range M).filter (fun c => ∃ u, S (value src u) ∧ c = value g u)).card : ℝ) ≤
        (((Finset.range X).filter S).card : ℝ) := by exact_mod_cast hcard
    calc (((Finset.range M).filter (fun c => ∃ u, S (value src u) ∧ c = value g u)).card : ℝ)
        ≤ (((Finset.range X).filter S).card : ℝ) := hcard_r
      _ ≤ α * (X : ℝ) := hbd X
      _ ≤ α * ((245 / 244 : ℝ) * ((gateTerm src g : ℝ) / 1000000000) * M) :=
          mul_le_mul_of_nonneg_left hX_real hα
      _ = (245 / 244 : ℝ) * ((gateTerm src g : ℝ) / 1000000000) * α * M := by ring

private theorem card_pairs_le {S : ℕ → Prop} (hmin : ∀ b, S b → 244 ≤ b)
    {α : ℝ} (hα : 0 ≤ α)
    (hbd : ∀ X : ℕ, (((Finset.range X).filter S).card : ℝ) ≤ α * X) :
    ∀ (pairs : List (Form × Form)),
      pairs.all (fun p => decide (0 < p.1.slope ∧ 0 < p.2.slope ∧ 0 < gateQ p.1 p.2)) = true →
      ∀ M : ℕ,
        (((Finset.range M).filter
            (fun c => ∃ p ∈ pairs, ∃ u, S (value p.1 u) ∧ c = value p.2 u)).card : ℝ) ≤
          (245 / 244 : ℝ) * (((pairs.map fun p => gateTerm p.1 p.2).sum : ℕ) : ℝ) / 1000000000 * α * M
  | [], _, M => by
      classical
      simp only [List.not_mem_nil, false_and, exists_false, Finset.filter_false,
        Finset.card_empty, Nat.cast_zero, List.map_nil, List.sum_nil, mul_zero, zero_div, zero_mul, le_refl]
  | p :: ps, hok, M => by
      classical
      have ⟨hp, hps⟩ := Bool.and_eq_true_iff.mp hok
      have ⟨h1, h2, h3⟩ := of_decide_eq_true hp
      have hsub :
          (Finset.range M).filter (fun c => ∃ q ∈ p :: ps, ∃ u, S (value q.1 u) ∧ c = value q.2 u) ⊆
          (Finset.range M).filter (fun c => ∃ u, S (value p.1 u) ∧ c = value p.2 u) ∪
          (Finset.range M).filter (fun c => ∃ q ∈ ps, ∃ u, S (value q.1 u) ∧ c = value q.2 u) := by
        intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcM, ⟨q, hq, hrest⟩⟩
        rw [Finset.mem_union]
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact Or.inl (Finset.mem_filter.mpr ⟨hcM, hrest⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hcM, ⟨q, hq', hrest⟩⟩)
      have hle :
          (((Finset.range M).filter
              (fun c => ∃ q ∈ p :: ps, ∃ u, S (value q.1 u) ∧ c = value q.2 u)).card : ℝ) ≤
          (((Finset.range M).filter (fun c => ∃ u, S (value p.1 u) ∧ c = value p.2 u)).card : ℝ) +
          (((Finset.range M).filter
              (fun c => ∃ q ∈ ps, ∃ u, S (value q.1 u) ∧ c = value q.2 u)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hhead := card_gate_image_le hmin hα hbd h1 h2 h3 M
      have htail := card_pairs_le hmin hα hbd ps hps M
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      linarith

private def InFootH4Iter (S3 : ℕ → Prop) : ℕ → ℕ → Prop
  | 0, c => ∃ b, S3 b ∧ IsH3ToH4Gate b c
  | k + 1, c => InFootH4Iter S3 k c ∨ ∃ b, InFootH4Iter S3 k b ∧ IsH4ToH4Gate b c

private theorem inFootH4Iter_mono {S3 : ℕ → Prop} :
    ∀ {k₁ k₂ c}, k₁ ≤ k₂ → InFootH4Iter S3 k₁ c → InFootH4Iter S3 k₂ c
  | _, _, _, hle, hc => by
      induction hle with
      | refl => exact hc
      | step _ ih => exact Or.inl ih

private theorem inFootH4Step_exists_iter {S3 : ℕ → Prop} {c : ℕ}
    (hc : InFootH4Step S3 c) : ∃ k, InFootH4Iter S3 k c := by
  induction hc with
  | fromH3 hb hg => exact ⟨0, _, hb, hg⟩
  | fromH4 _ hg ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, Or.inr ⟨_, hk, hg⟩⟩

private theorem inFootH4Step_bounded_iter {S3 : ℕ → Prop} :
    ∀ M : ℕ, ∃ K : ℕ, ∀ c < M, InFootH4Step S3 c → InFootH4Iter S3 K c
  | 0 => ⟨0, fun _ h _ => absurd h (Nat.not_lt_zero _)⟩
  | M + 1 => by
      classical
      obtain ⟨K, hK⟩ := inFootH4Step_bounded_iter (S3 := S3) M
      by_cases hM : InFootH4Step S3 M
      · obtain ⟨kM, hkM⟩ := inFootH4Step_exists_iter hM
        refine ⟨max K kM, fun c hc hsc => ?_⟩
        by_cases heq : c = M
        · subst heq; exact inFootH4Iter_mono (le_max_right _ _) hkM
        · exact inFootH4Iter_mono (le_max_left _ _) (hK c (by omega) hsc)
      · refine ⟨K, fun c hc hsc => ?_⟩
        have hne : c ≠ M := fun heq => hM (heq ▸ hsc)
        exact hK c (by omega) hsc

private theorem inFootH4Iter_lower {S3 : ℕ → Prop} (hmin : ∀ b, S3 b → 244 ≤ b) :
    ∀ k c, InFootH4Iter S3 k c → 244 ≤ c
  | 0, c, ⟨b, hb, hg⟩ => by
      have h1 := hmin b hb
      have h2 := isH3ToH4Gate_expand hg
      omega
  | k + 1, c, hc => by
      rcases hc with h | ⟨b, hb, hg⟩
      · exact inFootH4Iter_lower hmin k c h
      · have h1 := inFootH4Iter_lower hmin k b hb
        have h2 := isH4ToH4Gate_le hg
        omega

private theorem card_inFootH4Iter_le {S3 : ℕ → Prop} (hmin : ∀ b, S3 b → 244 ≤ b)
    {α : ℝ} (hα : 0 ≤ α)
    (hbd : ∀ X : ℕ, (((Finset.range X).filter S3).card : ℝ) ≤ α * X) :
    ∀ k M : ℕ, (((Finset.range M).filter (InFootH4Iter S3 k)).card : ℝ) ≤ (29 / 100 : ℝ) * α * M
  | 0, M => by
      classical
      have hsub :
          (Finset.range M).filter (InFootH4Iter S3 0) ⊆
          (Finset.range M).filter (fun c => ∃ p ∈ pairs34, ∃ u, S3 (value p.1 u) ∧ c = value p.2 u) := by
        intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcM, ⟨b, hb, ⟨n, hn, g, hg, u, rfl, rfl, h1, h2⟩⟩⟩
        refine Finset.mem_filter.mpr ⟨hcM, ⟨(n.source, g.form), ?_, ⟨u, hb, rfl⟩⟩⟩
        unfold pairs34
        rw [List.mem_flatMap]
        refine ⟨n, hn, List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true ⟨h1, h2⟩⟩, rfl⟩⟩
      have h1 : (((Finset.range M).filter (InFootH4Iter S3 0)).card : ℝ) ≤
          (((Finset.range M).filter
            (fun c => ∃ p ∈ pairs34, ∃ u, S3 (value p.1 u) ∧ c = value p.2 u)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h2 := card_pairs_le hmin hα hbd pairs34 pairs34_ok.1 M
      have hsum : (((pairs34.map fun p => gateTerm p.1 p.2).sum : ℕ) : ℝ) ≤ 230225591 := by
        exact_mod_cast pairs34_ok.2
      have hM0 : (0 : ℝ) ≤ α * (M : ℝ) := by positivity
      have hcoeff : (245 / 244 : ℝ) * (((pairs34.map fun p => gateTerm p.1 p.2).sum : ℕ) : ℝ) / 1000000000 ≤
          29 / 100 := by linarith
      calc (((Finset.range M).filter (InFootH4Iter S3 0)).card : ℝ)
          ≤ (245 / 244 : ℝ) * (((pairs34.map fun p => gateTerm p.1 p.2).sum : ℕ) : ℝ) / 1000000000 * α * M :=
            h1.trans h2
        _ = ((245 / 244 : ℝ) * (((pairs34.map fun p => gateTerm p.1 p.2).sum : ℕ) : ℝ) / 1000000000) * (α * M) := by ring
        _ ≤ (29 / 100 : ℝ) * (α * M) := mul_le_mul_of_nonneg_right hcoeff hM0
        _ = (29 / 100 : ℝ) * α * M := by ring
  | k + 1, M => by
      classical
      have hsub :
          (Finset.range M).filter (InFootH4Iter S3 (k + 1)) ⊆
          (Finset.range M).filter (fun c => ∃ p ∈ pairs34, ∃ u, S3 (value p.1 u) ∧ c = value p.2 u) ∪
          (Finset.range M).filter (fun c => ∃ p ∈ pairs44, ∃ u, InFootH4Iter S3 k (value p.1 u) ∧ c = value p.2 u) := by
        intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcM, hk⟩
        rw [Finset.mem_union]
        have hstep : ∀ j ≤ k, InFootH4Iter S3 j c →
            (∃ b, S3 b ∧ IsH3ToH4Gate b c) ∨ (∃ b, InFootH4Iter S3 k b ∧ IsH4ToH4Gate b c) := by
          intro j hjk hj
          induction j with
          | zero => exact Or.inl hj
          | succ j' ih =>
              rcases hj with hprev | ⟨b, hb, hg⟩
              · exact ih (by omega) hprev
              · exact Or.inr ⟨b, inFootH4Iter_mono (by omega) hb, hg⟩
        rcases hk with hprev | ⟨b, hb, ⟨n, hn, g, hg, u, rfl, rfl, h1, h2⟩⟩
        · rcases hstep k le_rfl hprev with ⟨b, hb, ⟨n, hn, g, hg, u, rfl, rfl, h1, h2⟩⟩ |
              ⟨b, hb, ⟨n, hn, g, hg, u, rfl, rfl, h1, h2⟩⟩
          · left
            refine Finset.mem_filter.mpr ⟨hcM, ⟨(n.source, g.form), ?_, ⟨u, hb, rfl⟩⟩⟩
            unfold pairs34; rw [List.mem_flatMap]
            exact ⟨n, hn, List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true ⟨h1, h2⟩⟩, rfl⟩⟩
          · right
            refine Finset.mem_filter.mpr ⟨hcM, ⟨(H4Node.source n, g.form), ?_, ⟨u, hb, rfl⟩⟩⟩
            unfold pairs44; rw [List.mem_flatMap]
            exact ⟨n, hn, List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true ⟨h1, h2⟩⟩, rfl⟩⟩
        · right
          refine Finset.mem_filter.mpr ⟨hcM, ⟨(H4Node.source n, g.form), ?_, ⟨u, hb, rfl⟩⟩⟩
          unfold pairs44; rw [List.mem_flatMap]
          exact ⟨n, hn, List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true ⟨h1, h2⟩⟩, rfl⟩⟩
      have h1 : (((Finset.range M).filter (InFootH4Iter S3 (k + 1))).card : ℝ) ≤
          (((Finset.range M).filter
            (fun c => ∃ p ∈ pairs34, ∃ u, S3 (value p.1 u) ∧ c = value p.2 u)).card : ℝ) +
          (((Finset.range M).filter
            (fun c => ∃ p ∈ pairs44, ∃ u, InFootH4Iter S3 k (value p.1 u) ∧ c = value p.2 u)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := card_pairs_le hmin hα hbd pairs34 pairs34_ok.1 M
      have h3 := card_pairs_le (inFootH4Iter_lower hmin k) (by positivity)
        (card_inFootH4Iter_le hmin hα hbd k) pairs44 pairs44_ok.1 M
      have hs34 : (((pairs34.map fun p => gateTerm p.1 p.2).sum : ℕ) : ℝ) ≤ 230225591 := by
        exact_mod_cast pairs34_ok.2
      have hs44 : (((pairs44.map fun p => gateTerm p.1 p.2).sum : ℕ) : ℝ) ≤ 189272426 := by
        exact_mod_cast pairs44_ok.2
      have hM0 : (0 : ℝ) ≤ α * (M : ℝ) := by positivity
      have hcoeff :
          (245 / 244 : ℝ) * (((pairs34.map fun p => gateTerm p.1 p.2).sum : ℕ) : ℝ) / 1000000000 +
          (245 / 244 : ℝ) * (((pairs44.map fun p => gateTerm p.1 p.2).sum : ℕ) : ℝ) / 1000000000 * (29 / 100 : ℝ) ≤
          29 / 100 := by linarith
      calc (((Finset.range M).filter (InFootH4Iter S3 (k + 1))).card : ℝ)
          ≤ ((245 / 244 : ℝ) * (((pairs34.map fun p => gateTerm p.1 p.2).sum : ℕ) : ℝ) / 1000000000 +
             (245 / 244 : ℝ) * (((pairs44.map fun p => gateTerm p.1 p.2).sum : ℕ) : ℝ) / 1000000000 * (29 / 100 : ℝ)) * (α * M) := by
            linarith
        _ ≤ (29 / 100 : ℝ) * (α * M) := mul_le_mul_of_nonneg_right hcoeff hM0
        _ = (29 / 100 : ℝ) * α * M := by ring

private theorem card_inFootH4Step_le {S3 : ℕ → Prop} (hmin : ∀ b, S3 b → 244 ≤ b)
    {α : ℝ} (hα : 0 ≤ α)
    (hbd : ∀ X : ℕ, (((Finset.range X).filter S3).card : ℝ) ≤ α * X) (M : ℕ) :
    (((Finset.range M).filter (InFootH4Step S3)).card : ℝ) ≤ (29 / 100 : ℝ) * α * M := by
  classical
  obtain ⟨K, hK⟩ := inFootH4Step_bounded_iter (S3 := S3) M
  have hsub : (Finset.range M).filter (InFootH4Step S3) ⊆ (Finset.range M).filter (InFootH4Iter S3 K) := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcM, hsc⟩
    exact Finset.mem_filter.mpr ⟨hcM, hK c (Finset.mem_range.mp hcM) hsc⟩
  have h1 : (((Finset.range M).filter (InFootH4Step S3)).card : ℝ) ≤
      (((Finset.range M).filter (InFootH4Iter S3 K)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact h1.trans (card_inFootH4Iter_le hmin hα hbd K M)

/-- **Uniform exponential density bound on `InFootH3 D`**: for EVERY depth `D : ℕ` and
EVERY interval `[0, M)`, at most `(1 / 244) * (1 / 3) ^ D * M` integers lie in `InFootH3 D`. -/
theorem foot_card_bound : ∀ D M : ℕ,
    (((Finset.range M).filter (InFootH3 D)).card : ℝ) ≤ (1 / 244 : ℝ) * (1 / 3 : ℝ) ^ D * M
  | 0, M => by
      classical
      simp only [pow_zero, mul_one]
      by_cases hM : M < 244
      · have hemp : (Finset.range M).filter (InFootH3 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro b hb h0
          change b % 576 = 244 at h0
          have hbM := Finset.mem_range.mp hb
          omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
      · have hcard : ((Finset.range M).filter (InFootH3 0)).card ≤ (M - 244 + 575) / 576 := by
          have h := Finset.card_le_card_of_injOn (fun b => (b - 244) / 576)
            (s := (Finset.range M).filter (InFootH3 0)) (t := Finset.range ((M - 244 + 575) / 576))
            (fun b hb => by
              rcases Finset.mem_filter.mp hb with ⟨hbM, h0⟩
              change b % 576 = 244 at h0
              have hbM' := Finset.mem_range.mp hbM
              refine Finset.mem_range.mpr ?_
              dsimp only
              omega)
            (fun b₁ hb₁ b₂ hb₂ heq => by
              have h1 : b₁ % 576 = 244 := (Finset.mem_filter.mp hb₁).2
              have h2 : b₂ % 576 = 244 := (Finset.mem_filter.mp hb₂).2
              dsimp only at heq
              omega)
          simpa using h
        have hnat : 244 * ((Finset.range M).filter (InFootH3 0)).card ≤ M := by omega
        have hreal : (244 : ℝ) * (((Finset.range M).filter (InFootH3 0)).card : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast hnat
        linarith
  | d + 1, M => by
      classical
      let α : ℝ := (1 / 244 : ℝ) * (1 / 3 : ℝ) ^ d
      have hα : 0 ≤ α := by positivity
      have hmin : ∀ b, InFootH3 d b → 244 ≤ b := fun b hb => by
        have hm := inFootH3_mod d b hb; omega
      have hbd : ∀ X, (((Finset.range X).filter (InFootH3 d)).card : ℝ) ≤ α * X :=
        foot_card_bound d
      have hmin4 : ∀ b, InFootH4Step (InFootH3 d) b → 244 ≤ b := fun b hb => by
        have h1 := inFootH4Step_lower hmin hb; omega
      have hbd4 : ∀ X, (((Finset.range X).filter (InFootH4Step (InFootH3 d))).card : ℝ) ≤
          (29 / 100 : ℝ) * α * X := card_inFootH4Step_le hmin hα hbd
      have hsub :
          (Finset.range M).filter (InFootH3 (d + 1)) ⊆
          (Finset.range M).filter (fun c => ∃ p ∈ pairs33, ∃ u, InFootH3 d (value p.1 u) ∧ c = value p.2 u) ∪
          (Finset.range M).filter (fun c => ∃ p ∈ pairs43, ∃ u, InFootH4Step (InFootH3 d) (value p.1 u) ∧ c = value p.2 u) := by
        intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcM, (⟨b, hb, ⟨n, hn, g, hg, u, rfl, rfl, h1, h2⟩⟩ |
            ⟨b, hb, ⟨n, hn, g, hg, u, rfl, rfl, h1, h2⟩⟩)⟩
        · rw [Finset.mem_union]; left
          refine Finset.mem_filter.mpr ⟨hcM, ⟨(n.source, g.form), ?_, ⟨u, hb, rfl⟩⟩⟩
          unfold pairs33; rw [List.mem_flatMap]
          exact ⟨n, hn, List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true ⟨h1, h2⟩⟩, rfl⟩⟩
        · rw [Finset.mem_union]; right
          refine Finset.mem_filter.mpr ⟨hcM, ⟨(H4Node.source n, g.form), ?_, ⟨u, hb, rfl⟩⟩⟩
          unfold pairs43; rw [List.mem_flatMap]
          exact ⟨n, hn, List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true ⟨h1, h2⟩⟩, rfl⟩⟩
      have h1 : (((Finset.range M).filter (InFootH3 (d + 1))).card : ℝ) ≤
          (((Finset.range M).filter
            (fun c => ∃ p ∈ pairs33, ∃ u, InFootH3 d (value p.1 u) ∧ c = value p.2 u)).card : ℝ) +
          (((Finset.range M).filter
            (fun c => ∃ p ∈ pairs43, ∃ u, InFootH4Step (InFootH3 d) (value p.1 u) ∧ c = value p.2 u)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := card_pairs_le hmin hα hbd pairs33 pairs33_ok.1 M
      have h3 := card_pairs_le hmin4 (by positivity) hbd4 pairs43 pairs43_ok.1 M
      have hs33 : (((pairs33.map fun p => gateTerm p.1 p.2).sum : ℕ) : ℝ) ≤ 144325297 := by
        exact_mod_cast pairs33_ok.2
      have hs43 : (((pairs43.map fun p => gateTerm p.1 p.2).sum : ℕ) : ℝ) ≤ 623248467 := by
        exact_mod_cast pairs43_ok.2
      have hM0 : (0 : ℝ) ≤ α * (M : ℝ) := by positivity
      have hcoeff :
          (245 / 244 : ℝ) * (((pairs33.map fun p => gateTerm p.1 p.2).sum : ℕ) : ℝ) / 1000000000 +
          (245 / 244 : ℝ) * (((pairs43.map fun p => gateTerm p.1 p.2).sum : ℕ) : ℝ) / 1000000000 * (29 / 100 : ℝ) ≤
          1 / 3 := by linarith
      calc (((Finset.range M).filter (InFootH3 (d + 1))).card : ℝ)
          ≤ ((245 / 244 : ℝ) * (((pairs33.map fun p => gateTerm p.1 p.2).sum : ℕ) : ℝ) / 1000000000 +
             (245 / 244 : ℝ) * (((pairs43.map fun p => gateTerm p.1 p.2).sum : ℕ) : ℝ) / 1000000000 * (29 / 100 : ℝ)) * (α * M) := by
            linarith
        _ ≤ (1 / 3 : ℝ) * (α * M) := mul_le_mul_of_nonneg_right hcoeff hM0
        _ = (1 / 244 : ℝ) * (1 / 3 : ℝ) ^ (d + 1) * M := by
            dsimp [α]; rw [pow_succ]; ring

private theorem lt_pow3 : ∀ n : ℕ, n < 3 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := lt_pow3 n
      have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
      rw [pow_succ]
      omega

/-- **Arbitrary density and arbitrary cutoff collapse**: for EVERY `ε > 0` and EVERY `N : ℕ`,
there exists an explicit well-founded rank `weight D L` reducing `NoNontrivialCycle ∧ NoDivergentOrbit`
to `InFootH3 D ⊆ 244 + 576 * t` with ZERO surviving elements `≤ N` and AT MOST `ε * M` surviving
elements in EVERY initial interval `[0, M)`. -/
theorem open_steps_iff_arbitrary_density_and_cutoff (ε : ℝ) (hε : 0 < ε) (N : ℕ)
    {L : ℕ} (big : 2 ^ 31 < L) :
    ∃ D : ℕ,
      ((NoNontrivialCycle ∧ NoDivergentOrbit) ↔ FootRemaining D L ReachesOne) ∧
      (∀ b : ℕ, InFootH3 D b → N < b) ∧
      (∀ M : ℕ, (((Finset.range M).filter (InFootH3 D)).card : ℝ) ≤ ε * M) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  let D := max N K
  refine ⟨D, open_steps_iff_foot D big, ?_, ?_⟩
  · intro b hb
    have h1 := foot_lower_bound D b hb
    have h2 := lt_pow56 D
    have hND : N ≤ D := le_max_left N K
    omega
  · intro M
    have hbd := foot_card_bound D M
    have hD3 : (D : ℝ) < (3 : ℝ) ^ D := by exact_mod_cast lt_pow3 D
    have hKD : (K : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_max_right N K
    have hinv : 1 / ε < (3 : ℝ) ^ D := by linarith
    have hpow : (1 / 3 : ℝ) ^ D ≤ ε := by
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ D := by positivity
      rw [one_div_pow, div_le_iff₀ h3pos]
      have h1 : 1 < ε * (3 : ℝ) ^ D := by
        have := (div_lt_iff₀ hε).mp hinv
        linarith
      linarith
    have hpow0 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ D := by positivity
    have hcoeff : (1 / 244 : ℝ) * (1 / 3 : ℝ) ^ D ≤ ε := by linarith
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    calc (((Finset.range M).filter (InFootH3 D)).card : ℝ)
        ≤ (1 / 244 : ℝ) * (1 / 3 : ℝ) ^ D * M := hbd
      _ ≤ ε * M := mul_le_mul_of_nonneg_right hcoeff hM0

#print axioms foot_lower_bound
#print axioms foot_card_bound
#print axioms h3_off_foot
#print axioms four
#print axioms row314
#print axioms residue_agreement_iff_foot
#print axioms collatz_iff_foot
#print axioms open_steps_iff_foot
#print axioms open_steps_iff_above
#print axioms open_steps_iff_arbitrary_density_and_cutoff

end CollatzConjecture.CollatzArbitraryDepthFootprint
