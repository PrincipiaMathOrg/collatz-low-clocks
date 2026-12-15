import Collatz.Community.Ledger.ThreeRow224Price
import Collatz.Community.Ledger.LowRowAffineCover

/-! # 41-grade ladder and Row-224 height-4 certificate checker above Row-224 height 3 alone

Defines the 41-grade ladder on `ThreeRow224Price.W (fun b => L ^ grade b) (L ^ 40)`:
* `grade 0`: row 224 exact height 3 (`244 + 576 * t`) — the single remaining arithmetic progression.
* `grade 1..36`: the 36 residue classes mod 36 of row 224 exact height 4 (`1108 + 1152 * t`),
  ordered strictly acyclically via `h4Grade`.
* `grade 37`: row 314 off `ownTwoFive`.
* `grade 38`: row 314 `ownTwoFive` (`2098 + 2304 * t`).
* `grade 39`: row 224 exact height 5 (`1684 + 2304 * t`).
* `grade 40`: row 224 exact heights 6 and 7 (`2836 + 4608 * t` and `532 + 9216 * t`).
* Outside `Live`: `L^40 * ThreeRow303Closed.weight b`, preserving 100% of row 303 and all earlier
  high-height and off-bottom reductions via `ThreeRow224Price.criterion`.
-/

namespace CollatzConjecture.Row224HeightFourAboveThreeCerts

open ThreeLowPairRank (Q)
open ThreeCompanionSevenRank (Cheap7)
open ThreeRow224Price (Live live_of_cheap)
open ThreeHeightSixGateCertificates (Form Gate value upper endpoint Avoids Safe safe_at connects)
open private endpoints_labels mod_val avoids_at from
  Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

def h4GradeList : List ℕ :=
  [4, 1, 5, 16, 27, 21, 6, 31, 22, 11, 2, 17, 23, 28, 7, 35, 32, 12, 8, 3, 24, 13, 29, 18, 36, 33, 9, 19, 25, 14, 10, 30, 26, 15, 34, 20]

def h4Grade (r : ℕ) : ℕ :=
  h4GradeList.getD (r % 36) 0

private theorem h4Grade_bounds_fin :
    (List.range 36).all (fun r => decide (1 ≤ h4Grade r ∧ h4Grade r ≤ 36)) = true := by
  decide +kernel

theorem h4Grade_bounds (r : ℕ) : 1 ≤ h4Grade r ∧ h4Grade r ≤ 36 := by
  have hm : r % 36 ∈ List.range 36 := List.mem_range.mpr (Nat.mod_lt r (by decide))
  have h := of_decide_eq_true (List.all_eq_true.mp h4Grade_bounds_fin (r % 36) hm)
  simpa only [h4Grade, Nat.mod_mod] using h

def grade (b : ℕ) : ℕ :=
  if b % 288 = 244 then
    if b % 64 ≠ 20 then 0
    else if b % 128 ≠ 20 then h4Grade ((b / 1152) % 36)
    else if b % 256 ≠ 20 then 39
    else 40
  else if b % 2304 = 2098 then 38
  else 37

noncomputable abbrev weight (L : ℕ) := ThreeRow224Price.W (fun b => L ^ grade b) (L ^ 40)

theorem grade_le (b : ℕ) : grade b ≤ 40 := by
  unfold grade
  have hb := (h4Grade_bounds ((b / 1152) % 36)).2
  split_ifs <;> omega

theorem cheaper {L cap b c : ℕ} (margin : cap < L) (bp : 0 < b) (bl : Live b) (cl : Live c)
    (g : grade c < grade b) (bound : c ≤ cap * b) : weight L c < weight L b := by
  have lp : 0 < L := by omega
  rw [weight, ThreeRow224Price.at_live cl, ThreeRow224Price.at_live bl]
  calc L ^ grade c * c ≤ L ^ grade c * (cap * b) := Nat.mul_le_mul_left _ bound
    _ < L ^ grade c * (L * b) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right margin bp) (Nat.pow_pos lp)
    _ = L ^ (grade c + 1) * b := by rw [Nat.pow_succ, Nat.mul_assoc]
    _ ≤ L ^ grade b * b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right lp g)

theorem live224 {b : ℕ} (row : b % 288 = 244) (lo : b % 1024 ≠ 20) : Live b :=
  live_of_cheap (Or.inl ⟨row, by omega⟩) (Or.inl row)

def ValidGateH4 (callerGrade cap : ℕ) (source : Form) (g : Gate) : Prop :=
  0 < g.form.constant ∧ 2 ^ g.clocks ∣ g.form.slope ∧ Safe g.form ∧
  g.form.slope % 288 = 0 ∧
  ((g.form.constant % 576 = 244 ∧ g.form.slope % 576 = 0 ∧ 0 < callerGrade) ∨
   (g.form.constant % 1152 = 1108 ∧ g.form.slope % 1152 = 0 ∧
    (List.range 36).all (fun k =>
      decide (h4Grade (((g.form.constant / 1152) + (g.form.slope / 1152) * k) % 36) < callerGrade)) = true)) ∧
  g.form.constant ≤ cap * source.constant ∧ g.form.slope ≤ cap * source.slope

instance (callerGrade cap : ℕ) (source : Form) (g : Gate) :
    Decidable (ValidGateH4 callerGrade cap source g) := by
  unfold ValidGateH4
  infer_instance

structure H4Node where
  seed : ℕ
  clocks : ℕ
  gates : List Gate

def H4Node.source (n : H4Node) : Form := ⟨1108 + 1152 * n.seed, 41472⟩

def H4Node.Valid (n : H4Node) : Prop :=
  n.seed < 36 ∧ 2 ^ n.clocks ∣ (41472 : ℕ) ∧
  n.gates.all (fun g => decide (ValidGateH4 (h4Grade n.seed) (2 ^ 31) n.source g)) = true ∧
  connects (endpoint n.source n.clocks) n.gates (endpoint (upper n.source) n.clocks) = true

instance (n : H4Node) : Decidable n.Valid := by
  unfold H4Node.Valid
  infer_instance

private theorem gateH4_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L cap callerGrade : ℕ} {source : Form} {g : Gate}
    (margin : cap < L) (ok : ValidGateH4 callerGrade cap source g) (t : ℕ)
    (bp : 0 < value source t) (bl : Live (value source t))
    (hgrade : callerGrade ≤ grade (value source t))
    (below : TriplingAgreementBelowWith (weight L) P (value source t)) :
    P (value g.entry t) ↔ P (value g.exit t) := by
  obtain ⟨pos, precise, safe, _, kind, base, slope⟩ := ok
  obtain ⟨cheap, _, unit⟩ := safe_at safe t
  have cpos : 0 < value g.form t := by unfold value; omega
  have size : value g.form t ≤ cap * value source t := calc
    value g.form t = g.form.constant + g.form.slope * t := rfl
    _ ≤ cap * source.constant + (cap * source.slope) * t :=
      Nat.add_le_add base (Nat.mul_le_mul_right t slope)
    _ = cap * value source t := by unfold value; ring
  have ⟨cl, hg⟩ : Live (value g.form t) ∧ grade (value g.form t) < grade (value source t) := by
    rcases kind with ⟨r576, s576, hpos⟩ | ⟨r1152, s1152, hltAll⟩
    · have hc576 := mod_val g.form t 576 244 r576 s576
      have hc288 : value g.form t % 288 = 244 := by omega
      have hc64 : value g.form t % 64 ≠ 20 := by omega
      refine ⟨live_of_cheap cheap (Or.inl hc288), ?_⟩
      have hgc : grade (value g.form t) = 0 := by
        simp only [grade, ite_eq_left hc288, ite_eq_left hc64]
      omega
    · have hc1152 := mod_val g.form t 1152 1108 r1152 s1152
      have hc288 : value g.form t % 288 = 244 := by omega
      have hc64 : ¬ value g.form t % 64 ≠ 20 := by omega
      have hc128 : value g.form t % 128 ≠ 20 := by omega
      refine ⟨live_of_cheap cheap (Or.inl hc288), ?_⟩
      have hdiv : value g.form t / 1152 = g.form.constant / 1152 + (g.form.slope / 1152) * t := by
        unfold value
        have hc1 : g.form.constant = 1108 + 1152 * (g.form.constant / 1152) := by omega
        have hs1 : g.form.slope = 1152 * (g.form.slope / 1152) := by omega
        have heq : g.form.constant + g.form.slope * t =
            1108 + 1152 * (g.form.constant / 1152 + (g.form.slope / 1152) * t) := by
          calc g.form.constant + g.form.slope * t
              = (1108 + 1152 * (g.form.constant / 1152)) + (1152 * (g.form.slope / 1152)) * t := by
                  conv_lhs => rw [hc1, hs1]
            _ = 1108 + 1152 * (g.form.constant / 1152 + (g.form.slope / 1152) * t) := by ring
        rw [heq]
        omega
      have hmod : (value g.form t / 1152) % 36 =
          ((g.form.constant / 1152) + (g.form.slope / 1152) * (t % 36)) % 36 := by
        rw [hdiv]
        have ht : t = 36 * (t / 36) + t % 36 := (Nat.div_add_mod t 36).symm
        have heq : g.form.constant / 1152 + (g.form.slope / 1152) * t =
            (g.form.constant / 1152 + (g.form.slope / 1152) * (t % 36)) +
            36 * ((g.form.slope / 1152) * (t / 36)) := by
          calc g.form.constant / 1152 + (g.form.slope / 1152) * t
              = g.form.constant / 1152 + (g.form.slope / 1152) * (36 * (t / 36) + t % 36) :=
                  congrArg (fun u : ℕ => g.form.constant / 1152 + (g.form.slope / 1152) * u) ht
            _ = (g.form.constant / 1152 + (g.form.slope / 1152) * (t % 36)) +
                36 * ((g.form.slope / 1152) * (t / 36)) := by ring
        rw [heq, Nat.add_mul_mod_self_left]
      have hlt : h4Grade ((value g.form t / 1152) % 36) < callerGrade := by
        rw [hmod]
        exact of_decide_eq_true (List.all_eq_true.mp hltAll (t % 36)
          (List.mem_range.mpr (Nat.mod_lt t (by decide))))
      have hgc : grade (value g.form t) = h4Grade ((value g.form t / 1152) % 36) := by
        simp only [grade, ite_eq_left hc288, ite_eq_right hc64, ite_eq_left hc128]
      omega
  have paid : Q P (value g.form t) :=
    below _ cpos unit (cheaper margin bp bl cl hg size)
  obtain ⟨lo, hi⟩ := endpoints_labels inv (k := t) pos precise
  have forward := lo.symm.trans (paid.trans hi)
  cases h : g.backwards
  · simpa [Gate.entry, Gate.exit, h] using forward
  · simpa [Gate.entry, Gate.exit, h] using forward.symm

private theorem pathH4_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L cap callerGrade : ℕ} {source : Form} {gs : List Gate} {a b : Form}
    (margin : cap < L)
    (safe : gs.all (fun g => decide (ValidGateH4 callerGrade cap source g)) = true)
    (path : connects a gs b = true) (t : ℕ)
    (bp : 0 < value source t) (bl : Live (value source t))
    (hgrade : callerGrade ≤ grade (value source t))
    (below : TriplingAgreementBelowWith (weight L) P (value source t)) :
    P (value a t) ↔ P (value b t) := by
  induction gs generalizing a with
  | nil =>
    rw [show a = b from of_decide_eq_true path]
  | cons g gs ih =>
    have ⟨ok, tail⟩ := Bool.and_eq_true_iff.mp safe
    have ⟨edge, rest⟩ := Bool.and_eq_true_iff.mp path
    rw [show a = g.entry from of_decide_eq_true edge]
    exact (gateH4_sound inv margin (of_decide_eq_true ok) t bp bl hgrade below).trans
      (ih tail rest)

theorem H4Node.pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L : ℕ} (big : 2 ^ 31 < L) {n : H4Node} (ok : n.Valid) (u : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (value n.source u)) :
    Q P (value n.source u) := by
  obtain ⟨hseed, precise, safe, path⟩ := ok
  have hval : value n.source u = 1108 + 1152 * (n.seed + 36 * u) := by
    unfold value H4Node.source; dsimp only; ring
  have bp : 0 < value n.source u := by rw [hval]; omega
  have bl : Live (value n.source u) := live224 (by rw [hval]; omega) (by rw [hval]; omega)
  have hgrade : h4Grade n.seed ≤ grade (value n.source u) := by
    have h288 : value n.source u % 288 = 244 := by rw [hval]; omega
    have h64 : ¬ value n.source u % 64 ≠ 20 := by rw [hval]; omega
    have h128 : value n.source u % 128 ≠ 20 := by rw [hval]; omega
    have hq : (value n.source u / 1152) % 36 = n.seed := by rw [hval]; omega
    simp only [grade, ite_eq_left h288, ite_eq_right h64, ite_eq_left h128, hq]
    exact le_rfl
  have pos0 : 0 < n.source.constant := by unfold H4Node.source; dsimp only; omega
  obtain ⟨lo, hi⟩ := endpoints_labels inv (k := u) pos0 precise
  exact lo.trans ((pathH4_sound inv big safe path u bp bl hgrade below).trans hi.symm)

#print axioms h4Grade_bounds
#print axioms grade_le
#print axioms cheaper
#print axioms H4Node.pay

end CollatzConjecture.Row224HeightFourAboveThreeCerts
