import Collatz.Community.Ledger.OneFamilySourceArmPayment
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

/-! # Retained Sparse subprogressions: a sound contact checker (part lean-35d77164c893)

Definitions and soundness for the five-family arm-payment census. Every name below is checked in
the kernel and carries a soundness theorem.

* `apart F G`: the slope gcd separates the constants, so `value F t ≠ value G v` (`apart_sound`).
* `armOk A S`: some fixed-word iterate `T^i (value A k)` is, for every `k`, a positive `Keep`
  donor below `value S k` (`armOk_sound`).
* `nonlive S`: some fixed-word iterate `T^j (value S k)` with `j ≤ Nat.size S.constant` lies in
  `(0, value S k)`, so `¬ live (value S k)` for every `k` (`nonlive_sound`).
* `leafOk d B S`: both arms of `B` are paid (`paid`), or `S` is nonlive, or after at most `d`
  parity splits of `k` each half is (`leaf_sound`).
* `crt`: a certified least solution `t0` of `pb + ps t ≡ a (mod s)` gives `t = t0 + M k`, where
  `M = s / gcd(ps, s)`.
* `contactOk q a s t0`: the CRT data and `leafOk 1` on the contact (`contactOk_sound`).
* `rayOk q`: for every family `(a, s)`, `q`'s parents avoid it (`apart`), or a listed `t0` passes
  `contactOk`. The only exception is ray `hard` on family `(600250618, 452984832)`.

`chunkOk i` checks `rayOk` on every ray decoded from chunk `i` of
`TriplingMersenneSupport.chunks`. -/

namespace CollatzConjecture.OneFamilyRetainedArmContacts

open Function
open TriplingOneFamilySparseRequests (RequestRay source parent drops)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport
open OneFamilySourceArmPayment (ArmPaid)

set_option maxRecDepth 100000

/-- The five retained Sparse subprogressions `a + s v`. -/
def families : List (ℕ × ℕ) :=
  [(10500346,71663616),(600250618,452984832),
   (64248058,286654464),(399671975242,626913312768),
   (238209274,2579890176)]

/-- The request ray whose parent progression is exactly the second family. -/
def hard : RequestRay := ⟨659455, 497664, 600250618, 452984832⟩

/-! ## Separated forms -/

def apart (F G : Form) : Bool :=
  F.constant % Nat.gcd F.slope G.slope ≠ G.constant % Nat.gcd F.slope G.slope

theorem apart_sound {F G : Form} (h : apart F G = true) (t w : ℕ) : value F t ≠ value G w := by
  unfold apart at h
  generalize hg : Nat.gcd F.slope G.slope = g at h
  have da : g ∣ F.slope := hg ▸ Nat.gcd_dvd_left _ _
  have db : g ∣ G.slope := hg ▸ Nat.gcd_dvd_right _ _
  obtain ⟨a, ha⟩ := da
  obtain ⟨b, hb⟩ := db
  intro e
  change F.constant + F.slope * t = G.constant + G.slope * w at e
  rw [ha, hb] at e
  have e2 : (F.constant + g * (a * t)) % g = (G.constant + g * (b * w)) % g := by
    rw [← mul_assoc, ← mul_assoc, e]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at e2
  exact (of_decide_eq_true h) e2

/-! ## Uniform leaves -/

/-- Uniformly `0 < F < S`. -/
def below (F S : Form) : Bool :=
  decide (0 < F.constant) && decide (F.constant < S.constant) && decide (F.slope ≤ S.slope)

theorem below_sound {F S : Form} (h : below F S = true) (k : ℕ) :
    0 < value F k ∧ value F k < value S k := by
  simp only [below, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have : F.slope * k ≤ S.slope * k := Nat.mul_le_mul_right k h3
  change 0 < F.constant + F.slope * k ∧ F.constant + F.slope * k < S.constant + S.slope * k
  omega

/-- Uniformly even, or uniformly prime to `3`. -/
def keeps (F : Form) : Bool :=
  decide (F.slope % 2 = 0 ∧ F.constant % 2 = 0) || decide (F.slope % 3 = 0 ∧ F.constant % 3 ≠ 0)

theorem mod_value {F : Form} {m : ℕ} (h : F.slope % m = 0) (k : ℕ) :
    value F k % m = F.constant % m := by
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
  change (F.constant + F.slope * k) % m = _
  rw [hc, mul_assoc, Nat.add_mul_mod_self_left]

theorem keeps_sound {F : Form} (h : keeps F = true) (k : ℕ) :
    OneFamilyRetainedSource.Keep (value F k) := by
  simp only [keeps, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ((mod_value h1 k).trans h2)
  · exact Or.inr (Or.inl ((mod_value h1 k).trans_ne h2))

/-- A fixed-word iterate of the arm is a retained positive donor below the source. -/
def armOk (A S : Form) : Bool :=
  (List.range 64).any fun i =>
    decide (A.slope % 2^i = 0) && below (endpoint A i) S && keeps (endpoint A i)

theorem armOk_sound {A S : Form} (h : armOk A S = true) (k : ℕ) :
    ∃ w : ℕ, (0 < w ∧ w < value S k ∧ OneFamilyRetainedSource.Keep w) ∧
      ∃ i j : ℕ, shortcutStep^[i] (value A k) = shortcutStep^[j] w := by
  simp only [armOk, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨i, -, ⟨p, b⟩, kp⟩ := h
  obtain ⟨b1, b2⟩ := below_sound b k
  exact ⟨value (endpoint A i) k, ⟨b1, b2, keeps_sound kp k⟩, i, 0,
    endpoint_value A i k (Nat.dvd_of_mod_eq_zero p)⟩

theorem drops_of_iterate (n : ℕ) : ∀ j f x, j ≤ f → 0 < shortcutStep^[j] x →
    shortcutStep^[j] x < n → drops n f x = true
  | 0, 0, x, _, h1, h2 => by
    show decide (0 < x ∧ x < n) = true
    exact decide_eq_true ⟨h1, h2⟩
  | 0, f+1, x, _, h1, h2 => by
    show (decide (0 < x ∧ x < n) || drops n f (shortcutStep x)) = true
    rw [decide_eq_true ⟨h1, h2⟩]
    rfl
  | j+1, 0, x, h, _, _ => absurd h (by omega)
  | j+1, f+1, x, h, h1, h2 => by
    show (decide (0 < x ∧ x < n) || drops n f (shortcutStep x)) = true
    rw [drops_of_iterate n j f (shortcutStep x) (by omega) h1 h2, Bool.or_true]

/-- A fixed-word iterate of the source drops below it within `Nat.size` steps. -/
def nonlive (S : Form) : Bool :=
  (List.range 64).any fun j =>
    decide (S.slope % 2^j = 0) && decide (j ≤ Nat.size S.constant) && below (endpoint S j) S

theorem nonlive_sound {S : Form} (h : nonlive S = true) (k : ℕ) :
    ¬ OneFamilyRetainedSource.live (value S k) := by
  simp only [nonlive, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨j, -, ⟨p, sz⟩, b⟩ := h
  obtain ⟨b1, b2⟩ := below_sound b k
  rw [← endpoint_value S j k (Nat.dvd_of_mod_eq_zero p)] at b1 b2
  intro alive
  have hs : Nat.size S.constant ≤ Nat.size (value S k) :=
    Nat.size_le_size (Nat.le_add_right S.constant (S.slope * k))
  have d := drops_of_iterate (value S k) j (Nat.size (value S k)) (value S k) (by omega) b1 b2
  have a : drops (value S k) (Nat.size (value S k)) (value S k) = false := alive
  exact Bool.noConfusion (d.symm.trans a)

/-- Both arms paid. -/
def paid (B S : Form) : Bool := decide (0 < B.constant) && armOk B S && armOk (upper B) S

theorem paid_sound {B S : Form} (h : paid B S = true) (k : ℕ) :
    ArmPaid (value S k) (value B k) := by
  simp only [paid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨pos, lo⟩, hi⟩ := h
  have up := armOk_sound hi k
  rw [upper_value B k pos] at up
  exact And.intro (armOk_sound lo k) up

def half (F : Form) (r : ℕ) : Form := ⟨F.constant + F.slope * r, 2 * F.slope⟩

theorem value_half (F : Form) (k : ℕ) : value F k = value (half F (k % 2)) (k / 2) := by
  change F.constant + F.slope * k = (F.constant + F.slope * (k % 2)) + 2 * F.slope * (k / 2)
  have h := Nat.mod_add_div k 2
  calc F.constant + F.slope * k = F.constant + F.slope * (k % 2 + 2 * (k / 2)) := by rw [h]
    _ = _ := by ring

def leafOk : ℕ → Form → Form → Bool
  | 0, B, S => paid B S || nonlive S
  | d+1, B, S => paid B S || nonlive S ||
      (leafOk d (half B 0) (half S 0) && leafOk d (half B 1) (half S 1))

theorem leaf_sound : ∀ d B S, leafOk d B S = true → ∀ k,
    OneFamilyRetainedSource.live (value S k) → ArmPaid (value S k) (value B k)
  | 0, B, S, h, k, alive => by
    simp only [leafOk, Bool.or_eq_true] at h
    rcases h with h | h
    · exact paid_sound h k
    · exact absurd alive (nonlive_sound h k)
  | d+1, B, S, h, k, alive => by
    simp only [leafOk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | h) | ⟨h0, h1⟩
    · exact paid_sound h k
    · exact absurd alive (nonlive_sound h k)
    · rw [value_half S k] at alive ⊢
      rw [value_half B k]
      rcases Nat.mod_two_eq_zero_or_one k with r | r
      · rw [r] at alive ⊢
        exact leaf_sound d _ _ h0 _ alive
      · rw [r] at alive ⊢
        exact leaf_sound d _ _ h1 _ alive

/-! ## Contacts -/

theorem crt {pb ps a s t0 t v : ℕ} (hs : 0 < s) (sol : a ≤ pb + ps * t0)
    (div : (pb + ps * t0 - a) % s = 0)
    (cop : Nat.gcd (ps / Nat.gcd ps s) (s / Nat.gcd ps s) = 1)
    (least : t0 < s / Nat.gcd ps s ∨ pb + ps * (t0 - s / Nat.gcd ps s) < a)
    (e : pb + ps * t = a + s * v) : ∃ k, t = t0 + s / Nat.gcd ps s * k := by
  have gpos : 0 < Nat.gcd ps s := Nat.gcd_pos_of_pos_right _ hs
  have hM0 : 0 < s / Nat.gcd ps s := Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_right ps s)) gpos
  have hps : ps = Nat.gcd ps s * (ps / Nat.gcd ps s) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left ps s)).symm
  have hss : s = Nat.gcd ps s * (s / Nat.gcd ps s) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right ps s)).symm
  generalize Nat.gcd ps s = g at gpos hM0 hps hss cop least ⊢
  generalize s / g = M at hM0 hss cop least ⊢
  generalize ps / g = p at hps cop
  obtain ⟨v0, hv0⟩ := Nat.dvd_of_mod_eq_zero div
  have e0 : pb + ps * t0 = a + s * v0 := by omega
  have key : (p : ℤ) * ((t : ℤ) - t0) = M * ((v : ℤ) - v0) := by
    have e' : (pb : ℤ) + ps * t = a + s * v := by exact_mod_cast e
    have e0' : (pb : ℤ) + ps * t0 = a + s * v0 := by exact_mod_cast e0
    have hps' : (ps : ℤ) = g * p := by exact_mod_cast hps
    have hss' : (s : ℤ) = g * M := by exact_mod_cast hss
    have g0 : (g : ℤ) ≠ 0 := by exact_mod_cast gpos.ne'
    apply mul_left_cancel₀ g0
    rw [hps', hss'] at e' e0'
    linear_combination e' - e0'
  have dvd : (M : ℤ) ∣ (t : ℤ) - t0 := by
    have h1 : (M : ℤ) ∣ (p : ℤ) * ((t : ℤ) - t0) := ⟨_, key⟩
    exact Int.dvd_of_dvd_mul_right_of_gcd_one h1 (by
      show Nat.gcd M p = 1
      rw [Nat.gcd_comm]
      exact cop)
  obtain ⟨c, hc⟩ := dvd
  by_cases c0 : 0 ≤ c
  · refine ⟨c.toNat, ?_⟩
    have hct : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg c0
    have : (t : ℤ) = t0 + M * c.toNat := by rw [hct]; linarith
    exact_mod_cast this
  · exfalso
    have c1 : c ≤ -1 := by omega
    have hM0' : (0 : ℤ) < M := by exact_mod_cast hM0
    have tle : (t : ℤ) + M ≤ t0 := by nlinarith
    have tle' : t + M ≤ t0 := by exact_mod_cast tle
    rcases least with l | l
    · omega
    · have : ps * t ≤ ps * (t0 - M) := Nat.mul_le_mul_left _ (by omega)
      omega

def contactOk (q : RequestRay) (a s t0 : ℕ) : Bool :=
  decide (0 < s) && decide (a ≤ q.parentBase + q.parentStride * t0) &&
  decide ((q.parentBase + q.parentStride * t0 - a) % s = 0) &&
  decide (Nat.gcd (q.parentStride / Nat.gcd q.parentStride s)
    (s / Nat.gcd q.parentStride s) = 1) &&
  (decide (t0 < s / Nat.gcd q.parentStride s) ||
    decide (q.parentBase + q.parentStride * (t0 - s / Nat.gcd q.parentStride s) < a)) &&
  leafOk 1 ⟨q.parentBase + q.parentStride * t0, q.parentStride * (s / Nat.gcd q.parentStride s)⟩
    ⟨q.sourceBase + q.sourceStride * t0, q.sourceStride * (s / Nat.gcd q.parentStride s)⟩

theorem contactOk_sound {q : RequestRay} {a s t0 : ℕ} (h : contactOk q a s t0 = true) {t v : ℕ}
    (address : parent q t = a + s * v) (alive : OneFamilyRetainedSource.live (source q t)) :
    ArmPaid (source q t) (a + s * v) := by
  simp only [contactOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hs, sol⟩, div⟩, cop⟩, least⟩, leaf⟩ := h
  obtain ⟨k, rfl⟩ := crt hs sol div cop least address
  have hS : source q (t0 + s / Nat.gcd q.parentStride s * k) =
      value ⟨q.sourceBase + q.sourceStride * t0,
        q.sourceStride * (s / Nat.gcd q.parentStride s)⟩ k := by
    show q.sourceBase + q.sourceStride * (t0 + s / Nat.gcd q.parentStride s * k) =
      (q.sourceBase + q.sourceStride * t0) + q.sourceStride * (s / Nat.gcd q.parentStride s) * k
    ring
  have hP : a + s * v = value ⟨q.parentBase + q.parentStride * t0,
      q.parentStride * (s / Nat.gcd q.parentStride s)⟩ k := by
    rw [← address]
    show q.parentBase + q.parentStride * (t0 + s / Nat.gcd q.parentStride s * k) =
      (q.parentBase + q.parentStride * t0) + q.parentStride * (s / Nat.gcd q.parentStride s) * k
    ring
  rw [hS] at alive ⊢
  rw [hP]
  exact leaf_sound 1 _ _ leaf k alive

/-- Least contact parameters `(a, t0)` of the 172 certified contacts. -/
def cands : List (ℕ × ℕ) :=
  [(10500346,72918),
   (600250618,4168406),
   (64248058,446166),
   (399671975242,2775499827),
   (238209274,1654230),
   (399671975242,2710448),
   (600250618,639752),
   (600250618,290227),
   (600250618,872769),
   (600250618,523244),
   (600250618,173718),
   (600250618,756261),
   (600250618,406735),
   (600250618,57210),
   (600250618,367899),
   (600250618,18374),
   (600250618,717424),
   (600250618,600916),
   (600250618,251391),
   (600250618,950441),
   (600250618,484408),
   (600250618,134882),
   (600250618,833933),
   (600250618,96046),
   (600250618,795097),
   (600250618,445571),
   (600250618,1028114),
   (600250618,678588),
   (600250618,329063),
   (600250618,212555),
   (600250618,911605),
   (600250618,652698),
   (600250618,303172),
   (600250618,1002223),
   (600250618,536189),
   (600250618,885714),
   (600250618,419681),
   (600250618,70155),
   (600250618,769206),
   (600250618,924551),
   (600250618,575025),
   (600250618,225500),
   (600250618,458517),
   (600250618,108991),
   (600250618,1041059),
   (600250618,691534),
   (600250618,342008),
   (10500346,36),
   (64248058,228),
   (600250618,92426),
   (600250618,458005),
   (600250618,859312),
   (600250618,56698),
   (600250618,95535),
   (600250618,232242),
   (600250618,997396),
   (600250618,1036232),
   (600250618,929420),
   (600250618,579894),
   (238209274,188),
   (600250618,836241),
   (600250618,22977),
   (600250618,61813),
   (600250618,113595),
   (600250618,890318),
   (600250618,191267),
   (600250618,540792),
   (600250618,263825),
   (600250618,613350),
   (600250618,962875),
   (600250618,846367),
   (600250618,147316),
   (600250618,496841),
   (600250618,470951),
   (600250618,742804),
   (600250618,367388),
   (600250618,716913),
   (600250618,17862),
   (600250618,134371),
   (600250618,483896),
   (600250618,833421),
   (600250618,600405),
   (600250618,949930),
   (600250618,250879),
   (600250618,872258),
   (600250618,173207),
   (600250618,522732),
   (600250618,639241),
   (600250618,988766),
   (600250618,289715),
   (600250618,406224),
   (600250618,755749),
   (600250618,328552),
   (600250618,678077),
   (600250618,1027602),
   (600250618,445060),
   (600250618,794585),
   (600250618,911094),
   (600250618,212043),
   (600250618,561568),
   (600250618,363073),
   (600250618,686707),
   (600250618,919724),
   (600250618,984771),
   (600250618,400254),
   (600250618,749779),
   (600250618,167237),
   (600250618,516762),
   (600250618,633271),
   (600250618,347338),
   (600250618,574514),
   (600250618,924039),
   (600250618,224988),
   (600250618,626295),
   (600250618,898148),
   (600250618,670973),
   (600250618,1052),
   (600250618,22897),
   (600250618,44742),
   (600250618,168892),
   (600250618,518417),
   (600250618,497641),
   (600250618,31607),
   (600250618,98514),
   (600250618,54823),
   (600250618,18662),
   (600250618,368187),
   (600250618,610476),
   (600250618,731299),
   (600250618,810727),
   (600250618,538874),
   (600250618,888399),
   (600250618,560450),
   (600250618,819357),
   (600250618,85064),
   (600250618,403765),
   (600250618,520273),
   (600250618,345510),
   (600250618,293729),
   (600250618,60712),
   (600250618,487910),
   (600250618,138384),
   (600250618,732333),
   (600250618,3183),
   (600250618,440443),
   (600250618,222534),
   (600250618,342908),
   (600250618,242599),
   (600250618,67836),
   (600250618,417361),
   (600250618,46540),
   (600250618,840793),
   (600250618,1034974),
   (600250618,568940),
   (600250618,210785),
   (600250618,909835),
   (600250618,560310),
   (600250618,5546),
   (600250618,490998),
   (600250618,141472),
   (600250618,316235),
   (600250618,94725),
   (600250618,320870),
   (399671975242,5221),
   (600250618,527011),
   (600250618,217250),
   (600250618,333759),
   (600250618,508521),
   (600250618,275504),
   (600250618,488306),
   (600250618,274546),
   (600250618,449308)]

def famOk (q : RequestRay) (a s : ℕ) : Bool :=
  apart ⟨q.parentBase, q.parentStride⟩ ⟨a, s⟩ || cands.any fun c => c.1 == a && contactOk q a s c.2

def rayOk (q : RequestRay) : Bool :=
  families.all fun f => decide (q = hard ∧ f = (600250618, 452984832)) || famOk q f.1 f.2

theorem rayOk_sound {q : RequestRay} (ok : rayOk q = true) {a s : ℕ} (tile : (a, s) ∈ families)
    (other : ¬ (q = hard ∧ (a, s) = (600250618, 452984832))) {t v : ℕ}
    (address : parent q t = a + s * v) (alive : OneFamilyRetainedSource.live (source q t)) :
    ArmPaid (source q t) (a + s * v) := by
  have h := List.all_eq_true.mp ok (a, s) tile
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd h other
  · simp only [famOk, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨c, -, -, h⟩
    · exact absurd address (apart_sound h t v)
    · exact contactOk_sound h address alive

/-- Every ray decoded from chunk `i` passes `rayOk`. -/
def chunkOk (i : ℕ) : Bool :=
  match TriplingMersenneSupport.chunks[i]? with
  | some c => (readRows c.1 c.2.1 (unpack c.2.2)).all rayOk
  | none => true

theorem chunkOk_rows {i : ℕ} {c : ℕ × ℕ × String}
    (h : TriplingMersenneSupport.chunks[i]? = some c) (ok : chunkOk i = true) :
    (readRows c.1 c.2.1 (unpack c.2.2)).all rayOk = true := by
  unfold chunkOk at ok
  rw [h] at ok
  exact ok

#print axioms rayOk_sound
end CollatzConjecture.OneFamilyRetainedArmContacts
