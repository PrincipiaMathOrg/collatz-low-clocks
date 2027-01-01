import Mathlib.Tactic

namespace GateBridge

/-- Shortcut map: halve even inputs, `(3n+1)/2` on odd inputs. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def B (k : ℕ) : ℕ := 10 + 144 * k

def X (k : ℕ) : ℕ := 89 + 1296 * k

/-- The source attached to the helper `B v`. -/
def src (v : ℕ) : ℕ := 39 + 576 * v

/-- Survival of every iterate up to the binary size. -/
def Live (N : ℕ) : Prop := ∀ a : ℕ, a ≤ Nat.size N → N ≤ T^[a] N

def OorAt (v : ℕ) : Prop := Live (src v)

structure Ray where
  parentBase : ℕ
  parentStride : ℕ
  sourceBase : ℕ
  sourceStride : ℕ
  deriving DecidableEq

def ray0 : Ray := ⟨615, 576, 154, 144⟩

def Hit (r : Ray) (c : ℕ) : Prop :=
  0 < r.parentStride ∧ c % 144 = 10 ∧
    ∃ t : ℕ, c = r.parentBase + r.parentStride * t ∧
      Live (r.sourceBase + r.sourceStride * t)

def AltHit (rays : List Ray) (v : ℕ) : Prop :=
  ∃ r ∈ rays, r ≠ ray0 ∧ Hit r (B v)

def Small (b : ℕ) : Prop := ∃ i : ℕ, 0 < T^[i] b ∧ 196609 * T^[i] b ≤ b

/-- A fixed bridge datum from the helper source `src v` to `X k`. -/
structure Bridge (k v q w L m : ℕ) where
  hv : 1 ≤ v ∧ v < k
  hm : m = 0 ∨ m = 3
  hw : Odd w ∧ 17 + 243 * v = 2 ^ q * w
  hcore : ∀ j : ℕ, j < L → 4 * B k ≤ T^[j] (T^[q + 6] (src v))
  hbridge : T^[L] (T^[q + 6] (src v)) = T^[m] (X k)

def GateReady {k v q w L m : ℕ} (br : Bridge k v q w L m) : Prop :=
  Small (B k) ∧ Small (B v)

def PrefixSafe {k v q w L m : ℕ} (_br : Bridge k v q w L m) : Prop :=
  ∀ a : ℕ, 1 ≤ a → a ≤ q + L + 6 → src v < T^[a] (src v)

def TailSafe {k v q w L m : ℕ} (_br : Bridge k v q w L m) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ Nat.size (src v) - (q + L + 6) →
    src v ≤ T^[j] (T^[m] (X k))

theorem T_of_odd {n : ℕ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  unfold T
  rw [if_neg (by omega)]

theorem T_of_even {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := by
  unfold T
  rw [if_pos h]

theorem step1 (v : ℕ) : T (39 + 576 * v) = 59 + 864 * v := by
  rw [T_of_odd (by omega)]
  omega

theorem step2 (v : ℕ) : T (59 + 864 * v) = 89 + 1296 * v := by
  rw [T_of_odd (by omega)]
  omega

theorem step3 (v : ℕ) : T (89 + 1296 * v) = 134 + 1944 * v := by
  rw [T_of_odd (by omega)]
  omega

theorem step4 (v : ℕ) : T (134 + 1944 * v) = 67 + 972 * v := by
  rw [T_of_even (by omega)]
  omega

theorem step5 (v : ℕ) : T (67 + 972 * v) = 101 + 1458 * v := by
  rw [T_of_odd (by omega)]
  omega

theorem t1 (v : ℕ) : T^[1] (src v) = 59 + 864 * v := by
  rw [Function.iterate_one]
  exact step1 v

theorem t2 (v : ℕ) : T^[2] (src v) = 89 + 1296 * v := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', t1]
  exact step2 v

theorem t3 (v : ℕ) : T^[3] (src v) = 134 + 1944 * v := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', t2]
  exact step3 v

theorem t4 (v : ℕ) : T^[4] (src v) = 67 + 972 * v := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply', t3]
  exact step4 v

theorem t5 (v : ℕ) : T^[5] (src v) = 101 + 1458 * v := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply', t4]
  exact step5 v

theorem t3X (k : ℕ) : T^[3] (X k) = 101 + 1458 * k := by
  have h1 : T^[1] (X k) = 134 + 1944 * k := by
    rw [Function.iterate_one]
    exact step3 k
  have h2 : T^[2] (X k) = 67 + 972 * k := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', h1]
    exact step4 k
  rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', h2]
  exact step5 k

theorem tower {v q w : ℕ} (hw : Odd w) (h : 17 + 243 * v = 2 ^ q * w) :
    ∀ j : ℕ, j ≤ q + 1 →
      T^[5 + j] (src v) + 1 = 3 ^ (j + 1) * 2 ^ (q + 1 - j) * w := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.add_zero, Nat.zero_add, Nat.sub_zero]
    rw [t5]
    calc (101 + 1458 * v) + 1 = 6 * (17 + 243 * v) := by ring
      _ = 6 * (2 ^ q * w) := by rw [h]
      _ = 3 ^ 1 * 2 ^ (q + 1) * w := by
        have e2 : (2 : ℕ) ^ (q + 1) = 2 ^ q * 2 := pow_succ 2 q
        rw [e2]; ring
  | succ j ih =>
    intro hj
    have hjq : j ≤ q := by omega
    have ih' := ih (by omega)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, q + 1 - j = k + 1 := ⟨q - j, by omega⟩
    have hw1 : 0 < w := by
      obtain ⟨t, ht⟩ := hw
      omega
    have hM : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → 0 < a * b * c := by
      intro a b c ha hb hc
      exact Nat.mul_pos (Nat.mul_pos ha hb) hc
    have hpos : 0 < 3 ^ (j + 1) * 2 ^ k * w :=
      hM _ _ _ (by positivity) (by positivity) hw1
    have hx1 : T^[5 + j] (src v) + 1 = 2 * (3 ^ (j + 1) * 2 ^ k * w) := by
      have e2 : (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      rw [ih', hk, e2]
      ring
    have hxodd : (T^[5 + j] (src v)) % 2 = 1 := by omega
    have hstep : T^[5 + (j + 1)] (src v) + 1 = 3 * (3 ^ (j + 1) * 2 ^ k * w) := by
      have e : T^[5 + (j + 1)] (src v) = T (T^[5 + j] (src v)) := by
        rw [show 5 + (j + 1) = (5 + j) + 1 from rfl, Function.iterate_succ_apply']
      rw [e, T_of_odd hxodd]
      omega
    rw [hstep]
    have hkk : q + 1 - (j + 1) = k := by omega
    have e3 : (3 : ℕ) ^ (j + 1 + 1) = 3 ^ (j + 1) * 3 := pow_succ 3 (j + 1)
    rw [hkk, e3]
    ring

theorem tower_mono {v q w : ℕ} (hw : Odd w) (h : 17 + 243 * v = 2 ^ q * w) :
    ∀ j : ℕ, j ≤ q + 1 → T^[5] (src v) ≤ T^[5 + j] (src v) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp
  | succ j ih =>
    intro hj
    have hjq : j ≤ q := by omega
    have ih' := ih (by omega)
    have hA := tower hw h j (by omega)
    have hB := tower hw h (j + 1) hj
    obtain ⟨k, hk⟩ : ∃ k : ℕ, q + 1 - j = k + 1 := ⟨q - j, by omega⟩
    have hkk : q + 1 - (j + 1) = k := by omega
    have hw1 : 0 < w := by
      obtain ⟨t, ht⟩ := hw
      omega
    have hpos : 0 < 3 ^ (j + 1) * 2 ^ (q + 1 - j) * w := by
      rw [hk]
      positivity
    have hrel : 2 * (3 ^ (j + 1 + 1) * 2 ^ (q + 1 - (j + 1)) * w)
        = 3 * (3 ^ (j + 1) * 2 ^ (q + 1 - j) * w) := by
      have e3 : (3 : ℕ) ^ (j + 1 + 1) = 3 ^ (j + 1) * 3 := pow_succ 3 (j + 1)
      have e2 : (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      rw [hkk, hk, e3, e2]
      ring
    have hle : T^[5 + j] (src v) ≤ T^[5 + (j + 1)] (src v) := by
      omega
    exact le_trans ih' hle

theorem bridge_hit {k v q w L m : ℕ} (br : Bridge k v q w L m) :
    T^[q + L + 6] (src v) = T^[m] (X k) := by
  calc T^[q + L + 6] (src v) = T^[L] (T^[q + 6] (src v)) := by
        rw [show q + L + 6 = L + (q + 6) by ring, Function.iterate_add_apply]
    _ = T^[m] (X k) := br.hbridge

theorem prefixSafe {k v q w L m : ℕ} (br : Bridge k v q w L m) : PrefixSafe br := by
  intro a ha1 ha2
  obtain ⟨hv1, hvk⟩ := br.hv
  have hsrc5 : src v < T^[5] (src v) := by
    rw [t5]
    unfold src
    omega
  by_cases h5 : a ≤ 5
  · interval_cases a
    · rw [t1]; unfold src; omega
    · rw [t2]; unfold src; omega
    · rw [t3]; unfold src; omega
    · rw [t4]; unfold src; omega
    · rw [t5]; unfold src; omega
  by_cases h6 : a ≤ q + 6
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, a = 5 + j ∧ j ≤ q + 1 := ⟨a - 5, by omega, by omega⟩
    rw [hj.1]
    exact lt_of_lt_of_le hsrc5 (tower_mono br.hw.1 br.hw.2 j hj.2)
  by_cases htau : a = q + L + 6
  · rw [htau, bridge_hit br]
    rcases br.hm with rfl | rfl
    · simp only [Function.iterate_zero_apply]
      unfold src X
      omega
    · rw [t3X]
      unfold src
      omega
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, a = (q + 6) + j ∧ j < L :=
      ⟨a - (q + 6), by omega, by omega⟩
    rw [hj.1, show (q + 6) + j = j + (q + 6) by ring, Function.iterate_add_apply]
    have hcore := br.hcore j hj.2
    unfold src B at *
    omega

theorem oor_iff_tailSafe {k v q w L m : ℕ} (br : Bridge k v q w L m) :
    OorAt v ↔ TailSafe br := by
  constructor
  · intro hlive j hj1 hj2
    have hle : q + L + 6 + j ≤ Nat.size (src v) := by omega
    have h := hlive (q + L + 6 + j) hle
    rw [show q + L + 6 + j = j + (q + L + 6) by ring, Function.iterate_add_apply,
      bridge_hit br] at h
    exact h
  · intro htail a ha
    by_cases ha0 : a = 0
    · rw [ha0]
      simp
    by_cases hata : a ≤ q + L + 6
    · have hlt := prefixSafe br a (by omega) hata
      exact le_of_lt hlt
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, a = (q + L + 6) + j ∧ 1 ≤ j ∧
          j ≤ Nat.size (src v) - (q + L + 6) := ⟨a - (q + L + 6), by omega, by omega, by omega⟩
      have h := htail j hj.2.1 hj.2.2
      rw [hj.1, show (q + L + 6) + j = j + (q + L + 6) by ring,
        Function.iterate_add_apply, bridge_hit br]
      exact h

theorem longBridge_oor {k v q w L m : ℕ} (br : Bridge k v q w L m)
    (hsize : Nat.size (src v) ≤ q + L + 6) : OorAt v := by
  apply (oor_iff_tailSafe br).mpr
  intro j hj1 hj2
  omega

#print axioms prefixSafe
#print axioms oor_iff_tailSafe
#print axioms longBridge_oor

end GateBridge
