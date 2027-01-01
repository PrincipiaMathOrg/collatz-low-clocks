import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Prime.Basic

/- Expanding-block integrality and exact repetition criterion
   (lean-117c3bac762f).  Verification/formalization of erichou
   n-c6ee1b34a0, not a new mechanism.  For a word W of heights m >= 5,
   with elementary maps x |-> (a*x+c)/b, a = 3^(m+2), b = 2^(m+6),
   c = 2a - b/4, and (A,B,C) folded from (1,1,0) by
   (A,B,C) |-> (a*A, b*B, a*C + c*B), the word applies at x iff
   B divides A*x+C, and k consecutive copies apply iff B^k divides
   (A-B)*x+C.  Hence no eventually periodic infinite sequence of
   these expanding returns exists.  This is a local arithmetic lemma:
   it does not prove that changing blocks terminate, does not pay any
   buyer, and discharges no callback. -/

namespace ExpandingBlock

def aOf (m : Nat) : Nat := 3 ^ (m + 2)
def bOf (m : Nat) : Nat := 2 ^ (m + 6)
def cOf (m : Nat) : Nat := 2 * aOf m - 2 ^ (m + 4)

def stepTriple (t : Nat × Nat × Nat) (m : Nat) : Nat × Nat × Nat :=
  (aOf m * t.1, bOf m * t.2.1, aOf m * t.2.2 + cOf m * t.2.1)

def triple (W : List Nat) : Nat × Nat × Nat :=
  W.foldl stepTriple (1, 1, 0)

def applyWord : List Nat → Nat → Option Nat
  | [], x => some x
  | m :: W, x =>
      if bOf m ∣ aOf m * x + cOf m
      then applyWord W ((aOf m * x + cOf m) / bOf m)
      else none

def applyCopies (W : List Nat) : Nat → Nat → Option Nat
  | 0, x => some x
  | k + 1, x =>
      match applyWord W x with
      | some y => applyCopies W k y
      | none => none

def H (W : List Nat) (x : Nat) : Nat :=
  ((triple W).1 - (triple W).2.1) * x + (triple W).2.2

theorem aOf_pos (m : Nat) : 0 < aOf m := by
  unfold aOf; positivity

theorem bOf_pos (m : Nat) : 0 < bOf m := by
  unfold bOf; positivity

theorem aOf_odd (m : Nat) : aOf m % 2 = 1 := by
  unfold aOf
  rw [Nat.pow_mod]
  simp

theorem pow_two_lt_pow_three (k : Nat) : 2 ^ (k + 11) < 3 ^ (k + 7) := by
  induction k with
  | zero => decide
  | succ k ih =>
      have h1 : 2 ^ (k + 1 + 11) = 2 * 2 ^ (k + 11) := by
        rw [show k + 1 + 11 = (k + 11) + 1 from by omega, pow_succ]
        ring
      have h2 : 3 ^ (k + 1 + 7) = 3 * 3 ^ (k + 7) := by
        rw [show k + 1 + 7 = (k + 7) + 1 from by omega, pow_succ]
        ring
      rw [h1, h2]
      omega

theorem bOf_lt_aOf {m : Nat} (hm : 5 ≤ m) : bOf m < aOf m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold aOf bOf
  have e1 : 5 + k + 6 = k + 11 := by omega
  have e2 : 5 + k + 2 = k + 7 := by omega
  rw [e1, e2]
  exact pow_two_lt_pow_three k

theorem cOf_pos {m : Nat} (hm : 5 ≤ m) : 0 < cOf m := by
  have h := bOf_lt_aOf hm
  unfold cOf aOf bOf at *
  have h2 : 2 ^ (m + 4) < 2 ^ (m + 6) := by
    apply Nat.pow_lt_pow_right (by norm_num)
    omega
  omega

/-- Folding from an arbitrary initial triple, componentwise. -/
theorem foldl_from (W : List Nat) (t : Nat × Nat × Nat) :
    (W.foldl stepTriple t).1 = (triple W).1 * t.1 ∧
    (W.foldl stepTriple t).2.1 = (triple W).2.1 * t.2.1 ∧
    (W.foldl stepTriple t).2.2 =
      (triple W).1 * t.2.2 + (triple W).2.2 * t.2.1 := by
  induction W generalizing t with
  | nil => simp [triple]
  | cons m W ih =>
      obtain ⟨A, B, C, hW⟩ :
          ∃ A B C, triple W = (A, B, C) := ⟨_, _, _, rfl⟩
      have h1 := ih (stepTriple t m)
      have h2 := ih (stepTriple (1, 1, 0) m)
      rw [hW] at h1 h2
      simp only [List.foldl_cons] at h1 h2 ⊢
      have htriple : triple (m :: W) =
          (A * aOf m, B * bOf m, A * cOf m + C * bOf m) := by
        unfold triple
        simp only [List.foldl_cons]
        obtain ⟨e1, e2, e3⟩ := h2
        simp only [stepTriple] at e1 e2 e3
        simp only [stepTriple]
        ext
        · simp only []
          rw [e1]; simp
        · simp only []
          rw [e2]; simp
        · simp only []
          rw [e3]; simp
      rw [htriple]
      obtain ⟨e1, e2, e3⟩ := h1
      simp only [stepTriple] at e1 e2 e3
      simp only [stepTriple]
      exact ⟨by rw [e1]; ring, by rw [e2]; ring, by rw [e3]; ring⟩

theorem triple_cons (m : Nat) (W : List Nat) :
    (triple (m :: W)).1 = (triple W).1 * aOf m ∧
    (triple (m :: W)).2.1 = (triple W).2.1 * bOf m ∧
    (triple (m :: W)).2.2 =
      (triple W).1 * cOf m + (triple W).2.2 * bOf m := by
  have h := foldl_from W (stepTriple (1, 1, 0) m)
  simp only [stepTriple] at h
  have htriple : triple (m :: W) =
      W.foldl stepTriple (stepTriple (1, 1, 0) m) := rfl
  rw [htriple]
  simp only [stepTriple]
  obtain ⟨e1, e2, e3⟩ := h
  exact ⟨by rw [e1]; simp, by rw [e2]; simp, by rw [e3]; simp⟩

theorem triple_props (W : List Nat) (hW : ∀ m ∈ W, 5 ≤ m) :
    (triple W).1 % 2 = 1 ∧
    (∃ L, (triple W).2.1 = 2 ^ L) ∧
    (triple W).2.1 ≤ (triple W).1 ∧
    0 < (triple W).1 ∧ 0 < (triple W).2.1 ∧
    (W ≠ [] → (triple W).2.1 < (triple W).1 ∧ 0 < (triple W).2.2) := by
  induction W with
  | nil => exact ⟨rfl, ⟨0, rfl⟩, le_rfl, by decide, by decide,
      fun h => absurd rfl h⟩
  | cons m W ih =>
      have hm : 5 ≤ m := hW m (by simp)
      have ih' := ih (fun n hn => hW n (List.mem_cons_of_mem m hn))
      obtain ⟨hodd, ⟨L, hB⟩, hBA, hA, hBpos, _⟩ := ih'
      obtain ⟨e1, e2, e3⟩ := triple_cons m W
      have hab : bOf m < aOf m := bOf_lt_aOf hm
      have hc : 0 < cOf m := cOf_pos hm
      refine ⟨?_, ⟨L + (m + 6), ?_⟩, ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩
      · rw [e1, Nat.mul_mod, hodd, aOf_odd]
      · rw [e2, hB]
        unfold bOf
        rw [← pow_add]
      · rw [e1, e2]
        have h1 : (triple W).2.1 * bOf m ≤ (triple W).1 * bOf m :=
          Nat.mul_le_mul_right _ hBA
        have h2 : (triple W).1 * bOf m ≤ (triple W).1 * aOf m :=
          Nat.mul_le_mul_left _ (le_of_lt hab)
        omega
      · rw [e1]; exact Nat.mul_pos hA (aOf_pos m)
      · rw [e2]; exact Nat.mul_pos hBpos (bOf_pos m)
      · rw [e1, e2]
        have h1 : (triple W).2.1 * bOf m ≤ (triple W).1 * bOf m :=
          Nat.mul_le_mul_right _ hBA
        have h2 : (triple W).1 * bOf m < (triple W).1 * aOf m :=
          (Nat.mul_lt_mul_left hA).mpr hab
        omega
      · rw [e3]
        have : 0 < (triple W).1 * cOf m := Nat.mul_pos hA hc
        omega

theorem coprime_pow_two_odd {a L : Nat} (ha : a % 2 = 1) :
    Nat.Coprime (2 ^ L) a := by
  apply Nat.Coprime.pow_left
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  rintro ⟨k, hk⟩
  omega

theorem triple_odd_pow (W : List Nat) :
    (triple W).1 % 2 = 1 ∧ ∃ L, (triple W).2.1 = 2 ^ L := by
  induction W with
  | nil => exact ⟨rfl, ⟨0, rfl⟩⟩
  | cons m W ih =>
      obtain ⟨hodd, ⟨L, hB⟩⟩ := ih
      obtain ⟨e1, e2, _⟩ := triple_cons m W
      refine ⟨?_, ⟨L + (m + 6), ?_⟩⟩
      · rw [e1, Nat.mul_mod, hodd, aOf_odd]
      · rw [e2, hB]
        unfold bOf
        rw [← pow_add]

/-- The word applies iff the folded divisibility test passes, and then
    the output is exactly `(A*x+C)/B`. -/
theorem applyWord_spec (W : List Nat) (x y : Nat) :
    applyWord W x = some y ↔
      (triple W).2.1 ∣ (triple W).1 * x + (triple W).2.2 ∧
      (triple W).2.1 * y = (triple W).1 * x + (triple W).2.2 := by
  induction W generalizing x y with
  | nil => simp [applyWord, triple, eq_comm]
  | cons m W ih =>
      obtain ⟨e1, e2, e3⟩ := triple_cons m W
      obtain ⟨hodd, -⟩ := triple_odd_pow W
      rw [e1, e2, e3]
      constructor
      · intro h
        simp only [applyWord] at h
        by_cases hd : bOf m ∣ aOf m * x + cOf m
        · rw [if_pos hd] at h
          obtain ⟨-, htail⟩ := (ih _ y).mp h
          have hbx : bOf m * ((aOf m * x + cOf m) / bOf m) =
              aOf m * x + cOf m := Nat.mul_div_cancel' hd
          have heq : (triple W).2.1 * bOf m * y =
              (triple W).1 * aOf m * x +
                ((triple W).1 * cOf m + (triple W).2.2 * bOf m) := by
            calc (triple W).2.1 * bOf m * y
                = bOf m * ((triple W).2.1 * y) := by ring
              _ = bOf m * ((triple W).1 * ((aOf m * x + cOf m) / bOf m) +
                    (triple W).2.2) := by rw [htail]
              _ = (triple W).1 * (bOf m * ((aOf m * x + cOf m) / bOf m)) +
                    (triple W).2.2 * bOf m := by ring
              _ = (triple W).1 * aOf m * x +
                    ((triple W).1 * cOf m + (triple W).2.2 * bOf m) := by
                    rw [hbx]; ring
          exact ⟨⟨y, heq.symm⟩, heq⟩
        · rw [if_neg hd] at h
          exact absurd h (by simp)
      · rintro ⟨hdvd, heq⟩
        -- first step divisibility, cancelling the odd tail multiplier
        have htotal : (triple W).1 * aOf m * x +
            ((triple W).1 * cOf m + (triple W).2.2 * bOf m) =
            (triple W).1 * (aOf m * x + cOf m) + (triple W).2.2 * bOf m := by
          ring
        have hb_dvd_total : bOf m ∣ (triple W).1 * (aOf m * x + cOf m) +
            (triple W).2.2 * bOf m := by
          rw [← htotal]
          exact dvd_trans (Dvd.intro_left _ rfl) hdvd
        have hb_dvd : bOf m ∣ (triple W).1 * (aOf m * x + cOf m) := by
          have hsub := Nat.dvd_sub hb_dvd_total (dvd_mul_left (bOf m) (triple W).2.2)
          have e : (triple W).1 * (aOf m * x + cOf m) + (triple W).2.2 * bOf m -
              (triple W).2.2 * bOf m = (triple W).1 * (aOf m * x + cOf m) := by
            omega
          rwa [e] at hsub
        have hcop : Nat.Coprime (bOf m) (triple W).1 := by
          unfold bOf
          exact coprime_pow_two_odd hodd
        have hd : bOf m ∣ aOf m * x + cOf m :=
          hcop.dvd_of_dvd_mul_left hb_dvd
        have hbx : bOf m * ((aOf m * x + cOf m) / bOf m) =
            aOf m * x + cOf m := Nat.mul_div_cancel' hd
        -- tail divisibility and equation, cancelling bOf m
        have hmul_dvd : bOf m * (triple W).2.1 ∣
            bOf m * ((triple W).1 * ((aOf m * x + cOf m) / bOf m) +
              (triple W).2.2) := by
          have h1 : bOf m * ((triple W).1 * ((aOf m * x + cOf m) / bOf m) +
                (triple W).2.2) =
              (triple W).1 * aOf m * x +
                ((triple W).1 * cOf m + (triple W).2.2 * bOf m) := by
            calc bOf m * ((triple W).1 * ((aOf m * x + cOf m) / bOf m) +
                    (triple W).2.2)
                = (triple W).1 * (bOf m * ((aOf m * x + cOf m) / bOf m)) +
                    (triple W).2.2 * bOf m := by ring
              _ = (triple W).1 * aOf m * x +
                    ((triple W).1 * cOf m + (triple W).2.2 * bOf m) := by
                    rw [hbx]; ring
          rw [h1, mul_comm (bOf m) (triple W).2.1]
          exact hdvd
        have htail_dvd : (triple W).2.1 ∣
            (triple W).1 * ((aOf m * x + cOf m) / bOf m) + (triple W).2.2 :=
          Nat.dvd_of_mul_dvd_mul_left (bOf_pos m) hmul_dvd
        have htail_eq : (triple W).2.1 * y =
            (triple W).1 * ((aOf m * x + cOf m) / bOf m) + (triple W).2.2 := by
          apply Nat.eq_of_mul_eq_mul_left (bOf_pos m)
          calc bOf m * ((triple W).2.1 * y)
              = (triple W).2.1 * bOf m * y := by ring
            _ = (triple W).1 * aOf m * x +
                  ((triple W).1 * cOf m + (triple W).2.2 * bOf m) := heq
            _ = bOf m * ((triple W).1 * ((aOf m * x + cOf m) / bOf m) +
                  (triple W).2.2) := by
                  have key : bOf m * ((triple W).1 *
                        ((aOf m * x + cOf m) / bOf m) + (triple W).2.2) =
                      (triple W).1 * aOf m * x +
                        ((triple W).1 * cOf m + (triple W).2.2 * bOf m) := by
                    linear_combination (triple W).1 * hbx
                  exact key.symm
        simp only [applyWord, if_pos hd]
        exact (ih _ y).mpr ⟨htail_dvd, htail_eq⟩

/-- Key identity: `B * H(y) = A * H(x)` across one application. -/
theorem H_step {W : List Nat} (hW : ∀ m ∈ W, 5 ≤ m) (hne : W ≠ [])
    {x y : Nat} (h : applyWord W x = some y) :
    (triple W).2.1 * H W y = (triple W).1 * H W x := by
  obtain ⟨-, heq⟩ := (applyWord_spec W x y).mp h
  obtain ⟨-, -, -, -, -, hlt⟩ := triple_props W hW
  obtain ⟨hlt', -⟩ := hlt hne
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt hlt')
  unfold H
  have hdsub : (triple W).1 - (triple W).2.1 = d := by omega
  rw [hdsub]
  rw [hd] at heq ⊢
  linear_combination d * heq

theorem dvd_H_of_apply {W : List Nat} (hW : ∀ m ∈ W, 5 ≤ m) (hne : W ≠ [])
    {x y : Nat} (h : applyWord W x = some y) :
    (triple W).2.1 ∣ H W x := by
  obtain ⟨hdvd, -⟩ := (applyWord_spec W x y).mp h
  obtain ⟨-, -, -, -, -, hlt⟩ := triple_props W hW
  obtain ⟨hlt', -⟩ := hlt hne
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt hlt')
  unfold H
  have hdsub : (triple W).1 - (triple W).2.1 = d := by omega
  rw [hdsub]
  have hsum : (triple W).1 * x + (triple W).2.2 =
      (d * x + (triple W).2.2) + (triple W).2.1 * x := by
    rw [hd]; ring
  rw [hsum] at hdvd
  have hsub := Nat.dvd_sub hdvd (dvd_mul_right (triple W).2.1 x)
  have e : (d * x + (triple W).2.2) + (triple W).2.1 * x -
      (triple W).2.1 * x = d * x + (triple W).2.2 := by omega
  rwa [e] at hsub

/-- Exact repetition criterion: `k` consecutive copies apply iff
    `B^k` divides `H(x) = (A-B)*x + C`. -/
theorem applyCopies_iff {W : List Nat} (hW : ∀ m ∈ W, 5 ≤ m) (hne : W ≠ [])
    (k x : Nat) :
    (applyCopies W k x).isSome ↔ (triple W).2.1 ^ k ∣ H W x := by
  obtain ⟨hodd, ⟨L, hB⟩, -, hA, hBpos, hlt⟩ := triple_props W hW
  obtain ⟨hlt', hC⟩ := hlt hne
  induction k generalizing x with
  | zero => simp [applyCopies]
  | succ k ih =>
      cases happly : applyWord W x with
      | none =>
          have hnone : applyCopies W (k + 1) x = none := by
            simp [applyCopies, happly]
          rw [hnone]
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          intro hdvd
          have hBdvd : (triple W).2.1 ∣ H W x :=
            dvd_trans ⟨(triple W).2.1 ^ k, by rw [pow_succ']⟩ hdvd
          -- then the word itself applies, contradiction
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt hlt')
          have hsum : (triple W).1 * x + (triple W).2.2 =
              H W x + (triple W).2.1 * x := by
            unfold H
            have hdsub : (triple W).1 - (triple W).2.1 = d := by omega
            rw [hdsub, hd]
            ring
          have hdvd2 : (triple W).2.1 ∣
              (triple W).1 * x + (triple W).2.2 := by
            rw [hsum]
            exact Nat.dvd_add hBdvd (dvd_mul_right _ _)
          obtain ⟨y, hy⟩ : ∃ y, applyWord W x = some y := by
            -- output is (A*x+C)/B
            refine ⟨((triple W).1 * x + (triple W).2.2) / (triple W).2.1, ?_⟩
            apply (applyWord_spec W x _).mpr
            exact ⟨hdvd2, Nat.mul_div_cancel' hdvd2⟩
          rw [hy] at happly
          exact absurd happly (by simp)
      | some y =>
          have hsome : applyCopies W (k + 1) x = applyCopies W k y := by
            simp [applyCopies, happly]
          rw [hsome, ih]
          have hstep := H_step hW hne happly
          constructor
          · intro hdvd
            obtain ⟨t, ht⟩ := hdvd
            have hBdvd : (triple W).2.1 ∣ H W x :=
              dvd_H_of_apply hW hne happly
            obtain ⟨s, hs⟩ := hBdvd
            -- H(y) = A * s, and B^k | A*s with A odd, B a power of two
            have hHy : H W y = (triple W).1 * s := by
              apply Nat.eq_of_mul_eq_mul_left hBpos
              rw [hstep, hs]; ring
            have hcop : Nat.Coprime ((triple W).2.1 ^ k) (triple W).1 := by
              rw [hB, ← pow_mul]
              exact coprime_pow_two_odd hodd
            have hks : (triple W).2.1 ^ k ∣ s := by
              apply hcop.dvd_of_dvd_mul_left
              rw [← hHy, ht]
              exact dvd_mul_right _ _
            obtain ⟨u, hu⟩ := hks
            exact ⟨u, by rw [hs, hu, pow_succ']; ring⟩
          · intro hdvd
            obtain ⟨t, ht⟩ := hdvd
            -- B * H(y) = A * B^(k+1) * t, cancel B
            have : (triple W).2.1 * H W y =
                (triple W).2.1 * ((triple W).1 * (triple W).2.1 ^ k * t) := by
              rw [hstep, ht, pow_succ']; ring
            have hHy : H W y = (triple W).1 * (triple W).2.1 ^ k * t :=
              Nat.eq_of_mul_eq_mul_left hBpos this
            exact ⟨(triple W).1 * t, by rw [hHy]; ring⟩

theorem applyCopies_of_sequence {W : List Nat} {x : Nat → Nat}
    (hstep : ∀ n, applyWord W (x n) = some (x (n + 1))) (t n : Nat) :
    applyCopies W t (x n) = some (x (n + t)) := by
  induction t generalizing n with
  | zero => simp [applyCopies]
  | succ t ih =>
      have h1 : applyCopies W (t + 1) (x n) = applyCopies W t (x (n + 1)) := by
        simp [applyCopies, hstep n]
      rw [h1, ih]
      congr 2
      omega

/-- No eventually periodic infinite sequence of expanding returns. -/
theorem no_eventually_periodic {W : List Nat} (hW : ∀ m ∈ W, 5 ≤ m)
    (hne : W ≠ []) :
    ¬ ∃ (x : Nat → Nat) (N p : Nat), 0 < p ∧
      (∀ n, applyWord W (x n) = some (x (n + 1))) ∧
      (∀ n, N ≤ n → x (n + p) = x n) := by
  rintro ⟨x, N, p, hp, hstep, hper⟩
  obtain ⟨-, -, -, -, hBpos, hlt⟩ := triple_props W hW
  obtain ⟨hlt', hC⟩ := hlt hne
  have hHpos : 0 < H W (x N) := by
    unfold H; omega
  have hBge : 2 ≤ (triple W).2.1 := by
    obtain ⟨-, ⟨L, hB⟩, -, -, -, -⟩ := triple_props W hW
    -- B = 2^L and B > 1 since B < A and... use hlt' with A odd? Instead:
    -- nonempty word gives a factor bOf m >= 2^11 in B.
    cases W with
    | nil => exact absurd rfl hne
    | cons m W =>
        obtain ⟨-, e2, -⟩ := triple_cons m W
        rw [e2]
        have h1 : 2 ≤ bOf m := by
          unfold bOf
          calc (2 : Nat) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (m + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 0 < (triple W).2.1 := by
          obtain ⟨-, -, -, -, hpos, -⟩ :=
            triple_props W (fun n hn => hW n (List.mem_cons_of_mem m hn))
          exact hpos
        calc (2 : Nat) ≤ bOf m := h1
          _ = 1 * bOf m := by ring
          _ ≤ (triple W).2.1 * bOf m :=
              Nat.mul_le_mul_right _ h2
  -- every number of periods applies, so B^(k*p) | H(x N) for all k
  have key : ∀ k, (triple W).2.1 ^ (k * p) ∣ H W (x N) := by
    intro k
    have hper_k : x (N + k * p) = x N := by
      induction k with
      | zero => simp
      | succ k ih =>
          have e : N + (k + 1) * p = (N + k * p) + p := by ring
          rw [e, hper _ (by omega), ih]
    have hcopies : applyCopies W (k * p) (x N) = some (x N) := by
      rw [applyCopies_of_sequence hstep, hper_k]
    exact (applyCopies_iff hW hne (k * p) (x N)).mp (by rw [hcopies]; rfl)
  set h := H W (x N) with hh
  have hdvd := key (h + 1)
  have hle : (triple W).2.1 ^ ((h + 1) * p) ≤ h :=
    Nat.le_of_dvd hHpos hdvd
  have hpow : 2 ^ (h + 1) ≤ (triple W).2.1 ^ ((h + 1) * p) := by
    calc 2 ^ (h + 1) ≤ 2 ^ ((h + 1) * p) :=
          Nat.pow_le_pow_right (by norm_num)
            (Nat.le_mul_of_pos_right _ hp)
      _ ≤ (triple W).2.1 ^ ((h + 1) * p) :=
          Nat.pow_le_pow_left hBge _
  have hlt2 : h < 2 ^ (h + 1) := by
    calc h < 2 ^ h := Nat.lt_two_pow_self
      _ ≤ 2 ^ (h + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

#print axioms applyWord_spec
#print axioms applyCopies_iff
#print axioms no_eventually_periodic

end ExpandingBlock
