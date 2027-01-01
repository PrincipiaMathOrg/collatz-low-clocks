/- Sticky endpoint identity at (k,d) = (-2,5/4), N = 6.  Core Lean only
   (no Mathlib), no native_decide.

   State: z = (9x+5)/4, i.e. z = 9*2^(-2)*x + 5/4, as a residue mod 3^7
   (4 invertible mod 3^7, inverse 547).  Claim checked here: for every
   x < 3^7, if F_6(x) = F_6(z) = J (F_N = min total e over N blocks
   E^e O, E(y)=2y, O(y)=(2y-1)/3, intermediate/final residues units;
   `Cheap n J r` below is F_n(r) <= J unfolded, as in DonorFiber.lean /
   TrancheCount.lean), then there are min-cost words on both arms whose
   returned offset is exactly d' = 5/4 (so k' = k+J-J = -2: the state
   returns to itself).  For a word Phi(y) = (2^(N+J) y - a)/3^N,
     d' = (2^(N+J)/3^N)*(5/4) - a2/3^N + 9*(1/4)*(a1/3^N),
   so d' = 5/4 over Q iff the integer equation
     9*a1 + 5*2^(N+J) = 4*a2 + 5*3^N
   holds; that integer equation is what is encoded/proved here.

   Honest framing: per kernel7.md (invariant h = d - 3*2^k) this sticky
   component is UNREACHABLE from (0,8) in the actual paired-arm
   dynamics.  This is a within-component finite certificate only; it
   discharges no noDivergentOrbit/noNontrivialCycle callback and does
   not prove Collatz.  See ../sticky.md (identity also verified
   exhaustively in exact integer arithmetic at N = 8, 10, 12 there). -/
namespace Sticky

/-- Residue after one `E^e O` block, with `n` blocks still remaining. -/
def stepRes (n r e : Nat) : Nat := ((2 ^ (e + 1) * r - 1) / 3) % 3 ^ (n + 1)

/-- `Cheap n J r`: some word of `n` blocks, total `e <= J`, starting at
    residue `r` (mod `3^(n+1)`), every intermediate/final residue a unit.
    This is `F_n(r) <= J` unfolded. -/
def Cheap : Nat -> Nat -> Nat -> Prop
  | 0, _, r => r % 3 ≠ 0
  | n + 1, J, r =>
      r % 3 ≠ 0 ∧ ∃ e, e ≤ J ∧ (2 ^ (e + 1) * r - 1) % 3 = 0 ∧
        Cheap n (J - e) (stepRes n r e)

/-- Parity-stepped search over the first block exponent (from
    TrancheCount.lean): try `e, e+2, e+4, ...` where `p = 2^(e+1)` and
    `rem = J - e`; parity of `e` is forced by `r % 3`. -/
def anyE2 (f : Nat -> Nat -> Bool) (r mod : Nat) : Nat -> Nat -> Nat -> Bool
  | _, _, 0 => false
  | rem, p, t + 1 =>
      f rem (((p * r - 1) / 3) % mod) ||
        (if 2 ≤ rem then anyE2 f r mod (rem - 2) (4 * p) t else false)

/-- Executable mirror of `Cheap`, parity-stepped (from TrancheCount.lean). -/
def cheapB2 : Nat -> Nat -> Nat -> Bool
  | 0, _, r => r % 3 != 0
  | n + 1, J, r =>
      if r % 3 == 2 then anyE2 (cheapB2 n) r (3 ^ (n + 1)) J 2 (J / 2 + 1)
      else if r % 3 == 1 then
        (1 ≤ J) && anyE2 (cheapB2 n) r (3 ^ (n + 1)) (J - 1) 4 (J / 2 + 1)
      else false

theorem anyE2_eq_true_iff (f : Nat -> Nat -> Bool) (r mod : Nat) :
    ∀ t rem p, rem < 2 * t ->
      (anyE2 f r mod rem p t = true ↔
        ∃ k, 2 * k ≤ rem ∧ f (rem - 2 * k) (((4 ^ k * p) * r - 1) / 3 % mod) = true)
  | 0, rem, _, h => by omega
  | t + 1, rem, p, h => by
      simp only [anyE2, Bool.or_eq_true]
      constructor
      · rintro (hf | hrec)
        · exact ⟨0, by omega, by simpa using hf⟩
        · by_cases h2 : 2 ≤ rem
          · rw [if_pos h2] at hrec
            obtain ⟨k, hk, hf⟩ := (anyE2_eq_true_iff f r mod t (rem - 2) (4 * p)
              (by omega)).mp hrec
            refine ⟨k + 1, by omega, ?_⟩
            have e1 : rem - 2 * (k + 1) = rem - 2 - 2 * k := by omega
            have e2 : 4 ^ (k + 1) * p = 4 ^ k * (4 * p) := by
              rw [Nat.pow_succ, Nat.mul_assoc]
            rw [e1, e2]; exact hf
          · rw [if_neg h2] at hrec; exact absurd hrec (by simp)
      · rintro ⟨k, hk, hf⟩
        cases k with
        | zero => exact Or.inl (by simpa using hf)
        | succ k =>
          refine Or.inr ?_
          have h2 : 2 ≤ rem := by omega
          rw [if_pos h2]
          apply (anyE2_eq_true_iff f r mod t (rem - 2) (4 * p) (by omega)).mpr
          refine ⟨k, by omega, ?_⟩
          have e1 : rem - 2 - 2 * k = rem - 2 * (k + 1) := by omega
          have e2 : 4 ^ k * (4 * p) = 4 ^ (k + 1) * p := by
            rw [Nat.pow_succ, Nat.mul_assoc]
          rw [e1, e2]; exact hf

private theorem pow4_mul_two (k : Nat) : 4 ^ k * 2 = 2 ^ (2 * k + 1) := by
  have h : (4 : Nat) ^ k = 2 ^ (2 * k) := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
  rw [h, Nat.pow_succ]

private theorem pow4_mul_four (k : Nat) : 4 ^ k * 4 = 2 ^ (2 * k + 2) := by
  have h : (4 : Nat) ^ k = 2 ^ (2 * k) := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
  rw [h, show 2 * k + 2 = (2 * k + 1) + 1 from rfl, Nat.pow_succ, Nat.pow_succ]
  omega

private theorem mod3_pow4 (k : Nat) : (4 ^ k) % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- Reflection for `cheapB2` (from TrancheCount.lean). -/
theorem cheapB2_eq_true_iff : ∀ n J r, cheapB2 n J r = true ↔ Cheap n J r
  | 0, _, r => by simp [cheapB2, Cheap]
  | n + 1, J, r => by
      have ih := cheapB2_eq_true_iff n
      simp only [Cheap]
      by_cases hr2 : r % 3 = 2
      · have hcheap : cheapB2 (n + 1) J r
            = anyE2 (cheapB2 n) r (3 ^ (n + 1)) J 2 (J / 2 + 1) := by
          simp [cheapB2, hr2]
        rw [hcheap, anyE2_eq_true_iff _ _ _ _ _ _ (by omega)]
        constructor
        · rintro ⟨k, hk, hf⟩
          refine ⟨by omega, 2 * k, hk, ?_, ?_⟩
          · have hp := pow4_mul_two k
            have : (2 ^ (2 * k + 1) * r - 1) % 3 = 0 := by
              have hmod : 2 ^ (2 * k + 1) % 3 = 2 := by
                rw [← pow4_mul_two k, Nat.mul_mod, mod3_pow4]
              have hprod : (2 ^ (2 * k + 1) * r) % 3 = 1 := by
                rw [Nat.mul_mod, hmod, hr2]
              omega
            simpa [Nat.add_comm] using this
          · apply (ih (J - 2 * k) _).mp
            have hp := pow4_mul_two k
            show cheapB2 n (J - 2 * k) (((2 ^ (2 * k + 1) * r - 1) / 3) % 3 ^ (n + 1)) = true
            rw [← hp]
            exact hf
        · rintro ⟨_, e, he, hdiv, hrec⟩
          have heven : e % 2 = 0 := by
            by_cases hodd : e % 2 = 0
            · exact hodd
            exfalso
            have : e % 2 = 1 := by omega
            obtain ⟨k, hk⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
            rw [hk] at hdiv
            have hmod : 2 ^ (2 * k + 1 + 1) % 3 = 1 := by
              rw [show 2 * k + 1 + 1 = 2 * k + 2 from rfl, ← pow4_mul_four k,
                Nat.mul_mod, mod3_pow4]
            have hprod : (2 ^ (2 * k + 1 + 1) * r) % 3 = 2 := by
              rw [Nat.mul_mod, hmod, hr2]
            omega
          obtain ⟨k, hk⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
          refine ⟨k, by omega, ?_⟩
          apply (ih (J - 2 * k) _).mpr
          have hp := pow4_mul_two k
          rw [hk] at hrec
          show Cheap n (J - 2 * k) (((4 ^ k * 2 * r - 1) / 3) % 3 ^ (n + 1))
          rw [hp]
          exact hrec
      · by_cases hr1 : r % 3 = 1
        · have hcheap : cheapB2 (n + 1) J r
              = ((1 ≤ J) && anyE2 (cheapB2 n) r (3 ^ (n + 1)) (J - 1) 4 (J / 2 + 1)) := by
            simp [cheapB2, hr1]
          rw [hcheap]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          rw [anyE2_eq_true_iff _ _ _ _ _ _ (by omega)]
          constructor
          · rintro ⟨hJ, k, hk, hf⟩
            refine ⟨by omega, 2 * k + 1, by omega, ?_, ?_⟩
            · have hmod : 2 ^ (2 * k + 1 + 1) % 3 = 1 := by
                rw [show 2 * k + 1 + 1 = 2 * k + 2 from rfl, ← pow4_mul_four k,
                  Nat.mul_mod, mod3_pow4]
              have hprod : (2 ^ (2 * k + 1 + 1) * r) % 3 = 1 := by
                rw [Nat.mul_mod, hmod, hr1]
              omega
            · apply (ih (J - (2 * k + 1)) _).mp
              have hp := pow4_mul_four k
              have e1 : J - 1 - 2 * k = J - (2 * k + 1) := by omega
              rw [e1] at hf
              show cheapB2 n (J - (2 * k + 1))
                (((2 ^ (2 * k + 1 + 1) * r - 1) / 3) % 3 ^ (n + 1)) = true
              rw [show 2 * k + 1 + 1 = 2 * k + 2 from rfl, ← hp]
              exact hf
          · rintro ⟨_, e, he, hdiv, hrec⟩
            have hodd : e % 2 = 1 := by
              by_cases hodd : e % 2 = 1
              · exact hodd
              exfalso
              have : e % 2 = 0 := by omega
              obtain ⟨k, hk⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
              rw [hk] at hdiv
              have hmod : 2 ^ (2 * k + 1) % 3 = 2 := by
                rw [← pow4_mul_two k, Nat.mul_mod, mod3_pow4]
              have hprod : (2 ^ (2 * k + 1) * r) % 3 = 2 := by
                rw [Nat.mul_mod, hmod, hr1]
              omega
            obtain ⟨k, hk⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
            refine ⟨by omega, k, by omega, ?_⟩
            apply (ih (J - 1 - 2 * k) _).mpr
            have hp := pow4_mul_four k
            have e1 : J - 1 - 2 * k = J - (2 * k + 1) := by omega
            rw [hk] at hrec
            show Cheap n (J - 1 - 2 * k) (((4 ^ k * 4 * r - 1) / 3) % 3 ^ (n + 1))
            rw [hp, e1]
            exact hrec
        · have hr0 : r % 3 = 0 := by omega
          have hcheap : cheapB2 (n + 1) J r = false := by
            simp [cheapB2, hr2, hr1]
          rw [hcheap]
          simp [hr0]

/-- `WordA n J r a`: a word of exactly `n` blocks and total `e = J`
    starting at residue `r`, all intermediate/final residues units, with
    affine form `Phi(y) = (2^(n+J) y - a) / 3^n`.  First block `e`, rest
    word `(J-e, a')`: `a = 2^(n-1+(J-e)) + 3 a'` (here `n` is the total
    in the successor case, written `n+1`). -/
def WordA : Nat -> Nat -> Nat -> Nat -> Prop
  | 0, J, r, a => r % 3 ≠ 0 ∧ J = 0 ∧ a = 0
  | n + 1, J, r, a =>
      r % 3 ≠ 0 ∧ ∃ e a', e ≤ J ∧ (2 ^ (e + 1) * r - 1) % 3 = 0 ∧
        WordA n (J - e) (stepRes n r e) a' ∧ a = 2 ^ (n + J - e) + 3 * a'

/-- Executable list of `a`-values of exact-total-`J` words. -/
def wordsA : Nat -> Nat -> Nat -> List Nat
  | 0, J, r => if r % 3 != 0 && J == 0 then [0] else []
  | n + 1, J, r =>
      if r % 3 == 0 then []
      else (List.range (J + 1)).flatMap fun e =>
        if (2 ^ (e + 1) * r - 1) % 3 == 0 then
          (wordsA n (J - e) (stepRes n r e)).map (fun a' => 2 ^ (n + J - e) + 3 * a')
        else []

/-- The sticky partner residue `z = (9x+5)/4 mod 3^7` (`547 = 4⁻¹ mod 3^7`). -/
def zRes (x : Nat) : Nat := (9 * x + 5) * 547 % 2187

/-- Exists exact-total-`J` words on both arms with `d' = 5/4`
    (integer form `9 a1 + 5*2^(6+J) = 4 a2 + 5*3^6`), given the two
    `a`-lists. -/
def pairExistsAux (J : Nat) (l1 l2 : List Nat) : Bool :=
  l1.any fun a1 => l2.any fun a2 => 9 * a1 + 5 * 2 ^ (6 + J) == 4 * a2 + 5 * 3 ^ 6

def pairExists (J x z : Nat) : Bool :=
  pairExistsAux J (wordsA 6 J x) (wordsA 6 J z)

/-- Search `J` upward from `j` (`fuel` trials): the first `J` where at
    least one arm is cheap decides — both cheap means min costs are
    both `J`, so check `pairExists J`; exactly one cheap means the
    min costs differ, vacuously true.  (Interleaving the two arms
    avoids computing the larger min cost.) -/
def checkFrom (x z j : Nat) : Nat -> Bool
  | 0 => true
  | fuel + 1 =>
      match cheapB2 6 j x, cheapB2 6 j z with
      | true, true => pairExists j x z
      | false, false => checkFrom x z (j + 1) fuel
      | _, _ => true

/-- Per-address decidable check: if the two min costs agree (they are
    `≤ 18` for unit arms, see `cheap_bound`; `zRes x` is always a
    unit, and non-unit `x` is never cheap, so searching `J < 19`
    suffices), a good min-cost word pair exists. -/
def stickyB (x : Nat) : Bool := checkFrom x (zRes x) 0 19

/-- Balanced all-check over `[lo, lo + 2^k)` restricted to `< M`
    (kernel recursion depth `k`, cf. `countK` in TrancheCount.lean). -/
def allK (M : Nat) (Q : Nat -> Bool) : Nat -> Nat -> Bool
  | 0, lo => if lo < M then Q lo else true
  | k + 1, lo => allK M Q k lo && allK M Q k (lo + 2 ^ k)

/-- The N=6 sticky endpoint identity, decidable core: every
    `x < 3^7` passes `stickyB`.  Checked by kernel `decide`
    (no `native_decide`). -/
theorem sticky_check : allK 2187 stickyB 12 0 = true := by decide +kernel

#print axioms sticky_check

/-- `zRes x` really is `(9x+5)/4` mod `3^7`. -/
theorem zRes_spec (x : Nat) : 4 * zRes x % 2187 = (9 * x + 5) % 2187 ∧ zRes x < 2187 :=
  ⟨by unfold zRes; omega, Nat.mod_lt _ (by omega)⟩

/-- Reflection for `wordsA`. -/
theorem wordsA_mem_iff : ∀ n J r a, a ∈ wordsA n J r ↔ WordA n J r a
  | 0, J, r, a => by
      by_cases hr : r % 3 = 0 <;> by_cases hJ : J = 0 <;>
        simp [wordsA, WordA, hr, hJ]
  | n + 1, J, r, a => by
      have ih := wordsA_mem_iff n
      by_cases hr : r % 3 = 0
      · simp [wordsA, WordA, hr]
      · have hwords : wordsA (n + 1) J r = (List.range (J + 1)).flatMap fun e =>
            if (2 ^ (e + 1) * r - 1) % 3 == 0 then
              (wordsA n (J - e) (stepRes n r e)).map (fun a' => 2 ^ (n + J - e) + 3 * a')
            else [] := by simp [wordsA, hr]
        rw [hwords, List.mem_flatMap]
        simp only [WordA, List.mem_range]
        constructor
        · rintro ⟨e, he, h⟩
          by_cases hd : (2 ^ (e + 1) * r - 1) % 3 = 0
          · rw [if_pos (by simp [hd] : ((2 ^ (e + 1) * r - 1) % 3 == 0) = true),
              List.mem_map] at h
            obtain ⟨a', ha', rfl⟩ := h
            exact ⟨hr, e, a', by omega, hd, (ih _ _ _).mp ha', rfl⟩
          · rw [if_neg (by simp [hd] : ¬ ((2 ^ (e + 1) * r - 1) % 3 == 0) = true)] at h
            exact absurd h (by simp)
        · rintro ⟨-, e, a', he, hd, hword, rfl⟩
          refine ⟨e, by omega, ?_⟩
          rw [if_pos (by simp [hd] : ((2 ^ (e + 1) * r - 1) % 3 == 0) = true),
            List.mem_map]
          exact ⟨a', (ih _ _ _).mpr hword, rfl⟩

/-- An exact-total-`J` word witnesses `Cheap n J r`. -/
theorem wordA_cheap : ∀ n J r a, WordA n J r a -> Cheap n J r
  | 0, J, r, a, h => by
      obtain ⟨hr, hJ, -⟩ := h
      subst hJ
      exact hr
  | n + 1, J, r, a, h => by
      obtain ⟨hr, e, a', he, hd, hword, -⟩ := h
      exact ⟨hr, e, he, hd, wordA_cheap n (J - e) _ a' hword⟩

theorem cheap_mono : ∀ n J J' r, J ≤ J' -> Cheap n J r -> Cheap n J' r
  | 0, _, _, _, _, h => h
  | n + 1, J, J', r, hle, h => by
      obtain ⟨hr, e, he, hd, hrec⟩ := h
      exact ⟨hr, e, by omega, hd, cheap_mono n _ _ _ (by omega) hrec⟩

/-- If the `e`-block lands on a non-unit, the `(e+2)`-block lands on a
    unit: next residue transforms as `s ↦ 4s+1`. -/
theorem stepRes_mod3_succ_ne {n r e : Nat} (hr : r % 3 ≠ 0)
    (hd : (2 ^ (e + 1) * r - 1) % 3 = 0) (h : stepRes n r e % 3 = 0) :
    stepRes n r (e + 2) % 3 ≠ 0 := by
  have hdvd : (3 : Nat) ∣ 3 ^ (n + 1) := ⟨3 ^ n, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  unfold stepRes at h ⊢
  rw [Nat.mod_mod_of_dvd _ hdvd] at h ⊢
  have hpow : 2 ^ (e + 2 + 1) * r = 4 * (2 ^ (e + 1) * r) := by
    rw [show e + 2 + 1 = (e + 1) + 2 from rfl, Nat.pow_add,
      show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm (2 ^ (e + 1)) 4, Nat.mul_assoc]
  rw [hpow]
  have hA : 2 ≤ 2 ^ (e + 1) * r := by
    have h1 : 2 ≤ 2 ^ (e + 1) := by
      rw [Nat.pow_succ]
      have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      omega
    have h2 : 1 ≤ r := by omega
    calc 2 = 2 * 1 := rfl
    _ ≤ 2 ^ (e + 1) * r := Nat.mul_le_mul h1 h2
  omega

/-- Every unit residue is cheap with budget `3n` (each block can be
    chosen with `e ≤ 3` landing on a unit).  Hence `F_6(r) ≤ 18`. -/
theorem cheap_bound : ∀ n r, r % 3 ≠ 0 -> Cheap n (3 * n) r
  | 0, r, hr => hr
  | n + 1, r, hr => by
      have ih := cheap_bound n
      by_cases hr2 : r % 3 = 2
      · by_cases hs : stepRes n r 0 % 3 = 0
        · exact ⟨hr, 2, by omega, by omega,
            cheap_mono n _ _ _ (by omega)
              (ih _ (stepRes_mod3_succ_ne hr (by omega) hs))⟩
        · exact ⟨hr, 0, by omega, by omega,
            cheap_mono n _ _ _ (by omega) (ih _ hs)⟩
      · have hr1 : r % 3 = 1 := by omega
        by_cases hs : stepRes n r 1 % 3 = 0
        · exact ⟨hr, 3, by omega, by omega,
            cheap_mono n _ _ _ (by omega)
              (ih _ (stepRes_mod3_succ_ne hr (by omega) hs))⟩
        · exact ⟨hr, 1, by omega, by omega,
            cheap_mono n _ _ _ (by omega) (ih _ hs)⟩

/-- If both arms first become cheap at `J ≤ 18`, `checkFrom` reduces
    to `pairExists J`. -/
theorem checkFrom_eq {x z J : Nat} (hJ : J ≤ 18)
    (htruex : cheapB2 6 J x = true) (htruez : cheapB2 6 J z = true)
    (hfalse : ∀ j, j < J -> cheapB2 6 j x = false ∧ cheapB2 6 j z = false) :
    checkFrom x z 0 19 = pairExists J x z := by
  have key : ∀ fuel j, j ≤ J -> J < j + fuel ->
      checkFrom x z j fuel = pairExists J x z := by
    intro fuel
    induction fuel with
    | zero => intro j hj hlt; omega
    | succ fuel ih =>
      intro j hj hlt
      by_cases hje : j = J
      · subst hje; simp [checkFrom, htruex, htruez]
      · obtain ⟨hfx, hfz⟩ := hfalse j (by omega)
        simp only [checkFrom, hfx, hfz]
        exact ih (j + 1) (by omega) (by omega)
  exact key 19 0 (by omega) (by omega)

theorem allK_apply {M : Nat} {Q : Nat -> Bool} : ∀ k lo, allK M Q k lo = true ->
    ∀ x, lo ≤ x -> x < lo + 2 ^ k -> x < M -> Q x = true
  | 0, lo, h, x, hlo, hx, hM => by
      have hpow : (2 : Nat) ^ 0 = 1 := rfl
      have hxl : x = lo := by omega
      have h' : (if lo < M then Q lo else true) = true := h
      rw [if_pos (by omega : lo < M)] at h'
      rw [hxl]
      exact h'
  | k + 1, lo, h, x, hlo, hx, hM => by
      have h' : allK M Q k lo = true ∧ allK M Q k (lo + 2 ^ k) = true := by
        have hh := h
        simp only [allK, Bool.and_eq_true] at hh
        exact hh
      by_cases hxk : x < lo + 2 ^ k
      · exact allK_apply k lo h'.1 x hlo hxk hM
      · apply allK_apply k (lo + 2 ^ k) h'.2 x (by omega) _ hM
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
          rw [Nat.pow_succ]; omega
        omega

/-- `IsMin n J r`: `J = F_n(r)` (cheap at `J`, not cheap below `J`). -/
def IsMin (n J r : Nat) : Prop := Cheap n J r ∧ ∀ j, j < J -> ¬ Cheap n j r

/-- Sticky endpoint identity at N=6, reflected form: whenever
    `F_6(x) = F_6(zRes x) = J`, there are min-cost words on both arms
    (exact total `J`, constants `a1, a2`) with `d' = 5/4` exactly,
    i.e. `9*a1 + 5*2^(6+J) = 4*a2 + 5*3^6` (see header for the
    equivalence over ℚ; `k' = -2` since both totals equal `J`). -/
theorem sticky_endpoint_6 : ∀ x, x < 2187 -> ∀ J,
    IsMin 6 J x -> IsMin 6 J (zRes x) ->
    ∃ a1 a2, WordA 6 J x a1 ∧ WordA 6 J (zRes x) a2 ∧
      9 * a1 + 5 * 2 ^ (6 + J) = 4 * a2 + 5 * 3 ^ 6 := by
  intro x hx J hminx hminz
  have hxunit : x % 3 ≠ 0 := hminx.1.1
  have hJ : J ≤ 18 := by
    by_cases hgt : J ≤ 18
    · exact hgt
    · exact absurd (cheap_bound 6 x hxunit) (hminx.2 18 (by omega))
  have hfalse : ∀ j, j < J ->
      cheapB2 6 j x = false ∧ cheapB2 6 j (zRes x) = false := by
    intro j hj
    have hfx : cheapB2 6 j x = false := by
      cases h : cheapB2 6 j x with
      | false => rfl
      | true => exact absurd ((cheapB2_eq_true_iff 6 j x).mp h) (hminx.2 j hj)
    have hfz : cheapB2 6 j (zRes x) = false := by
      cases h : cheapB2 6 j (zRes x) with
      | false => rfl
      | true => exact absurd ((cheapB2_eq_true_iff 6 j (zRes x)).mp h) (hminz.2 j hj)
    exact ⟨hfx, hfz⟩
  have hpow : (2 : Nat) ^ 12 = 4096 := rfl
  have hcheck : stickyB x = true :=
    allK_apply 12 0 sticky_check x (by omega) (by omega) hx
  unfold stickyB at hcheck
  rw [checkFrom_eq hJ ((cheapB2_eq_true_iff 6 J x).mpr hminx.1)
    ((cheapB2_eq_true_iff 6 J (zRes x)).mpr hminz.1) hfalse] at hcheck
  unfold pairExists pairExistsAux at hcheck
  simp only [List.any_eq_true] at hcheck
  obtain ⟨a1, ha1, h2⟩ := hcheck
  obtain ⟨a2, ha2, heq⟩ := h2
  exact ⟨a1, a2, (wordsA_mem_iff 6 J x a1).mp ha1,
    (wordsA_mem_iff 6 J (zRes x) a2).mp ha2, beq_iff_eq.mp heq⟩

#print axioms sticky_endpoint_6

end Sticky
