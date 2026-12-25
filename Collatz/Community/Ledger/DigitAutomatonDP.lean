import Collatz.Community.Ledger.TrancheCount

/-!
# Digit-Automaton Subset DP Reflection for Paired Two-Arm Tranche Counts `C(N, J)`

Core Lean only (no Mathlib, no `native_decide`, standard axioms only).
Formalizes the base-3 digit-automaton subset DP for
`C(N, J) = #{x < 3^(N+1) : Cheap N J x ∧ Cheap N J ((9 * x + 8) % 3^(N+1))}`
with:
- packed affine configurations `(S, c)` encoded as `c * 16 + S` (`S ≤ J < 16`),
  representing residues `r_i ≡ c + 2^(i + S) * (x / 3^i) (mod 3^(N + 1 - i))`;
- lag-two synchronization of the `z = (9*x + 8) % 3^(N+1)` arm (`z % 3 = 2`,
  `(z / 3) % 3 = 2`, `(z / 3^(k+2)) % 3 = (x / 3^k) % 3`);
- layer-by-layer merge-sort DP aggregation (`sortAndCombine`);
- full sorry-free reflection theorem `runDP_eq_count` for every `N ≥ 2`, `J < 16`;
- kernel-checked (`decide +kernel`) paired tranche counts built directly from `runDP_eq_count`.

Finite certificate and reflection machinery only; this does not prove Collatz
and discharges neither `noDivergentOrbit` nor `noNontrivialCycle`.
-/

namespace CollatzConjecture.DigitAutomatonDP

open TrancheCount (stepRes Cheap cheapB2 cheapB2_eq_true_iff)

/-- Insert `x` into a deduplicated sorted list. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if Nat.blt x y then x :: y :: ys
    else if Nat.beq x y then y :: ys
    else y :: insertSorted x ys

/-- Advance one configuration through parity-forced exponents `e, e+2, ...`
    multiplying `p = 2^(e+1)` by `4` each step. -/
def stepLoop (mod val : Nat) : Nat → Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, _, a => a
  | fuel + 1, rem, p, S, a =>
    let cNew := ((val * p - 1) / 3) % mod
    let a' := insertSorted (cNew * 16 + S) a
    if Nat.ble 2 rem then stepLoop mod val fuel (rem - 2) (4 * p) (S + 2) a'
    else a'

/-- Precomputed `2 ^ S` for `S < 16`. -/
def pow2Small : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192
  | 14 => 16384 | _ => 32768

/-- Advance a single packed configuration `p = c * 16 + S` on trit `d ∈ {0, 1, 2}`
    with precomputed `pow2i = 2 ^ i` and modulus `mod = 3 ^ (m + 1)`. -/
def stepOneCfg (mod J pow2i d p : Nat) (acc : List Nat) : List Nat :=
  let S := p % 16
  let c := p / 16
  let val := c + d * (pow2i * pow2Small S)
  let m := val % 3
  if Nat.beq m 2 then
    stepLoop mod val ((J - S) / 2 + 1) (J - S) 2 S acc
  else if Nat.beq m 1 then
    if Nat.blt S J then
      stepLoop mod val ((J - S - 1) / 2 + 1) (J - S - 1) 4 (S + 1) acc
    else acc
  else acc

def stepArmAux (mod J pow2i d : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | p :: ps, acc => stepArmAux mod J pow2i d ps (stepOneCfg mod J pow2i d p acc)

/-- Advance a subset of packed configurations on trit `d`. -/
def stepArm (mod J pow2i d : Nat) (cfgs : List Nat) : List Nat :=
  stepArmAux mod J pow2i d cfgs []

/-- Final acceptance test (`0` blocks remaining): does any `(S, c)` yield a unit mod `3`? -/
def acceptArm (pow2i d : Nat) : List Nat → Bool
  | [] => false
  | p :: ps =>
    let S := p % 16
    let c := p / 16
    if Nat.beq ((c + d * (pow2i * pow2Small S)) % 3) 0 then acceptArm pow2i d ps
    else true

/-- Count surviving 2-trit suffixes `(d_{N-1}, d_N)` for the `x`-arm from step `N - 1`. -/
def countDigit1 (J pow2Nm1 pow2N d1 : Nat) (xc : List Nat) : Nat :=
  let nx := stepArm 3 J pow2Nm1 d1 xc
  match nx with
  | [] => 0
  | _ =>
    (if acceptArm pow2N 0 nx then 1 else 0) +
    (if acceptArm pow2N 1 nx then 1 else 0) +
    (if acceptArm pow2N 2 nx then 1 else 0)

def countLast2 (J pow2Nm1 pow2N : Nat) (xc : List Nat) : Nat :=
  countDigit1 J pow2Nm1 pow2N 0 xc +
  countDigit1 J pow2Nm1 pow2N 1 xc +
  countDigit1 J pow2Nm1 pow2N 2 xc

abbrev Key := List Nat × List Nat

def cmpList : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if Nat.blt x y then .lt
    else if Nat.blt y x then .gt
    else cmpList xs ys

def cmpKey (a b : Key) : Ordering :=
  match cmpList a.1 b.1 with
  | .eq => cmpList a.2 b.2
  | o => o

def mergeAddAux : Nat → List (Key × Nat) → List (Key × Nat) → List (Key × Nat)
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, (k1, v1) :: xs, (k2, v2) :: ys =>
    match cmpKey k1 k2 with
    | .lt => (k1, v1) :: mergeAddAux fuel xs ((k2, v2) :: ys)
    | .gt => (k2, v2) :: mergeAddAux fuel ((k1, v1) :: xs) ys
    | .eq => (k1, v1 + v2) :: mergeAddAux fuel xs ys

def mergeAdd (xs ys : List (Key × Nat)) : List (Key × Nat) :=
  mergeAddAux (xs.length + ys.length) xs ys

def mergePairs : List (List (Key × Nat)) → List (List (Key × Nat))
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergeAdd x y :: mergePairs rest

def mergeAllAux : Nat → List (List (Key × Nat)) → List (Key × Nat)
  | 0, xss => xss.flatten
  | _ + 1, [] => []
  | _ + 1, [x] => x
  | fuel + 1, xs => mergeAllAux fuel (mergePairs xs)

def sortAndCombine (xs : List (Key × Nat)) : List (Key × Nat) :=
  mergeAllAux 20 (xs.map (fun p => [p]))

def expandOne (modX modZ J powX powZ : Nat) (xc zc : List Nat) (cnt : Nat)
    (acc : List (Key × Nat)) : List (Key × Nat) :=
  let go (d : Nat) (a : List (Key × Nat)) : List (Key × Nat) :=
    let nx := stepArm modX J powX d xc
    match nx with
    | [] => a
    | _ =>
      let nz := stepArm modZ J powZ d zc
      match nz with
      | [] => a
      | _ => ((nx, nz), cnt) :: a
  go 2 (go 1 (go 0 acc))

def expandLayer (modX modZ J powX powZ : Nat) :
    List (Key × Nat) → List (Key × Nat) → List (Key × Nat)
  | [], acc => acc
  | ((xc, zc), cnt) :: rest, acc =>
    expandLayer modX modZ J powX powZ rest (expandOne modX modZ J powX powZ xc zc cnt acc)

def stepJointLayer (N J k : Nat) (layer : List (Key × Nat)) : List (Key × Nat) :=
  sortAndCombine (expandLayer (3 ^ (N - k)) (3 ^ (N - (k + 2))) J (2 ^ k) (2 ^ (k + 2)) layer [])

def runJointLoop (N J : Nat) : Nat → Nat → List (Key × Nat) → List (Key × Nat)
  | 0, _, layer => layer
  | fuel + 1, k, layer => runJointLoop N J fuel (k + 1) (stepJointLayer N J k layer)

def expandFinish (J powNm2 powN : Nat) :
    List (Key × Nat) → List (Key × Nat) → List (Key × Nat)
  | [], acc => acc
  | ((xc, zc), cnt) :: rest, acc =>
    let go (d : Nat) (a : List (Key × Nat)) : List (Key × Nat) :=
      if acceptArm powN d zc then
        let nx := stepArm 9 J powNm2 d xc
        match nx with
        | [] => a
        | _ => ((nx, []), cnt) :: a
      else a
    expandFinish J powNm2 powN rest (go 2 (go 1 (go 0 acc)))

def sumFinish (J powNm1 powN : Nat) : List (Key × Nat) → Nat → Nat
  | [], acc => acc
  | ((xc, _), cnt) :: rest, acc =>
    sumFinish J powNm1 powN rest (acc + cnt * countLast2 J powNm1 powN xc)

def finishDP (N J : Nat) (layer : List (Key × Nat)) : Nat :=
  let layerNm1 := sortAndCombine (expandFinish J (2 ^ (N - 2)) (2 ^ N) layer [])
  sumFinish J (2 ^ (N - 1)) (2 ^ N) layerNm1 0

/-- Full digit-automaton subset DP for `C(N, J)` (`2 ≤ N`, `J < 16`). -/
def runDP (N J : Nat) : Nat :=
  let z1 := stepArm (3 ^ N) J 1 2 [0]
  let z2 := stepArm (3 ^ (N - 1)) J 2 2 z1
  finishDP N J (runJointLoop N J (N - 2) 0 [(([0], z2), 1)])

/-! ### Part 1: Arithmetic and `Cheap` congruence lemmas -/

private theorem pow2Small_eq (S : Nat) (hS : S < 16) : pow2Small S = 2 ^ S := by
  match S with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | _ + 16 => omega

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
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem mod3_of_mod_pow3 (n r : Nat) : (r % 3 ^ (n + 1)) % 3 = r % 3 := by
  have hdvd : 3 ∣ 3 ^ (n + 1) := ⟨3 ^ n, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  exact Nat.mod_mod_of_dvd r hdvd

private theorem mod3_sub1_eq {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a % 3 = b % 3) :
    (a - 1) % 3 = (b - 1) % 3 := by omega

private theorem pos_of_mod3_ne_zero {a : Nat} (h : a % 3 ≠ 0) : 1 ≤ a := by omega

private theorem mul_pow2_pos (e a : Nat) (ha : 1 ≤ a) : 1 ≤ 2 ^ (e + 1) * a := by
  have hp : 1 ≤ 2 ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
  exact Nat.mul_le_mul hp ha

private theorem stepRes_mod_pow3 (n r e : Nat) (hr : r % 3 ≠ 0) :
    stepRes n (r % 3 ^ (n + 2)) e = stepRes n r e := by
  unfold stepRes
  let M := 3 ^ (n + 1)
  have hM3 : 3 ^ (n + 2) = M * 3 := Nat.pow_succ 3 (n + 1)
  let r0 := r % 3 ^ (n + 2)
  let q := r / 3 ^ (n + 2)
  have hr_eq : r = r0 + 3 ^ (n + 2) * q := by
    have hdiv := Nat.div_add_mod r (3 ^ (n + 2))
    dsimp [r0, q]; omega
  have hr0_mod : r0 % 3 = r % 3 := mod3_of_mod_pow3 (n + 1) r
  have hpr0 : 1 ≤ 2 ^ (e + 1) * r0 := mul_pow2_pos e r0 (pos_of_mod3_ne_zero (by omega))
  have hmul : 2 ^ (e + 1) * r = 2 ^ (e + 1) * r0 + (2 ^ (e + 1) * q * M) * 3 := by
    calc 2 ^ (e + 1) * r
        = 2 ^ (e + 1) * (r0 + (M * 3) * q) := by rw [hr_eq, hM3]
      _ = 2 ^ (e + 1) * r0 + 2 ^ (e + 1) * ((M * 3) * q) := Nat.mul_add _ _ _
      _ = 2 ^ (e + 1) * r0 + (2 ^ (e + 1) * q * M) * 3 := by
          congr 1
          rw [Nat.mul_comm (M * 3) q, ← Nat.mul_assoc, ← Nat.mul_assoc,
            Nat.mul_assoc (2 ^ (e + 1) * q) M 3]
  have hsub : 2 ^ (e + 1) * r - 1 = (2 ^ (e + 1) * r0 - 1) + (2 ^ (e + 1) * q * M) * 3 := by
    omega
  rw [hsub, Nat.add_mul_div_right _ _ (by omega : 0 < 3)]
  have hmulM : 2 ^ (e + 1) * q * M = M * (2 ^ (e + 1) * q) := Nat.mul_comm _ _
  rw [hmulM, Nat.add_mul_mod_self_left]

private theorem cheap_mod_pow3 : ∀ n J r, Cheap n J (r % 3 ^ (n + 1)) ↔ Cheap n J r
  | 0, _, r => by
      simp only [Cheap, Nat.zero_add, Nat.pow_one, Nat.mod_mod]
  | n + 1, J, r => by
      simp only [Cheap]
      have h3 : (r % 3 ^ (n + 2)) % 3 = r % 3 := mod3_of_mod_pow3 (n + 1) r
      constructor
      · rintro ⟨hr0, e, he, hdiv, hrec⟩
        have hr : r % 3 ≠ 0 := by rw [← h3]; exact hr0
        have hpos1 : 1 ≤ 2 ^ (e + 1) * (r % 3 ^ (n + 2)) :=
          mul_pow2_pos e _ (pos_of_mod3_ne_zero hr0)
        have hpos2 : 1 ≤ 2 ^ (e + 1) * r := mul_pow2_pos e _ (pos_of_mod3_ne_zero hr)
        have hm : (2 ^ (e + 1) * (r % 3 ^ (n + 2))) % 3 = (2 ^ (e + 1) * r) % 3 := by
          rw [Nat.mul_mod, h3, ← Nat.mul_mod]
        have hdiv' : (2 ^ (e + 1) * r - 1) % 3 = 0 := by
          rw [← mod3_sub1_eq hpos1 hpos2 hm]; exact hdiv
        exact ⟨hr, e, he, hdiv', (stepRes_mod_pow3 n r e hr) ▸ hrec⟩
      · rintro ⟨hr, e, he, hdiv, hrec⟩
        have hr0 : (r % 3 ^ (n + 2)) % 3 ≠ 0 := by rw [h3]; exact hr
        have hpos1 : 1 ≤ 2 ^ (e + 1) * (r % 3 ^ (n + 2)) :=
          mul_pow2_pos e _ (pos_of_mod3_ne_zero hr0)
        have hpos2 : 1 ≤ 2 ^ (e + 1) * r := mul_pow2_pos e _ (pos_of_mod3_ne_zero hr)
        have hm : (2 ^ (e + 1) * (r % 3 ^ (n + 2))) % 3 = (2 ^ (e + 1) * r) % 3 := by
          rw [Nat.mul_mod, h3, ← Nat.mul_mod]
        have hdiv' : (2 ^ (e + 1) * (r % 3 ^ (n + 2)) - 1) % 3 = 0 := by
          rw [mod3_sub1_eq hpos1 hpos2 hm]; exact hdiv
        exact ⟨hr0, e, he, hdiv', (stepRes_mod_pow3 n r e hr).symm ▸ hrec⟩

private theorem stepRes_affine (m i S e c q : Nat)
    (hval : (c + 2 ^ (i + S) * (q % 3)) % 3 ≠ 0) :
    stepRes m (c + 2 ^ (i + S) * q) e =
      ((((c + 2 ^ (i + S) * (q % 3)) * 2 ^ (e + 1) - 1) / 3) % 3 ^ (m + 1) +
        2 ^ (i + 1 + (S + e)) * (q / 3)) % 3 ^ (m + 1) := by
  unfold stepRes
  let d := q % 3
  let q' := q / 3
  let val := c + 2 ^ (i + S) * d
  have hq : q = d + 3 * q' := by
    have hdiv := Nat.div_add_mod q 3
    dsimp [d, q']; omega
  have hvp : 1 ≤ val * 2 ^ (e + 1) := by
    rw [Nat.mul_comm]
    exact mul_pow2_pos e val (pos_of_mod3_ne_zero hval)
  have hexp : 2 ^ (e + 1) * 2 ^ (i + S) = 2 ^ (i + 1 + (S + e)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h1 : c + 2 ^ (i + S) * q = val + (2 ^ (i + S) * q') * 3 := by
    calc c + 2 ^ (i + S) * q
        = c + 2 ^ (i + S) * (d + 3 * q') := by rw [hq]
      _ = c + (2 ^ (i + S) * d + 2 ^ (i + S) * (3 * q')) := by rw [Nat.mul_add]
      _ = val + 2 ^ (i + S) * (3 * q') := by dsimp [val]; omega
      _ = val + (2 ^ (i + S) * q') * 3 := by
          congr 1; rw [Nat.mul_comm 3 q', ← Nat.mul_assoc]
  have hmul : 2 ^ (e + 1) * (c + 2 ^ (i + S) * q) =
      val * 2 ^ (e + 1) + (2 ^ (i + 1 + (S + e)) * q') * 3 := by
    calc 2 ^ (e + 1) * (c + 2 ^ (i + S) * q)
        = 2 ^ (e + 1) * (val + (2 ^ (i + S) * q') * 3) := by rw [h1]
      _ = 2 ^ (e + 1) * val + 2 ^ (e + 1) * ((2 ^ (i + S) * q') * 3) := Nat.mul_add _ _ _
      _ = val * 2 ^ (e + 1) + (2 ^ (i + 1 + (S + e)) * q') * 3 := by
          rw [Nat.mul_comm (2 ^ (e + 1)) val]
          congr 1
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, hexp]
  have hdecomp : 2 ^ (e + 1) * (c + 2 ^ (i + S) * q) - 1 =
      (val * 2 ^ (e + 1) - 1) + (2 ^ (i + 1 + (S + e)) * q') * 3 := by omega
  rw [hdecomp, Nat.add_mul_div_right _ _ (by omega : 0 < 3)]
  symm
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-! ### Part 2: Membership and invariants of `stepArm` -/

private theorem mem_insertSorted (x y : Nat) :
    ∀ l : List Nat, y ∈ insertSorted x l ↔ y = x ∨ y ∈ l
  | [] => by simp [insertSorted]
  | z :: zs => by
      simp only [insertSorted]
      cases hlt : Nat.blt x z with
      | true => simp
      | false =>
        cases heq : Nat.beq x z with
        | true =>
          have hxz : x = z := Nat.eq_of_beq_eq_true heq
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
          constructor
          · intro h; exact Or.inr h
          · rintro (rfl | h)
            · exact Or.inl hxz
            · exact h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_insertSorted x y zs]
          constructor
          · rintro (rfl | rfl | h)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h)
          · rintro (rfl | rfl | h)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h)

private theorem mem_stepLoop (mod val : Nat) :
    ∀ fuel rem p S acc x, rem < 2 * fuel →
      (x ∈ stepLoop mod val fuel rem p S acc ↔
        x ∈ acc ∨ ∃ k, 2 * k ≤ rem ∧
          x = (((val * (4 ^ k * p) - 1) / 3) % mod) * 16 + (S + 2 * k))
  | 0, rem, _, _, _, _, h => by omega
  | fuel + 1, rem, p, S, acc, x, h => by
      simp only [stepLoop]
      cases h2 : Nat.ble 2 rem with
      | true =>
        have h2' : 2 ≤ rem := Nat.le_of_ble_eq_true h2
        simp only [↓reduceIte]
        rw [mem_stepLoop mod val fuel (rem - 2) (4 * p) (S + 2) _ x (by omega)]
        rw [mem_insertSorted]
        constructor
        · rintro ((rfl | hacc) | ⟨k, hk, hx⟩)
          · exact Or.inr ⟨0, by omega, by simp⟩
          · exact Or.inl hacc
          · refine Or.inr ⟨k + 1, by omega, ?_⟩
            have e1 : 4 ^ (k + 1) * p = 4 ^ k * (4 * p) := by rw [Nat.pow_succ, Nat.mul_assoc]
            have e2 : S + 2 * (k + 1) = S + 2 + 2 * k := by omega
            rw [e1, e2]; exact hx
        · rintro (hacc | ⟨k, hk, hx⟩)
          · exact Or.inl (Or.inr hacc)
          · cases k with
            | zero => exact Or.inl (Or.inl (by simpa using hx))
            | succ k =>
              refine Or.inr ⟨k, by omega, ?_⟩
              have e1 : 4 ^ k * (4 * p) = 4 ^ (k + 1) * p := by rw [Nat.pow_succ, Nat.mul_assoc]
              have e2 : S + 2 + 2 * k = S + 2 * (k + 1) := by omega
              rw [e1, e2]; exact hx
      | false =>
        have h2' : rem < 2 := by
          have : ¬(2 ≤ rem) := fun hle => by
            have := Nat.ble_eq_true_of_le hle; rw [h2] at this; cases this
          omega
        simp only [Bool.false_eq_true, ↓reduceIte, mem_insertSorted]
        constructor
        · rintro (rfl | hacc)
          · exact Or.inr ⟨0, by omega, by simp⟩
          · exact Or.inl hacc
        · rintro (hacc | ⟨k, hk, hx⟩)
          · exact Or.inr hacc
          · have hk0 : k = 0 := by omega
            subst hk0; exact Or.inl (by simpa using hx)

private theorem mem_stepOneCfg (mod J i d p : Nat) (acc : List Nat) (x : Nat)
    (hS : p % 16 ≤ J) (_hJ : J < 16) :
    x ∈ stepOneCfg mod J (2 ^ i) d p acc ↔
      x ∈ acc ∨
        ((p / 16 + 2 ^ (i + p % 16) * d) % 3 ≠ 0 ∧
          ∃ e, e ≤ J - p % 16 ∧
            (2 ^ (e + 1) * (p / 16 + 2 ^ (i + p % 16) * d) - 1) % 3 = 0 ∧
            x = ((((p / 16 + 2 ^ (i + p % 16) * d) * 2 ^ (e + 1) - 1) / 3) % mod) * 16 +
                  (p % 16 + e)) := by
  have hS16 : p % 16 < 16 := by omega
  have hval_eq : p / 16 + d * (2 ^ i * pow2Small (p % 16)) = p / 16 + 2 ^ (i + p % 16) * d := by
    rw [pow2Small_eq (p % 16) hS16, ← Nat.pow_add, Nat.mul_comm]
  unfold stepOneCfg
  simp only [hval_eq]
  generalize hval : p / 16 + 2 ^ (i + p % 16) * d = val
  generalize hSp : p % 16 = S at hS hS16 ⊢
  by_cases hm2 : val % 3 = 2
  · have hb2 : Nat.beq (val % 3) 2 = true := Nat.beq_eq.mpr hm2
    simp only [hb2, ↓reduceIte]
    rw [mem_stepLoop mod val _ _ _ _ _ _ (by omega)]
    constructor
    · rintro (hacc | ⟨k, hk, hx⟩)
      · exact Or.inl hacc
      · refine Or.inr ⟨by omega, 2 * k, hk, ?_, ?_⟩
        · have hmod : 2 ^ (2 * k + 1) % 3 = 2 := by rw [← pow4_mul_two k, Nat.mul_mod, mod3_pow4]
          have hprod : (2 ^ (2 * k + 1) * val) % 3 = 1 := by rw [Nat.mul_mod, hmod, hm2]
          have hpos : 1 ≤ 2 ^ (2 * k + 1) * val := mul_pow2_pos (2 * k) val (by omega)
          omega
        · rw [← pow4_mul_two k]; exact hx
    · rintro (hacc | ⟨_, e, he, hdiv, hx⟩)
      · exact Or.inl hacc
      · have heven : e % 2 = 0 := by
          by_cases h0 : e % 2 = 0
          · exact h0
          exfalso
          obtain ⟨k, hk⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
          rw [hk] at hdiv
          have hmod : 2 ^ (2 * k + 1 + 1) % 3 = 1 := by
            rw [show 2 * k + 1 + 1 = 2 * k + 2 from rfl, ← pow4_mul_four k, Nat.mul_mod, mod3_pow4]
          have hprod : (2 ^ (2 * k + 1 + 1) * val) % 3 = 2 := by rw [Nat.mul_mod, hmod, hm2]
          have hpos : 1 ≤ 2 ^ (2 * k + 1 + 1) * val := mul_pow2_pos (2 * k + 1) val (by omega)
          omega
        obtain ⟨k, hk⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
        refine Or.inr ⟨k, by omega, ?_⟩
        rw [hk] at hx; rw [pow4_mul_two k]; exact hx
  · have hb2 : Nat.beq (val % 3) 2 = false := by
      cases h : Nat.beq (val % 3) 2 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true h) hm2
    simp only [hb2, Bool.false_eq_true, ↓reduceIte]
    by_cases hm1 : val % 3 = 1
    · have hb1 : Nat.beq (val % 3) 1 = true := Nat.beq_eq.mpr hm1
      simp only [hb1, ↓reduceIte]
      by_cases hlt : S < J
      · have hblt : Nat.blt S J = true := Nat.blt_eq.mpr hlt
        simp only [hblt, ↓reduceIte]
        rw [mem_stepLoop mod val _ _ _ _ _ _ (by omega)]
        constructor
        · rintro (hacc | ⟨k, hk, hx⟩)
          · exact Or.inl hacc
          · refine Or.inr ⟨by omega, 2 * k + 1, by omega, ?_, ?_⟩
            · have hmod : 2 ^ (2 * k + 1 + 1) % 3 = 1 := by
                rw [show 2 * k + 1 + 1 = 2 * k + 2 from rfl, ← pow4_mul_four k, Nat.mul_mod, mod3_pow4]
              have hprod : (2 ^ (2 * k + 1 + 1) * val) % 3 = 1 := by rw [Nat.mul_mod, hmod, hm1]
              have hpos : 1 ≤ 2 ^ (2 * k + 1 + 1) * val := mul_pow2_pos (2 * k + 1) val (by omega)
              omega
            · have e1 : S + (2 * k + 1) = S + 1 + 2 * k := by omega
              rw [show 2 * k + 1 + 1 = 2 * k + 2 from rfl, ← pow4_mul_four k, e1]; exact hx
        · rintro (hacc | ⟨_, e, he, hdiv, hx⟩)
          · exact Or.inl hacc
          · have hodd : e % 2 = 1 := by
              by_cases h1 : e % 2 = 1
              · exact h1
              exfalso
              obtain ⟨k, hk⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
              rw [hk] at hdiv
              have hmod : 2 ^ (2 * k + 1) % 3 = 2 := by rw [← pow4_mul_two k, Nat.mul_mod, mod3_pow4]
              have hprod : (2 ^ (2 * k + 1) * val) % 3 = 2 := by rw [Nat.mul_mod, hmod, hm1]
              have hpos : 1 ≤ 2 ^ (2 * k + 1) * val := mul_pow2_pos (2 * k) val (by omega)
              omega
            obtain ⟨k, hk⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
            refine Or.inr ⟨k, by omega, ?_⟩
            rw [hk] at hx
            have e1 : S + 1 + 2 * k = S + (2 * k + 1) := by omega
            rw [pow4_mul_four k, e1]; exact hx
      · have hblt : Nat.blt S J = false := by
          cases h : Nat.blt S J with
          | false => rfl
          | true => exact absurd (Nat.blt_eq.mp h) hlt
        simp only [hblt, Bool.false_eq_true, ↓reduceIte]
        constructor
        · exact Or.inl
        · rintro (hacc | ⟨_, e, he, hdiv, _⟩)
          · exact hacc
          · have he0 : e = 0 := by omega
            subst he0
            simp only [Nat.zero_add, Nat.pow_one] at hdiv
            omega
    · have hb1 : Nat.beq (val % 3) 1 = false := by
        cases h : Nat.beq (val % 3) 1 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true h) hm1
      simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      have hm0 : val % 3 = 0 := by omega
      constructor
      · exact Or.inl
      · rintro (hacc | ⟨hne, _⟩)
        · exact hacc
        · exact absurd hm0 hne

private theorem mem_stepArmAux (mod J i d : Nat) (hJ : J < 16) :
    ∀ cfgs acc x, (∀ p ∈ cfgs, p % 16 ≤ J) →
      (x ∈ stepArmAux mod J (2 ^ i) d cfgs acc ↔
        x ∈ acc ∨ ∃ p ∈ cfgs,
          (p / 16 + 2 ^ (i + p % 16) * d) % 3 ≠ 0 ∧
          ∃ e, e ≤ J - p % 16 ∧
            (2 ^ (e + 1) * (p / 16 + 2 ^ (i + p % 16) * d) - 1) % 3 = 0 ∧
            x = ((((p / 16 + 2 ^ (i + p % 16) * d) * 2 ^ (e + 1) - 1) / 3) % mod) * 16 +
                  (p % 16 + e))
  | [], acc, x, _ => by simp [stepArmAux]
  | p :: ps, acc, x, hbound => by
      simp only [stepArmAux]
      rw [mem_stepArmAux mod J i d hJ ps _ x (fun q hq => hbound q (List.mem_cons_of_mem p hq))]
      rw [mem_stepOneCfg mod J i d p acc x (hbound p List.mem_cons_self) hJ]
      constructor
      · rintro ((hacc | hp) | ⟨q, hq, hrest⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨p, List.mem_cons_self, hp⟩
        · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, hrest⟩
      · rintro (hacc | ⟨q, hq, hrest⟩)
        · exact Or.inl (Or.inl hacc)
        · cases List.mem_cons.mp hq with
          | inl hqp => subst hqp; exact Or.inl (Or.inr hrest)
          | inr hqps => exact Or.inr ⟨q, hqps, hrest⟩

private theorem stepArm_valid (mod J i d : Nat) (hJ : J < 16) (cfgs : List Nat)
    (hbound : ∀ p ∈ cfgs, p % 16 ≤ J) :
    ∀ x ∈ stepArm mod J (2 ^ i) d cfgs, x % 16 ≤ J := by
  intro x hx
  unfold stepArm at hx
  rw [mem_stepArmAux mod J i d hJ cfgs [] x hbound] at hx
  rcases hx with hnil | ⟨p, hp, _, e, he, _, rfl⟩
  · cases hnil
  · have hpJ := hbound p hp
    omega

/-! ### Part 3: Single-arm semantic reflection against `TrancheCount.Cheap` -/

/-- Exact semantics of an arm configuration list `cfgs` at step `i` with `m` blocks remaining. -/
def ArmOk (m J i q : Nat) (cfgs : List Nat) : Prop :=
  ∃ p ∈ cfgs, p % 16 ≤ J ∧
    Cheap m (J - p % 16) ((p / 16 + 2 ^ (i + p % 16) * q) % 3 ^ (m + 1))

private theorem acceptArm_iff (J i q : Nat) (hJ : J < 16) :
    ∀ cfgs, (∀ p ∈ cfgs, p % 16 ≤ J) →
      (acceptArm (2 ^ i) (q % 3) cfgs = true ↔ ArmOk 0 J i q cfgs)
  | [], _ => by simp [acceptArm, ArmOk]
  | p :: ps, hbound => by
      have hpJ : p % 16 ≤ J := hbound p List.mem_cons_self
      have hps : ∀ r ∈ ps, r % 16 ≤ J := fun r hr => hbound r (List.mem_cons_of_mem p hr)
      have hmod : (p / 16 + (q % 3) * (2 ^ i * pow2Small (p % 16))) % 3 =
          ((p / 16 + 2 ^ (i + p % 16) * q) % 3 ^ (0 + 1)) % 3 := by
        rw [pow2Small_eq (p % 16) (by omega), ← Nat.pow_add, Nat.mul_comm (q % 3),
          Nat.zero_add, Nat.pow_one, Nat.mod_mod, Nat.add_mod, Nat.mul_mod, Nat.mod_mod,
          ← Nat.mul_mod, ← Nat.add_mod]
      simp only [acceptArm]
      by_cases hz : (p / 16 + (q % 3) * (2 ^ i * pow2Small (p % 16))) % 3 = 0
      · have hbz : Nat.beq ((p / 16 + (q % 3) * (2 ^ i * pow2Small (p % 16))) % 3) 0 = true :=
          Nat.beq_eq.mpr hz
        simp only [hbz, ↓reduceIte]
        rw [acceptArm_iff J i q hJ ps hps]
        constructor
        · rintro ⟨r, hr, hrJ, hch⟩
          exact ⟨r, List.mem_cons_of_mem p hr, hrJ, hch⟩
        · rintro ⟨r, hr, hrJ, hch⟩
          cases List.mem_cons.mp hr with
          | inl hrp =>
            subst hrp
            simp only [Cheap] at hch
            omega
          | inr hrps => exact ⟨r, hrps, hrJ, hch⟩
      · have hbz : Nat.beq ((p / 16 + (q % 3) * (2 ^ i * pow2Small (p % 16))) % 3) 0 = false := by
          cases h : Nat.beq ((p / 16 + (q % 3) * (2 ^ i * pow2Small (p % 16))) % 3) 0 with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true h) hz
        simp only [hbz, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro _
          refine ⟨p, List.mem_cons_self, hpJ, ?_⟩
          simp only [Cheap]; omega
        · intro _; trivial

private theorem armOk_step (m J i q : Nat) (hJ : J < 16) (cfgs : List Nat)
    (hbound : ∀ p ∈ cfgs, p % 16 ≤ J) :
    ArmOk (m + 1) J i q cfgs ↔
      ArmOk m J (i + 1) (q / 3) (stepArm (3 ^ (m + 1)) J (2 ^ i) (q % 3) cfgs) := by
  constructor
  · rintro ⟨p, hp, hpJ, hch⟩
    rw [cheap_mod_pow3 (m + 1) (J - p % 16)] at hch
    rcases hch with ⟨hr3, e, he, hdiv, hrec⟩
    let S := p % 16
    let c := p / 16
    let val := c + 2 ^ (i + S) * (q % 3)
    have hval3 : val % 3 = (c + 2 ^ (i + S) * q) % 3 := by
      dsimp [val]
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hval_ne : val % 3 ≠ 0 := by rw [hval3]; exact hr3
    have hdiv_val : (2 ^ (e + 1) * val - 1) % 3 = 0 := by
      have hm : (2 ^ (e + 1) * val) % 3 = (2 ^ (e + 1) * (c + 2 ^ (i + S) * q)) % 3 := by
        rw [Nat.mul_mod, hval3, ← Nat.mul_mod]
      have hp1 : 1 ≤ 2 ^ (e + 1) * val := mul_pow2_pos e _ (pos_of_mod3_ne_zero hval_ne)
      have hp2 : 1 ≤ 2 ^ (e + 1) * (c + 2 ^ (i + S) * q) :=
        mul_pow2_pos e _ (pos_of_mod3_ne_zero hr3)
      rw [mod3_sub1_eq hp1 hp2 hm]; exact hdiv
    let cNew := ((val * 2 ^ (e + 1) - 1) / 3) % 3 ^ (m + 1)
    let pNew := cNew * 16 + (S + e)
    have hpNew_mem : pNew ∈ stepArm (3 ^ (m + 1)) J (2 ^ i) (q % 3) cfgs := by
      unfold stepArm
      rw [mem_stepArmAux _ J i (q % 3) hJ cfgs [] pNew hbound]
      exact Or.inr ⟨p, hp, hval_ne, e, he, hdiv_val, rfl⟩
    have hSe16 : S + e < 16 := by omega
    refine ⟨pNew, hpNew_mem, by dsimp [pNew]; omega, ?_⟩
    have hmodp : pNew % 16 = S + e := by dsimp [pNew]; omega
    have hdivp : pNew / 16 = cNew := by dsimp [pNew]; omega
    rw [hmodp, hdivp]
    have hsubJ : J - (S + e) = J - S - e := by omega
    rw [hsubJ, ← stepRes_affine m i S e c q hval_ne]
    exact hrec
  · rintro ⟨pNew, hpNew, _, hrec⟩
    unfold stepArm at hpNew
    rw [mem_stepArmAux _ J i (q % 3) hJ cfgs [] pNew hbound] at hpNew
    rcases hpNew with hnil | ⟨p, hp, hval_ne, e, he, hdiv_val, rfl⟩
    · cases hnil
    · have hpJ : p % 16 ≤ J := hbound p hp
      let S := p % 16
      let c := p / 16
      let val := c + 2 ^ (i + S) * (q % 3)
      have hSe16 : S + e < 16 := by omega
      have hmodp : ((((val * 2 ^ (e + 1) - 1) / 3) % 3 ^ (m + 1)) * 16 + (S + e)) % 16 = S + e := by
        omega
      have hdivp : ((((val * 2 ^ (e + 1) - 1) / 3) % 3 ^ (m + 1)) * 16 + (S + e)) / 16 =
          ((val * 2 ^ (e + 1) - 1) / 3) % 3 ^ (m + 1) := by omega
      change Cheap m (J - (((((val * 2 ^ (e + 1) - 1) / 3) % 3 ^ (m + 1)) * 16 + (S + e)) % 16))
        ((((((val * 2 ^ (e + 1) - 1) / 3) % 3 ^ (m + 1)) * 16 + (S + e)) / 16 +
          2 ^ (i + 1 + (((((val * 2 ^ (e + 1) - 1) / 3) % 3 ^ (m + 1)) * 16 + (S + e)) % 16)) * (q / 3)) %
          3 ^ (m + 1)) at hrec
      rw [hmodp, hdivp] at hrec
      refine ⟨p, hp, hpJ, ?_⟩
      rw [cheap_mod_pow3 (m + 1) (J - S)]
      have hval3 : val % 3 = (c + 2 ^ (i + S) * q) % 3 := by
        dsimp [val]
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      have hne3 : (c + 2 ^ (i + S) * q) % 3 ≠ 0 := by rw [← hval3]; exact hval_ne
      refine ⟨hne3, e, he, ?_, ?_⟩
      · have hm : (2 ^ (e + 1) * val) % 3 = (2 ^ (e + 1) * (c + 2 ^ (i + S) * q)) % 3 := by
          rw [Nat.mul_mod, hval3, ← Nat.mul_mod]
        have hp1 : 1 ≤ 2 ^ (e + 1) * val := mul_pow2_pos e _ (pos_of_mod3_ne_zero hval_ne)
        have hp2 : 1 ≤ 2 ^ (e + 1) * (c + 2 ^ (i + S) * q) :=
          mul_pow2_pos e _ (pos_of_mod3_ne_zero hne3)
        rw [← mod3_sub1_eq hp1 hp2 hm]; exact hdiv_val
      · have hsubJ : J - S - e = J - (S + e) := by omega
        rw [hsubJ, stepRes_affine m i S e c q hval_ne]
        exact hrec

/-- Boolean mirror of `ArmOk` for clean finite-range counting. -/
def armB : Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, _, i, q, cfgs => acceptArm (2 ^ i) (q % 3) cfgs
  | m + 1, J, i, q, cfgs =>
      match stepArm (3 ^ (m + 1)) J (2 ^ i) (q % 3) cfgs with
      | [] => false
      | nx => armB m J (i + 1) (q / 3) nx

private theorem armB_nil (m J i q : Nat) : armB m J i q [] = false := by
  cases m with
  | zero => rfl
  | succ m => simp [armB, stepArm, stepArmAux]

private theorem armB_eq_true_iff (J : Nat) (hJ : J < 16) :
    ∀ m i q cfgs, (∀ p ∈ cfgs, p % 16 ≤ J) →
      (armB m J i q cfgs = true ↔ ArmOk m J i q cfgs)
  | 0, i, q, cfgs, hbound => acceptArm_iff J i q hJ cfgs hbound
  | m + 1, i, q, cfgs, hbound => by
      simp only [armB]
      have hvalid := stepArm_valid (3 ^ (m + 1)) J i (q % 3) hJ cfgs hbound
      cases hnx : stepArm (3 ^ (m + 1)) J (2 ^ i) (q % 3) cfgs with
      | nil =>
        rw [armOk_step m J i q hJ cfgs hbound, hnx]
        simp [ArmOk]
      | cons a as =>
        rw [armOk_step m J i q hJ cfgs hbound, hnx]
        exact armB_eq_true_iff J hJ m (i + 1) (q / 3) (a :: as) (hnx ▸ hvalid)

private theorem armB_step_unfold (m J i q : Nat) (cfgs : List Nat) :
    armB (m + 1) J i q cfgs =
      armB m J (i + 1) (q / 3) (stepArm (3 ^ (m + 1)) J (2 ^ i) (q % 3) cfgs) := by
  simp only [armB]
  cases h : stepArm (3 ^ (m + 1)) J (2 ^ i) (q % 3) cfgs with
  | nil => exact (armB_nil m J (i + 1) (q / 3)).symm
  | cons a as => rfl

/-! ### Part 4: Lag-two identity for `z = (9 * x + 8) % 3 ^ (N + 1)` -/

private theorem z_arm_initial (N J x : Nat) (hN : 2 ≤ N) (hJ : J < 16) :
    armB (N - 2) J 2 x (stepArm (3 ^ (N - 1)) J 2 2 (stepArm (3 ^ N) J 1 2 [0])) = true ↔
      Cheap N J ((9 * x + 8) % 3 ^ (N + 1)) := by
  let z := (9 * x + 8) % 3 ^ (N + 1)
  let z1 := stepArm (3 ^ N) J 1 2 [0]
  let z2 := stepArm (3 ^ (N - 1)) J 2 2 z1
  have hbound0 : ∀ p ∈ ([0] : List Nat), p % 16 ≤ J := by simp
  have hbound1 : ∀ p ∈ z1, p % 16 ≤ J :=
    stepArm_valid (3 ^ N) J 0 2 hJ [0] hbound0
  have hbound2 : ∀ p ∈ z2, p % 16 ≤ J :=
    stepArm_valid (3 ^ (N - 1)) J 1 2 hJ z1 hbound1
  have hN1 : N = (N - 1) + 1 := by omega
  have hN2 : N - 1 = (N - 2) + 1 := by omega
  have hz_mod3 : z % 3 = 2 := by
    dsimp [z]
    rw [mod3_of_mod_pow3 N (9 * x + 8)]
    omega
  have hpow9 : 3 ^ (N + 1) = 9 * 3 ^ (N - 1) := by
    have : N + 1 = 2 + (N - 1) := by omega
    rw [this, Nat.pow_add]
  have hz_eq : z = 9 * (x % 3 ^ (N - 1)) + 8 := by
    dsimp [z]
    rw [hpow9]
    have hxlt : x % 3 ^ (N - 1) < 3 ^ (N - 1) := Nat.mod_lt x (Nat.pow_pos (by omega))
    have hrem : 9 * (x % 3 ^ (N - 1)) + 8 < 9 * 3 ^ (N - 1) := by omega
    have hsplit : 9 * x + 8 = (9 * (x % 3 ^ (N - 1)) + 8) + (9 * 3 ^ (N - 1)) * (x / 3 ^ (N - 1)) := by
      have hdiv := Nat.div_add_mod x (3 ^ (N - 1))
      have h1 : 9 * x = 9 * (3 ^ (N - 1) * (x / 3 ^ (N - 1)) + x % 3 ^ (N - 1)) := by
        congr 1; omega
      rw [h1, Nat.mul_add, ← Nat.mul_assoc]; omega
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]
  have hz_div3_mod3 : (z / 3) % 3 = 2 := by rw [hz_eq]; omega
  have hz_div9 : z / 3 / 3 = x % 3 ^ (N - 1) := by rw [hz_eq]; omega
  have hcheap_z : Cheap N J z ↔ ArmOk N J 0 z [0] := by
    unfold ArmOk
    constructor
    · intro h
      refine ⟨0, List.mem_cons_self, by omega, ?_⟩
      simpa using (cheap_mod_pow3 N J z).mpr h
    · rintro ⟨p, hp, _, h⟩
      simp only [List.mem_singleton] at hp; subst hp
      simp only [Nat.zero_mod, Nat.zero_div, Nat.sub_zero, Nat.add_zero, Nat.pow_zero,
        Nat.one_mul, Nat.zero_add] at h
      exact (cheap_mod_pow3 N J z).mp h
  have hstep1 : ArmOk N J 0 z [0] ↔ ArmOk (N - 1) J 1 (z / 3) z1 := by
    have h := armOk_step (N - 1) J 0 z hJ [0] hbound0
    rw [hz_mod3, ← hN1] at h
    exact h
  have hstep2 : ArmOk (N - 1) J 1 (z / 3) z1 ↔ ArmOk (N - 2) J 2 (z / 3 / 3) z2 := by
    have h := armOk_step (N - 2) J 1 (z / 3) hJ z1 hbound1
    rw [hz_div3_mod3, ← hN2] at h
    exact h
  have hmod_x : ArmOk (N - 2) J 2 (x % 3 ^ (N - 1)) z2 ↔ ArmOk (N - 2) J 2 x z2 := by
    have hNm1 : N - 2 + 1 = N - 1 := by omega
    unfold ArmOk
    have heq (p : Nat) :
        (p / 16 + 2 ^ (2 + p % 16) * (x % 3 ^ (N - 1))) % 3 ^ (N - 2 + 1) =
        (p / 16 + 2 ^ (2 + p % 16) * x) % 3 ^ (N - 2 + 1) := by
      rw [hNm1, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    constructor
    · rintro ⟨p, hp, h1, h2⟩; exact ⟨p, hp, h1, heq p ▸ h2⟩
    · rintro ⟨p, hp, h1, h2⟩; exact ⟨p, hp, h1, (heq p).symm ▸ h2⟩
  rw [armB_eq_true_iff J hJ (N - 2) 2 x z2 hbound2, ← hmod_x, ← hz_div9, ← hstep2, ← hstep1,
    ← hcheap_z]

/-! ### Part 5: Weighted DP aggregation soundness -/

/-- Weighted evaluation of a DP layer against any suffix-count function `F : Key → Nat`. -/
def evalLayer (F : Key → Nat) : List (Key × Nat) → Nat
  | [] => 0
  | (k, v) :: rest => v * F k + evalLayer F rest

private theorem evalLayer_append (F : Key → Nat) :
    ∀ xs ys, evalLayer F (xs ++ ys) = evalLayer F xs + evalLayer F ys
  | [], ys => by simp [evalLayer]
  | (k, v) :: xs, ys => by
      simp only [List.cons_append, evalLayer, evalLayer_append F xs ys]
      omega

private theorem cmpList_eq_iff : ∀ xs ys, cmpList xs ys = .eq → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [cmpList] at h
  | _ :: _, [], h => by simp [cmpList] at h
  | x :: xs, y :: ys, h => by
      simp only [cmpList] at h
      cases h1 : Nat.blt x y with
      | true => rw [h1] at h; simp at h
      | false =>
        cases h2 : Nat.blt y x with
        | true => rw [h1, h2] at h; simp at h
        | false =>
          rw [h1, h2] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hxy : x = y := by
            have hn1 : ¬(x < y) := fun lt => by
              have := Nat.blt_eq.mpr lt; rw [h1] at this; cases this
            have hn2 : ¬(y < x) := fun lt => by
              have := Nat.blt_eq.mpr lt; rw [h2] at this; cases this
            omega
          rw [hxy, cmpList_eq_iff xs ys h]

private theorem cmpKey_eq_iff (a b : Key) (h : cmpKey a b = .eq) : a = b := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  unfold cmpKey at h
  cases hc : cmpList a1 b1 with
  | lt => rw [hc] at h; cases h
  | gt => rw [hc] at h; cases h
  | eq =>
    rw [hc] at h
    rw [cmpList_eq_iff a1 b1 hc, cmpList_eq_iff a2 b2 h]

private theorem evalLayer_mergeAddAux (F : Key → Nat) :
    ∀ fuel xs ys, evalLayer F (mergeAddAux fuel xs ys) = evalLayer F xs + evalLayer F ys
  | 0, xs, ys => evalLayer_append F xs ys
  | _ + 1, [], ys => by simp [mergeAddAux, evalLayer]
  | _ + 1, _ :: _, [] => by simp [mergeAddAux, evalLayer]
  | fuel + 1, (k1, v1) :: xs, (k2, v2) :: ys => by
      simp only [mergeAddAux]
      cases hc : cmpKey k1 k2 with
      | lt =>
        simp only [evalLayer, evalLayer_mergeAddAux F fuel xs ((k2, v2) :: ys)]
        omega
      | gt =>
        simp only [evalLayer, evalLayer_mergeAddAux F fuel ((k1, v1) :: xs) ys]
        omega
      | eq =>
        have hk : k1 = k2 := cmpKey_eq_iff k1 k2 hc
        subst hk
        simp only [evalLayer, evalLayer_mergeAddAux F fuel xs ys, Nat.add_mul]
        omega

private def sumLayers (F : Key → Nat) : List (List (Key × Nat)) → Nat
  | [] => 0
  | xs :: xss => evalLayer F xs + sumLayers F xss

private theorem sumLayers_mergePairs (F : Key → Nat) :
    ∀ xss, sumLayers F (mergePairs xss) = sumLayers F xss
  | [] => rfl
  | [x] => rfl
  | x :: y :: rest => by
      simp only [mergePairs, sumLayers, mergeAdd, evalLayer_mergeAddAux, sumLayers_mergePairs F rest]
      omega

private theorem evalLayer_flatten (F : Key → Nat) :
    ∀ xss, evalLayer F xss.flatten = sumLayers F xss
  | [] => rfl
  | xs :: xss => by
      simp only [List.flatten_cons, evalLayer_append, sumLayers, evalLayer_flatten F xss]

private theorem evalLayer_mergeAllAux (F : Key → Nat) :
    ∀ fuel xss, evalLayer F (mergeAllAux fuel xss) = sumLayers F xss
  | 0, xss => evalLayer_flatten F xss
  | _ + 1, [] => rfl
  | _ + 1, [x] => by simp [mergeAllAux, sumLayers]
  | fuel + 1, x :: y :: rest => by
      simp only [mergeAllAux]
      rw [evalLayer_mergeAllAux F fuel (mergePairs (x :: y :: rest)), sumLayers_mergePairs]

private theorem sumLayers_map_singleton (F : Key → Nat) :
    ∀ xs, sumLayers F (xs.map (fun p => [p])) = evalLayer F xs
  | [] => rfl
  | (k, v) :: xs => by
      simp only [List.map_cons, sumLayers, evalLayer, Nat.add_zero, sumLayers_map_singleton F xs]

private theorem evalLayer_sortAndCombine (F : Key → Nat) (xs : List (Key × Nat)) :
    evalLayer F (sortAndCombine xs) = evalLayer F xs := by
  unfold sortAndCombine
  rw [evalLayer_mergeAllAux, sumLayers_map_singleton]

/-! ### Part 6: Base-3 range splitting and full reflection theorem -/

private theorem filter_singleton_eq (P Q : Nat → Bool) (a b : Nat) (h : P a = Q b) :
    ([a].filter P).length = ([b].filter Q).length := by
  simp only [List.filter]
  rw [h]
  cases Q b <;> rfl

private theorem filter_range_mul3 (P : Nat → Bool) :
    ∀ M, ((List.range (3 * M)).filter P).length =
      ((List.range M).filter (fun q => P (3 * q))).length +
      ((List.range M).filter (fun q => P (3 * q + 1))).length +
      ((List.range M).filter (fun q => P (3 * q + 2))).length
  | 0 => rfl
  | M + 1 => by
      have h3 : 3 * (M + 1) = 3 * M + 1 + 1 + 1 := by omega
      rw [h3, List.range_succ, List.range_succ, List.range_succ,
        List.filter_append, List.filter_append, List.filter_append,
        List.length_append, List.length_append, List.length_append,
        filter_range_mul3 P M]
      rw [List.range_succ, List.filter_append, List.filter_append, List.filter_append,
        List.length_append, List.length_append, List.length_append]
      have e0 := filter_singleton_eq P (fun q => P (3 * q)) (3 * M) M rfl
      have e1 := filter_singleton_eq P (fun q => P (3 * q + 1)) (3 * M + 1) M rfl
      have e2 := filter_singleton_eq P (fun q => P (3 * q + 2)) (3 * M + 1 + 1) M
        (by congr 1)
      rw [e0, e1, e2]
      omega

private theorem filter_range_pow3_succ (P : Nat → Bool) (r : Nat) :
    ((List.range (3 ^ (r + 1))).filter P).length =
      ((List.range (3 ^ r)).filter (fun q => P (3 * q))).length +
      ((List.range (3 ^ r)).filter (fun q => P (3 * q + 1))).length +
      ((List.range (3 ^ r)).filter (fun q => P (3 * q + 2))).length := by
  rw [Nat.pow_succ, Nat.mul_comm]
  exact filter_range_mul3 P (3 ^ r)

/-- Exact number of surviving suffixes `q < 3^(N + 1 - k)` from joint state `(xc, zc)` at layer `k`. -/
def suffixCount (N J k : Nat) (st : Key) : Nat :=
  ((List.range (3 ^ (N + 1 - k))).filter
    (fun q => armB (N - k) J k q st.1 && armB (N - (k + 2)) J (k + 2) q st.2)).length

/-- Exact number of surviving `x`-only suffixes `q < 9` at layer `k = N - 1`. -/
def suffixCountX (J N : Nat) (st : Key) : Nat :=
  ((List.range 9).filter (fun q => armB 1 J (N - 1) q st.1)).length

private theorem suffixCount_step (N J k : Nat) (hk : k + 2 < N) (xc zc : List Nat) :
    suffixCount N J k (xc, zc) =
      (let nx := stepArm (3 ^ (N - k)) J (2 ^ k) 0 xc
       let nz := stepArm (3 ^ (N - (k + 2))) J (2 ^ (k + 2)) 0 zc
       if nx.isEmpty || nz.isEmpty then 0 else suffixCount N J (k + 1) (nx, nz)) +
      (let nx := stepArm (3 ^ (N - k)) J (2 ^ k) 1 xc
       let nz := stepArm (3 ^ (N - (k + 2))) J (2 ^ (k + 2)) 1 zc
       if nx.isEmpty || nz.isEmpty then 0 else suffixCount N J (k + 1) (nx, nz)) +
      (let nx := stepArm (3 ^ (N - k)) J (2 ^ k) 2 xc
       let nz := stepArm (3 ^ (N - (k + 2))) J (2 ^ (k + 2)) 2 zc
       if nx.isEmpty || nz.isEmpty then 0 else suffixCount N J (k + 1) (nx, nz)) := by
  unfold suffixCount
  have hpow : N + 1 - k = (N + 1 - (k + 1)) + 1 := by omega
  have hnx : N - k = (N - (k + 1)) + 1 := by omega
  have hnz : N - (k + 2) = (N - (k + 1 + 2)) + 1 := by omega
  rw [hpow, filter_range_pow3_succ]
  have branch (d : Nat) (hd : d < 3) :
      ((List.range (3 ^ (N + 1 - (k + 1)))).filter
        (fun q => armB (N - k) J k (3 * q + d) xc &&
                  armB (N - (k + 2)) J (k + 2) (3 * q + d) zc)).length =
      (let nx := stepArm (3 ^ (N - k)) J (2 ^ k) d xc
       let nz := stepArm (3 ^ (N - (k + 2))) J (2 ^ (k + 2)) d zc
       if nx.isEmpty || nz.isEmpty then 0 else
         ((List.range (3 ^ (N + 1 - (k + 1)))).filter
           (fun q => armB (N - (k + 1)) J (k + 1) q nx &&
                     armB (N - (k + 1 + 2)) J (k + 1 + 2) q nz)).length) := by
    have hq_mod (q : Nat) : (3 * q + d) % 3 = d := by omega
    have hq_div (q : Nat) : (3 * q + d) / 3 = q := by omega
    have hstepX (q : Nat) :
        armB (N - k) J k (3 * q + d) xc =
          armB (N - (k + 1)) J (k + 1) q (stepArm (3 ^ (N - k)) J (2 ^ k) d xc) := by
      have h := armB_step_unfold (N - (k + 1)) J k (3 * q + d) xc
      rw [← hnx, hq_mod, hq_div] at h
      exact h
    have hstepZ (q : Nat) :
        armB (N - (k + 2)) J (k + 2) (3 * q + d) zc =
          armB (N - (k + 1 + 2)) J (k + 1 + 2) q
            (stepArm (3 ^ (N - (k + 2))) J (2 ^ (k + 2)) d zc) := by
      have h := armB_step_unfold (N - (k + 1 + 2)) J (k + 2) (3 * q + d) zc
      have hk12 : k + 2 + 1 = k + 1 + 2 := by omega
      rw [← hnz, hq_mod, hq_div, hk12] at h
      exact h
    simp only [hstepX, hstepZ]
    generalize stepArm (3 ^ (N - k)) J (2 ^ k) d xc = nx
    generalize stepArm (3 ^ (N - (k + 2))) J (2 ^ (k + 2)) d zc = nz
    cases nx with
    | nil =>
      simp only [List.isEmpty_nil, Bool.true_or, ↓reduceIte, armB_nil, Bool.false_and]
      rw [List.filter_eq_nil_iff.mpr (by intro _ _; simp)]
      rfl
    | cons ax axs =>
      cases nz with
      | nil =>
        simp only [List.isEmpty_cons, List.isEmpty_nil, Bool.false_or, ↓reduceIte,
          armB_nil, Bool.and_false]
        rw [List.filter_eq_nil_iff.mpr (by intro _ _; simp)]
        rfl
      | cons az azs =>
        simp only [List.isEmpty_cons, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have b0 := branch 0 (by omega)
  have b1 := branch 1 (by omega)
  have b2 := branch 2 (by omega)
  simp only [Nat.add_zero] at b0
  rw [b0, b1, b2]

private theorem evalLayer_expandOne (N J k : Nat) (hk : k + 2 < N)
    (xc zc : List Nat) (cnt : Nat) (acc : List (Key × Nat)) :
    evalLayer (suffixCount N J (k + 1))
      (expandOne (3 ^ (N - k)) (3 ^ (N - (k + 2))) J (2 ^ k) (2 ^ (k + 2)) xc zc cnt acc) =
    cnt * suffixCount N J k (xc, zc) + evalLayer (suffixCount N J (k + 1)) acc := by
  unfold expandOne
  have hgo (d : Nat) (a : List (Key × Nat)) :
      evalLayer (suffixCount N J (k + 1))
        (let nx := stepArm (3 ^ (N - k)) J (2 ^ k) d xc
         match nx with
         | [] => a
         | _ =>
           let nz := stepArm (3 ^ (N - (k + 2))) J (2 ^ (k + 2)) d zc
           match nz with
           | [] => a
           | _ => ((nx, nz), cnt) :: a) =
      cnt * (let nx := stepArm (3 ^ (N - k)) J (2 ^ k) d xc
             let nz := stepArm (3 ^ (N - (k + 2))) J (2 ^ (k + 2)) d zc
             if nx.isEmpty || nz.isEmpty then 0 else suffixCount N J (k + 1) (nx, nz)) +
        evalLayer (suffixCount N J (k + 1)) a := by
    dsimp only
    cases hnx : stepArm (3 ^ (N - k)) J (2 ^ k) d xc with
    | nil => simp
    | cons ax axs =>
      cases hnz : stepArm (3 ^ (N - (k + 2))) J (2 ^ (k + 2)) d zc with
      | nil => simp
      | cons az azs => simp [evalLayer]
  rw [hgo 2, hgo 1, hgo 0, suffixCount_step N J k hk xc zc, Nat.mul_add, Nat.mul_add]
  omega

private theorem evalLayer_expandLayer (N J k : Nat) (hk : k + 2 < N) :
    ∀ layer acc,
      evalLayer (suffixCount N J (k + 1))
        (expandLayer (3 ^ (N - k)) (3 ^ (N - (k + 2))) J (2 ^ k) (2 ^ (k + 2)) layer acc) =
      evalLayer (suffixCount N J k) layer + evalLayer (suffixCount N J (k + 1)) acc
  | [], acc => by simp [expandLayer, evalLayer]
  | ((xc, zc), cnt) :: rest, acc => by
      simp only [expandLayer, evalLayer]
      rw [evalLayer_expandLayer N J k hk rest _, evalLayer_expandOne N J k hk xc zc cnt acc]
      omega

private theorem evalLayer_stepJointLayer (N J k : Nat) (hk : k + 2 < N)
    (layer : List (Key × Nat)) :
    evalLayer (suffixCount N J (k + 1)) (stepJointLayer N J k layer) =
      evalLayer (suffixCount N J k) layer := by
  unfold stepJointLayer
  rw [evalLayer_sortAndCombine, evalLayer_expandLayer N J k hk layer [], evalLayer, Nat.add_zero]

private theorem evalLayer_runJointLoop (N J : Nat) :
    ∀ fuel k layer, k + fuel + 2 ≤ N →
      evalLayer (suffixCount N J (k + fuel)) (runJointLoop N J fuel k layer) =
        evalLayer (suffixCount N J k) layer
  | 0, k, layer, _ => by simp [runJointLoop]
  | fuel + 1, k, layer, h => by
      simp only [runJointLoop]
      have hk : k + 2 < N := by omega
      have h1 : k + 1 + fuel = k + (fuel + 1) := by omega
      rw [← h1, evalLayer_runJointLoop N J fuel (k + 1) _ (by omega),
        evalLayer_stepJointLayer N J k hk layer]

private theorem countDigit1_eq (N J d1 : Nat) (hN : 2 ≤ N) (hd1 : d1 < 3) (xc : List Nat) :
    countDigit1 J (2 ^ (N - 1)) (2 ^ N) d1 xc =
      ((List.range 3).filter (fun q => armB 1 J (N - 1) (3 * q + d1) xc)).length := by
  unfold countDigit1
  have hstep (q : Nat) :
      armB 1 J (N - 1) (3 * q + d1) xc =
        armB 0 J N q (stepArm 3 J (2 ^ (N - 1)) d1 xc) := by
    rw [armB_step_unfold]
    have h1 : (3 * q + d1) % 3 = d1 := by omega
    have h2 : (3 * q + d1) / 3 = q := by omega
    have h3 : N - 1 + 1 = N := by omega
    rw [h1, h2, h3, Nat.pow_one]
  simp only [hstep]
  cases hnx : stepArm 3 J (2 ^ (N - 1)) d1 xc with
  | nil => simp [armB_nil]; rfl
  | cons a as =>
    have hr3 : List.range 3 = [0, 1, 2] := rfl
    rw [hr3]
    simp only [armB, List.filter]
    cases acceptArm (2 ^ N) 0 (a :: as) <;>
    cases acceptArm (2 ^ N) 1 (a :: as) <;>
    cases acceptArm (2 ^ N) 2 (a :: as) <;> rfl

private theorem countLast2_eq (N J : Nat) (hN : 2 ≤ N) (xc : List Nat) :
    countLast2 J (2 ^ (N - 1)) (2 ^ N) xc = suffixCountX J N (xc, []) := by
  unfold countLast2 suffixCountX
  rw [show (9 : Nat) = 3 * 3 from rfl, filter_range_mul3]
  rw [countDigit1_eq N J 0 hN (by omega), countDigit1_eq N J 1 hN (by omega),
    countDigit1_eq N J 2 hN (by omega)]
  simp only [Nat.add_zero]

private theorem suffixCount_Nm2 (N J : Nat) (hN : 2 ≤ N) (xc zc : List Nat) :
    suffixCount N J (N - 2) (xc, zc) =
      (if acceptArm (2 ^ N) 0 zc then
        match stepArm 9 J (2 ^ (N - 2)) 0 xc with | [] => 0 | nx => suffixCountX J N (nx, [])
       else 0) +
      (if acceptArm (2 ^ N) 1 zc then
        match stepArm 9 J (2 ^ (N - 2)) 1 xc with | [] => 0 | nx => suffixCountX J N (nx, [])
       else 0) +
      (if acceptArm (2 ^ N) 2 zc then
        match stepArm 9 J (2 ^ (N - 2)) 2 xc with | [] => 0 | nx => suffixCountX J N (nx, [])
       else 0) := by
  unfold suffixCount
  have h1 : N + 1 - (N - 2) = 3 := by omega
  have h2 : N - (N - 2) = 2 := by omega
  have h3 : N - (N - 2 + 2) = 0 := by omega
  have h4 : N - 2 + 2 = N := by omega
  rw [h1, h2, h3, h4, show (3 : Nat) ^ 3 = 3 * 9 from rfl, filter_range_mul3]
  have branch (d : Nat) (hd : d < 3) :
      ((List.range 9).filter (fun q => armB 2 J (N - 2) (3 * q + d) xc &&
                                       armB 0 J N (3 * q + d) zc)).length =
      (if acceptArm (2 ^ N) d zc then
        match stepArm 9 J (2 ^ (N - 2)) d xc with | [] => 0 | nx => suffixCountX J N (nx, [])
       else 0) := by
    have hq_mod (q : Nat) : (3 * q + d) % 3 = d := by omega
    have hq_div (q : Nat) : (3 * q + d) / 3 = q := by omega
    have hNm1 : N - 2 + 1 = N - 1 := by omega
    have hX (q : Nat) : armB 2 J (N - 2) (3 * q + d) xc =
        armB 1 J (N - 1) q (stepArm 9 J (2 ^ (N - 2)) d xc) := by
      rw [armB_step_unfold, hq_mod, hq_div, hNm1]
    have hZ (q : Nat) : armB 0 J N (3 * q + d) zc = acceptArm (2 ^ N) d zc := by
      simp [armB, hq_mod]
    simp only [hX, hZ]
    cases hacc : acceptArm (2 ^ N) d zc with
    | false =>
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [List.filter_eq_nil_iff.mpr (by intro _ _; simp)]
      rfl
    | true =>
      simp only [Bool.and_true, ↓reduceIte]
      cases hnx : stepArm 9 J (2 ^ (N - 2)) d xc with
      | nil =>
        simp only [armB_nil]
        rw [List.filter_eq_nil_iff.mpr (by intro _ _; simp)]
        rfl
      | cons a as => rfl
  have b0 := branch 0 (by omega)
  have b1 := branch 1 (by omega)
  have b2 := branch 2 (by omega)
  simp only [Nat.add_zero] at b0
  rw [b0, b1, b2]

private theorem evalLayer_expandFinish (N J : Nat) (hN : 2 ≤ N) :
    ∀ layer acc,
      evalLayer (suffixCountX J N) (expandFinish J (2 ^ (N - 2)) (2 ^ N) layer acc) =
        evalLayer (suffixCount N J (N - 2)) layer + evalLayer (suffixCountX J N) acc
  | [], acc => by simp [expandFinish, evalLayer]
  | ((xc, zc), cnt) :: rest, acc => by
      simp only [expandFinish, evalLayer]
      rw [evalLayer_expandFinish N J hN rest _]
      have hgo (d : Nat) (a : List (Key × Nat)) :
          evalLayer (suffixCountX J N)
            (if acceptArm (2 ^ N) d zc then
              let nx := stepArm 9 J (2 ^ (N - 2)) d xc
              match nx with | [] => a | _ => ((nx, []), cnt) :: a
             else a) =
          cnt * (if acceptArm (2 ^ N) d zc then
                   match stepArm 9 J (2 ^ (N - 2)) d xc with
                   | [] => 0 | nx => suffixCountX J N (nx, [])
                 else 0) + evalLayer (suffixCountX J N) a := by
        cases hacc : acceptArm (2 ^ N) d zc with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          cases hnx : stepArm 9 J (2 ^ (N - 2)) d xc with
          | nil => simp
          | cons a as => simp [evalLayer]
      rw [hgo 2, hgo 1, hgo 0, suffixCount_Nm2 N J hN xc zc, Nat.mul_add, Nat.mul_add]
      omega

private theorem sumFinish_eq (N J : Nat) (hN : 2 ≤ N) :
    ∀ layer acc,
      sumFinish J (2 ^ (N - 1)) (2 ^ N) layer acc =
        acc + evalLayer (suffixCountX J N) layer
  | [], acc => by simp [sumFinish, evalLayer]
  | ((xc, zc), cnt) :: rest, acc => by
      simp only [sumFinish, evalLayer]
      rw [sumFinish_eq N J hN rest _, countLast2_eq N J hN xc]
      have hsame : suffixCountX J N (xc, []) = suffixCountX J N (xc, zc) := rfl
      rw [hsame]; omega

/-- **Main Reflection Theorem**: for every `N ≥ 2` and `J < 16`, the digit-automaton
    subset DP `runDP N J` equals the exact paired both-arm tranche count `C(N, J)`. -/
theorem runDP_eq_count (N J : Nat) (hN : 2 ≤ N) (hJ : J < 16) :
    runDP N J =
      ((List.range (3 ^ (N + 1))).filter
        (fun x => cheapB2 N J x && cheapB2 N J ((9 * x + 8) % 3 ^ (N + 1)))).length := by
  unfold runDP finishDP
  rw [sumFinish_eq N J hN _ 0, Nat.zero_add, evalLayer_sortAndCombine,
    evalLayer_expandFinish N J hN _ [], evalLayer, Nat.add_zero]
  have hloop := evalLayer_runJointLoop N J (N - 2) 0
    [(([0], stepArm (3 ^ (N - 1)) J 2 2 (stepArm (3 ^ N) J 1 2 [0])), 1)] (by omega)
  simp only [Nat.zero_add] at hloop
  rw [hloop]
  simp only [evalLayer, Nat.one_mul, Nat.add_zero]
  unfold suffixCount
  simp only [Nat.sub_zero, Nat.zero_add]
  congr 1
  apply List.filter_congr
  intro x _
  have hX : armB N J 0 x [0] = cheapB2 N J x := by
    apply Bool.eq_iff_iff.mpr
    rw [armB_eq_true_iff J hJ N 0 x [0] (by simp), cheapB2_eq_true_iff]
    unfold ArmOk
    constructor
    · rintro ⟨p, hp, _, h⟩
      simp only [List.mem_singleton] at hp; subst hp
      simp only [Nat.zero_mod, Nat.zero_div, Nat.sub_zero, Nat.add_zero, Nat.pow_zero,
        Nat.one_mul, Nat.zero_add] at h
      exact (cheap_mod_pow3 N J x).mp h
    · intro h
      refine ⟨0, List.mem_cons_self, by omega, ?_⟩
      simpa using (cheap_mod_pow3 N J x).mpr h
  have hZ : armB (N - 2) J 2 x
      (stepArm (3 ^ (N - 1)) J 2 2 (stepArm (3 ^ N) J 1 2 [0])) =
      cheapB2 N J ((9 * x + 8) % 3 ^ (N + 1)) := by
    apply Bool.eq_iff_iff.mpr
    rw [z_arm_initial N J x hN hJ, cheapB2_eq_true_iff]
  rw [hX, hZ]

/-! ### Part 7: Kernel-checked paired tranche counts (no `native_decide`) -/

theorem dp_6_5 : runDP 6 5 = 515 := by decide +kernel
theorem dp_7_6 : runDP 7 6 = 1672 := by decide +kernel
theorem dp_8_6 : runDP 8 6 = 2785 := by decide +kernel
theorem dp_8_7 : runDP 8 7 = 5583 := by decide +kernel

theorem count_6_5 :
    ((List.range (3 ^ 7)).filter
      (fun x => cheapB2 6 5 x && cheapB2 6 5 ((9 * x + 8) % 3 ^ 7))).length = 515 :=
  (runDP_eq_count 6 5 (by omega) (by omega)).symm.trans dp_6_5

theorem count_7_6 :
    ((List.range (3 ^ 8)).filter
      (fun x => cheapB2 7 6 x && cheapB2 7 6 ((9 * x + 8) % 3 ^ 8))).length = 1672 :=
  (runDP_eq_count 7 6 (by omega) (by omega)).symm.trans dp_7_6

theorem count_8_6 :
    ((List.range (3 ^ 9)).filter
      (fun x => cheapB2 8 6 x && cheapB2 8 6 ((9 * x + 8) % 3 ^ 9))).length = 2785 :=
  (runDP_eq_count 8 6 (by omega) (by omega)).symm.trans dp_8_6

theorem count_8_7 :
    ((List.range (3 ^ 9)).filter
      (fun x => cheapB2 8 7 x && cheapB2 8 7 ((9 * x + 8) % 3 ^ 9))).length = 5583 :=
  (runDP_eq_count 8 7 (by omega) (by omega)).symm.trans dp_8_7

#print axioms runDP_eq_count
#print axioms count_8_7

end CollatzConjecture.DigitAutomatonDP
