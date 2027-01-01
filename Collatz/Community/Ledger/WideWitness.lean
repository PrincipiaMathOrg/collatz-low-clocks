import Collatz.Community.Ledger.FactoryWitnessSound

/-! # Wide witness checker and its soundness (for forests over 4096 components / 16384 labels)

`Ray40WitnessChecker` packs a label as `c + 2^12*(k + 2^7*a)` in 96 bits, a component entry in 24 bits and a
label index in 14 bits, so a forest has at most 4096 components and 16384 labels. The common ray-40 axis forest
(n-38a5096c2a) has 12,051 components and 34,934 labels. This module repeats the checker with wider fields:
a label is `c + 2^16*(k + 2^7*a)` in 128 bits (`labC = x % 2^16`, `labS = 3^(x / 2^16 % 2^7)`,
`labA = x / 2^23`), a component entry `start + 2^16*w` in 32 bits, and a collision reads its label `u` in 16 bits;
edge records are `kind + 4*parent + 2^18*row`. The proofs are those of `Ray40WitnessSound` and
`FactoryWitnessSound` verbatim (they never use the field widths); `iter`, `iter_spec`, `inv_iter`, `tiles`,
`tilesOk`, `tiles_sound`, `mod_succ_cases`, and the price premises `FactoryWitness.BuyerPrice`,
`FactoryWitness.Fit`, `FactoryWitness.old_priced` are reused from the landed modules. -/

namespace CollatzConjecture.WideWitness
open Ray40Witness (Tr iter iter_spec inv_iter tiles tilesOk mod_succ_cases)
open FactoryWitness (BuyerPrice Fit old_priced)

/-- Label `i` of the table. -/
def lab (G : Tr) (i : Nat) : Nat := G.get (i / 16) / 2 ^ (128 * (i % 16)) % 2 ^ 128

def labC (x : Nat) : Nat := x % 65536
def labS (x : Nat) : Nat := 3 ^ (x / 65536 % 128)
def labA (x : Nat) : Nat := x / 8388608

/-- Component entry `start + 2^16*w`. -/
def cent (CS : Tr) (c : Nat) : Nat := CS.get (c / 16) / 2 ^ (32 * (c % 16)) % 2 ^ 32

/-- The labels `x`, `y` have the same form after `d` steps on the class `res mod 2^d`. -/
def same (d res x y : Nat) : Bool :=
  match iter d res (labA x) (labS x), iter d res (labA y) (labS y) with
  | (a, s), (b, t) => Nat.beq a b && Nat.beq s t

/-- One collision: `v`, `u` given as labels. -/
def hop (d res cur v u : Nat) : Bool := Nat.beq (labC v) cur && same d res v u

def chain (G CS : Tr) (res d : Nat) : Nat → Nat → Nat → Bool
  | 0, _, cur => Nat.beq cur 0
  | n+1, x, cur =>
    hop d res cur (lab G (cent CS cur % 65536 + x % 2 ^ (cent CS cur / 65536)))
        (lab G (x / 2 ^ (cent CS cur / 65536) % 65536)) &&
      chain G CS res d n (x / 2 ^ (cent CS cur / 65536) / 65536)
        (labC (lab G (x / 2 ^ (cent CS cur / 65536) % 65536)))

/-- Leaf record check at depth `d`, residue `res`. -/
def leaf (G CS : Tr) (res d x : Nat) : Bool := chain G CS res d (x / 64 % 64) (x / 4096) 1

def cover (G CS : Tr) : Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0, _, _, _ => none
  | _, _, _, [] => none
  | f+1, dep, res, x :: xs =>
    cond (Nat.beq (x % 64) dep)
      (cond (leaf G CS res dep x) (some xs) none)
      (match cover G CS f (dep+1) res (x :: xs) with
       | some ys => cover G CS f (dep+1) (res + 2 ^ dep) ys
       | none => none)

def ok (G CS : Tr) (dep res : Nat) (D : List Nat) : Bool :=
  match cover G CS 48 dep res D with
  | some [] => true
  | _ => false

theorem same_spec {d res x y : ℕ} (h : same d res x y = true) :
    iter d res (labA x) (labS x) = iter d res (labA y) (labS y) := by
  unfold same at h
  generalize iter d res (labA x) (labS x) = p at h ⊢
  generalize iter d res (labA y) (labS y) = q at h ⊢
  obtain ⟨a, s⟩ := p
  obtain ⟨b, t⟩ := q
  dsimp only at h
  rw [Bool.and_eq_true] at h
  rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]

/-- Equal `iter d res` images give `P`-equivalent values on the class `R mod 2^d = res`. -/
theorem same_P {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {d res x y R : ℕ}
    (h : same d res x y = true) (hR : R % 2 ^ d = res) :
    P (labA x + labS x * R) ↔ P (labA y + labS y * R) := by
  have e : R = res % 2 ^ d + 2 ^ d * (R / 2 ^ d) := by
    rw [← hR, Nat.mod_mod]; exact (Nat.mod_add_div R _).symm
  have ex := iter_spec d res (labA x) (labS x) (R / 2 ^ d)
  have ey := iter_spec d res (labA y) (labS y) (R / 2 ^ d)
  rw [← e] at ex ey
  rw [inv_iter inv d, inv_iter inv d (labA y + labS y * R), ex, ey, same_spec h]

theorem chain_sound (G CS : Tr) {res d R : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hR : R % 2 ^ d = res)
    (hC : ∀ i j, labC (lab G i) = labC (lab G j) →
      (P (labA (lab G i) + labS (lab G i) * R) ↔ P (labA (lab G j) + labS (lab G j) * R)))
    (T : ℕ) : ∀ (n x cur : ℕ), chain G CS res d n x cur = true →
      (∃ i, labC (lab G i) = cur ∧ (P (labA (lab G i) + labS (lab G i) * R) ↔ P T)) →
      ∃ i, labC (lab G i) = 0 ∧ (P (labA (lab G i) + labS (lab G i) * R) ↔ P T)
  | 0, x, cur, h, ⟨i, hi, hp⟩ => by
    simp only [chain] at h
    exact ⟨i, by rw [hi, Nat.eq_of_beq_eq_true h], hp⟩
  | n+1, x, cur, h, ⟨i, hi, hp⟩ => by
    simp only [chain, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    unfold hop at h1
    rw [Bool.and_eq_true] at h1
    obtain ⟨hc, hs⟩ := h1
    refine chain_sound G CS inv hR hC T n _ _ h2 ⟨_, rfl, ?_⟩
    exact (same_P inv hs hR).symm.trans
      ((hC _ i (by rw [Nat.eq_of_beq_eq_true hc, hi])).trans hp)

/-- `cover` (any fuel): every `R` in the node `(dep, res)` lies in a passing leaf. -/
theorem cover_sound (G CS : Tr) : ∀ (f dep res : ℕ) (D ys : List ℕ),
    cover G CS f dep res D = some ys → ∀ R, R % 2 ^ dep = res →
      ∃ d r x, leaf G CS r d x = true ∧ R % 2 ^ d = r
  | 0, dep, res, D, ys, h, R, hR => by simp [cover] at h
  | f+1, dep, res, [], ys, h, R, hR => by simp [cover] at h
  | f+1, dep, res, x :: xs, ys, h, R, hR => by
    simp only [cover] at h
    cases hb : Nat.beq (x % 64) dep
    · rw [hb, Bool.cond_false] at h
      split at h
      · rename_i ys' h1
        rcases mod_succ_cases hR with h2 | h2
        · exact cover_sound G CS f (dep+1) res _ _ h1 R h2
        · exact cover_sound G CS f (dep+1) (res + 2 ^ dep) _ _ h R h2
      · simp at h
    · rw [hb, Bool.cond_true] at h
      cases hl : leaf G CS res dep x
      · rw [hl] at h; simp at h
      · exact ⟨dep, res, x, hl, hR⟩

/-- Semantic table obligation for the family `B R = A + S*R` (ray-40 SPEC with `B` and `i1` as parameters). -/
def LabelsSound (A S i1 : ℕ) (G : Tr) : Prop := ∀ R (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
  (∀ y, 0 < y → y % 9 = 1 → Row314PrepaidFrontier.old y < Row314PrepaidFrontier.old (A + S*R) → (P y ↔ P (9*y-1))) →
  (∀ i j, labC (lab G i) = labC (lab G j) → (P (labA (lab G i) + labS (lab G i) * R) ↔ P (labA (lab G j) + labS (lab G j) * R))) ∧
  (P (labA (lab G 0) + labS (lab G 0) * R) ↔ P (A + S*R)) ∧
  (P (labA (lab G i1) + labS (lab G i1) * R) ↔ P (9*(A + S*R) - 1))

/-- A passing leaf at `(d, res)` gives whole support on the class `R mod 2^d = res`. -/
theorem leaf_sound {A S i1 : ℕ} (G CS : Tr) (h0 : labC (lab G 0) = 0) (h1 : labC (lab G i1) = 1)
    (hLS : LabelsSound A S i1 G) {res d x R : ℕ} (hl : leaf G CS res d x = true) (hR : R % 2 ^ d = res) :
    Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old (A + S * R)
      (Row314PrepaidFrontier.old (A + S * R)) := by
  intro P inv below
  obtain ⟨hC, hB0, hBi1⟩ := hLS R P inv below
  unfold leaf at hl
  obtain ⟨i, hi, hp⟩ := chain_sound G CS inv hR hC _ _ _ _ hl ⟨i1, h1, hBi1⟩
  exact hB0.symm.trans ((hC 0 i (by rw [h0, hi])).trans hp)

/-- **Shard soundness.** -/
theorem shard_sound {A S i1 : ℕ} (G CS : Tr) (h0 : labC (lab G 0) = 0) (h1 : labC (lab G i1) = 1)
    {dep res : ℕ} {D : List ℕ} (hok : ok G CS dep res D = true) (hLS : LabelsSound A S i1 G) :
    ∀ R, R % 2 ^ dep = res →
      Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old (A + S * R)
        (Row314PrepaidFrontier.old (A + S * R)) := by
  intro R hR
  unfold ok at hok
  split at hok
  · rename_i h
    obtain ⟨d, r, x, hl, hr⟩ := cover_sound G CS 48 dep res D [] h R hR
    exact leaf_sound G CS h0 h1 hLS hl hr
  · simp at hok

/-- **Assembly**: an accepted root tiling plus per-root support gives whole-family support. -/
theorem assembly {A S : ℕ} (roots : List (ℕ × ℕ)) (ht : tilesOk roots = true)
    (hs : ∀ p ∈ roots, ∀ R, R % 2 ^ p.1 = p.2 →
      Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old (A + S * R)
        (Row314PrepaidFrontier.old (A + S * R))) :
    ∀ R, Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old (A + S * R)
      (Row314PrepaidFrontier.old (A + S * R)) := by
  intro R
  unfold tilesOk at ht
  split at ht
  · rename_i h
    obtain ⟨p, hp, hpR⟩ :=
      (Ray40Witness.tiles_sound 48 0 0 roots [] h).2 R (by rw [Nat.pow_zero, Nat.mod_one])
    exact hs p hp R hpR
  · simp at ht

/-- **hcert from the data**: `LabelsSound`, the two anchor facts, the root tiling and one accepted
shard per root. -/
theorem hcert_of_shards {A S i1 : ℕ} (G CS : Tr) (roots : List (ℕ × ℕ)) (h0 : labC (lab G 0) = 0)
    (h1 : labC (lab G i1) = 1) (hLS : LabelsSound A S i1 G) (ht : tilesOk roots = true)
    (hD : ∀ p ∈ roots, ∃ D, ok G CS p.1 p.2 D = true) :
    ∀ R, Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old (A + S * R)
      (Row314PrepaidFrontier.old (A + S * R)) :=
  assembly roots ht fun p hp => by
    obtain ⟨D, hok⟩ := hD p hp
    exact shard_sound G CS h0 h1 hok hLS

/-- `LabelsSound` with the helper premise stated through `Fit`. -/
def LabelsSoundFit (A S e i1 : ℕ) (G : Tr) : Prop := ∀ R (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
  (∀ y, Fit A S e R y → (P y ↔ P (9*y-1))) →
  (∀ i j, labC (lab G i) = labC (lab G j) → (P (labA (lab G i) + labS (lab G i) * R) ↔ P (labA (lab G j) + labS (lab G j) * R))) ∧
  (P (labA (lab G 0) + labS (lab G 0) * R) ↔ P (A + S*R)) ∧
  (P (labA (lab G i1) + labS (lab G i1) * R) ↔ P (9*(A + S*R) - 1))

theorem labelsSound_of_fit {A S e i1 : ℕ} {G : Tr} (hp : BuyerPrice A S e) (h : LabelsSoundFit A S e i1 G) :
    LabelsSound A S i1 G := fun R P inv below =>
  h R P inv fun y fit => by
    obtain ⟨pos, nine, lt⟩ := old_priced hp fit
    exact below y pos nine lt

/-- **Factory soundness**: price premise + `LabelsSoundFit` + anchors + root tiling + one accepted shard per
root give `∀ R, Supports old (A+S*R) (old (A+S*R))`. -/
theorem hcert_of_shards_fit {A S e i1 : ℕ} (G CS : Tr) (roots : List (ℕ × ℕ)) (hp : BuyerPrice A S e)
    (h0 : labC (lab G 0) = 0) (h1 : labC (lab G i1) = 1) (hLS : LabelsSoundFit A S e i1 G)
    (ht : tilesOk roots = true) (hD : ∀ p ∈ roots, ∃ D, ok G CS p.1 p.2 D = true) :
    ∀ R, Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old
      (A + S * R) (Row314PrepaidFrontier.old (A + S * R)) :=
  hcert_of_shards G CS roots h0 h1 (labelsSound_of_fit hp hLS) ht hD

/-! ## Edge tables: `LabelsSoundFit` from listed helpers -/

/-- Uniform depth `D` of a lookup tree (structural in the tree only). -/
def treeDep : Tr → ℕ → Bool
  | .L _, d => Nat.beq d 0
  | .N a b, d => Nat.blt 0 d && treeDep a (d - 1) && treeDep b (d - 1)

theorem get_mod : ∀ (t : Tr) (D i : ℕ), treeDep t D = true → t.get i = t.get (i % 2 ^ D)
  | .L x, D, i, h => rfl
  | .N a b, D, i, h => by
    simp only [treeDep, Bool.and_eq_true] at h
    obtain ⟨⟨h0, ha⟩, hb⟩ := h
    obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by have := Nat.blt_eq.mp h0; omega⟩
    simp only [Nat.add_sub_cancel] at ha hb
    have h1 : i % 2 ^ (d+1) % 2 = i % 2 :=
      Nat.mod_mod_of_dvd i (dvd_pow_self 2 (Nat.succ_ne_zero d))
    have h2 : i % 2 ^ (d+1) / 2 = i / 2 % 2 ^ d := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    simp only [Ray40Witness.Tr.get, h1, h2]
    rw [← get_mod a d (i / 2) ha, ← get_mod b d (i / 2) hb]

/-- Label indices wrap modulo the table size `2^(D+4)`. -/
theorem lab_mod {G : Tr} {D : ℕ} (hG : treeDep G D = true) (i : ℕ) :
    lab G i = lab G (i % 2 ^ (D + 4)) := by
  have e16 : (2:ℕ) ^ (D + 4) = 16 * 2 ^ D := by rw [pow_add]; ring
  have h1 : i % 2 ^ (D + 4) / 16 = i / 16 % 2 ^ D := by
    rw [e16, Nat.mod_mul_right_div_self]
  have h2 : i % 2 ^ (D + 4) % 16 = i % 16 :=
    Nat.mod_mod_of_dvd i ⟨2 ^ D, e16⟩
  unfold lab
  rw [h1, h2, ← get_mod G D (i / 16) hG]

theorem blt_true {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.blt_eq.mp h

/-- Record fields: kind, parent label, helper row. -/
def rK (r : ℕ) : ℕ := r % 4
def rP (r : ℕ) : ℕ := r / 4 % 65536
def rH (r : ℕ) : ℕ := r / 262144

/-- The head (first label) of the component of label `i`. -/
def hd (G CS : Tr) (i : ℕ) : ℕ := cent CS (labC (lab G i)) % 65536

/-- The pair `p` is the form of the label `x`. -/
def formEq (p : ℕ × ℕ) (x : ℕ) : Bool :=
  match p with
  | (a, s) => Nat.beq a (labA x) && Nat.beq s (labS x)

/-- Helper row `k` (`h = X k + 2^(E k) * 3^(J k) * R`) has normal form `x` and `9h-1` has normal form `y`. -/
def linkOk (X E J : ℕ → ℕ) (k x y : ℕ) : Bool :=
  Nat.blt 0 (X k) && formEq (iter (E k) 0 (X k) (3 ^ J k)) x &&
    formEq (iter (E k) 0 (9 * X k - 1) (3 ^ (J k + 2))) y

/-- One edge record `r` for label slot `i`: kind 0 copy of an earlier label, kind 1 component head,
kind 2 / 3 joined to an earlier label of the same component by helper row `rH r < n` (label `i` is `T(h)` /
`T(9h-1)`). -/
def edgeOk (G CS : Tr) (n : ℕ) (X E J : ℕ → ℕ) (i r : ℕ) : Bool :=
  cond (Nat.beq (rK r) 0) (Nat.blt (rP r) i && Nat.beq (lab G i) (lab G (rP r)))
    (cond (Nat.beq (rK r) 1) (Nat.beq (hd G CS i) i)
      (Nat.blt (rP r) i && Nat.beq (labC (lab G (rP r))) (labC (lab G i)) && Nat.blt (rH r) n &&
        cond (Nat.beq (rK r) 2) (linkOk X E J (rH r) (lab G i) (lab G (rP r)))
          (linkOk X E J (rH r) (lab G (rP r)) (lab G i))))

/-- Records for the consecutive label slots `i, i+1, ...`. -/
def edgesOk (G CS : Tr) (n : ℕ) (X E J : ℕ → ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, r :: rs => edgeOk G CS n X E J i r && edgesOk G CS n X E J (i+1) rs

theorem edgesOk_append {G CS : Tr} {n : ℕ} {X E J : ℕ → ℕ} : ∀ (a b : List ℕ) (l0 l0' : ℕ),
    l0 + a.length = l0' → edgesOk G CS n X E J l0 a = true → edgesOk G CS n X E J l0' b = true →
      edgesOk G CS n X E J l0 (a ++ b) = true
  | [], b, l0, l0', h, _, hb => by
    simp only [List.length_nil, Nat.add_zero] at h
    subst h
    simpa using hb
  | r :: a, b, l0, l0', h, ha, hb => by
    simp only [edgesOk, Bool.and_eq_true, List.cons_append] at ha ⊢
    exact ⟨ha.1, edgesOk_append a b (l0+1) l0' (by simp only [List.length_cons] at h; omega) ha.2 hb⟩

theorem edgesOk_cover {G CS : Tr} {n : ℕ} {X E J : ℕ → ℕ} : ∀ (rs : List ℕ) (l0 : ℕ),
    edgesOk G CS n X E J l0 rs = true →
      ∀ i, l0 ≤ i → i < l0 + rs.length → ∃ r, edgeOk G CS n X E J i r = true
  | [], l0, _, i, h1, h2 => by simp only [List.length_nil, Nat.add_zero] at h2; omega
  | r :: rs, l0, h, i, h1, h2 => by
    simp only [edgesOk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | hlt
    · subst e; exact ⟨r, h.1⟩
    · exact edgesOk_cover rs (l0+1) h.2 i hlt (by simp only [List.length_cons] at h2; omega)

theorem form_P {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {e a s x R : ℕ}
    (h : formEq (iter e 0 a s) x = true) :
    P (labA x + labS x * R) ↔ P (a + 2 ^ e * s * R) := by
  have hi := Ray40Witness.iter_spec e 0 a s R
  have hv : a + s * (0 % 2 ^ e + 2 ^ e * R) = a + 2 ^ e * s * R := by
    rw [Nat.zero_mod, Nat.zero_add]; ring
  rw [hv] at hi
  rw [Ray40Witness.inv_iter inv e (a + 2 ^ e * s * R), hi]
  unfold formEq at h
  generalize iter e 0 a s = q at h ⊢
  obtain ⟨b, t⟩ := q
  simp only [Bool.and_eq_true] at h
  rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]

theorem link_P {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {X E J : ℕ → ℕ} {k x y R : ℕ}
    (h : linkOk X E J k x y = true)
    (hl : P (X k + 2 ^ E k * 3 ^ J k * R) ↔ P (9 * (X k + 2 ^ E k * 3 ^ J k * R) - 1)) :
    P (labA x + labS x * R) ↔ P (labA y + labS y * R) := by
  unfold linkOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hX, hx⟩, hy⟩ := h
  have hX' : 0 < X k := blt_true hX
  rw [form_P inv hx, form_P inv hy]
  have e9 : 9 * X k - 1 + 2 ^ E k * 3 ^ (J k + 2) * R = 9 * (X k + 2 ^ E k * 3 ^ J k * R) - 1 := by
    have : 2 ^ E k * 3 ^ (J k + 2) * R = 9 * (2 ^ E k * 3 ^ J k * R) := by ring
    rw [this]
    generalize 2 ^ E k * 3 ^ J k * R = z
    omega
  rw [e9]
  exact hl

/-- Every label slot below `N` is `P`-equivalent to the head of its component. -/
theorem edges_equiv {G CS : Tr} {n N R : ℕ} {X E J : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hl : ∀ k, k < n → (P (X k + 2 ^ E k * 3 ^ J k * R) ↔ P (9 * (X k + 2 ^ E k * 3 ^ J k * R) - 1)))
    (hall : ∀ i, i < N → ∃ r, edgeOk G CS n X E J i r = true) :
    ∀ i, i < N → (P (labA (lab G i) + labS (lab G i) * R) ↔
      P (labA (lab G (hd G CS i)) + labS (lab G (hd G CS i)) * R)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    obtain ⟨r, hr⟩ := hall i hi
    unfold edgeOk at hr
    cases h0 : Nat.beq (rK r) 0
    · rw [h0, Bool.cond_false] at hr
      cases h1 : Nat.beq (rK r) 1
      · rw [h1, Bool.cond_false] at hr
        simp only [Bool.and_eq_true] at hr
        obtain ⟨⟨⟨hp, hc⟩, hk⟩, hlink⟩ := hr
        have hp' : rP r < i := blt_true hp
        have hc' := Nat.eq_of_beq_eq_true hc
        have hk' : rH r < n := blt_true hk
        have hhd : hd G CS (rP r) = hd G CS i := by unfold hd; rw [hc']
        have ihp := ih (rP r) hp' (by omega)
        rw [hhd] at ihp
        cases h2 : Nat.beq (rK r) 2
        · rw [h2, Bool.cond_false] at hlink
          exact (link_P inv hlink (hl _ hk')).symm.trans ihp
        · rw [h2, Bool.cond_true] at hlink
          exact (link_P inv hlink (hl _ hk')).trans ihp
      · rw [h1, Bool.cond_true] at hr
        rw [Nat.eq_of_beq_eq_true hr]
    · rw [h0, Bool.cond_true] at hr
      simp only [Bool.and_eq_true] at hr
      obtain ⟨hp, he⟩ := hr
      have hp' : rP r < i := blt_true hp
      have he' := Nat.eq_of_beq_eq_true he
      have hhd : hd G CS i = hd G CS (rP r) := by unfold hd; rw [he']
      rw [hhd, he']
      exact ih (rP r) hp' (by omega)

/-- **Edge-table bridge.** A kernel-checked edge table over all `2^(D+4)` label slots, the two anchor normal
forms (`S = 2^v * s`) and `Fit` for the `n` listed helpers give `LabelsSoundFit`. -/
theorem labelsSoundFit_of_edges {A S s v e i1 D n : ℕ} {G CS : Tr} {X E J : ℕ → ℕ} {Es : List ℕ}
    (hS : S = 2 ^ v * s) (hA : 0 < A) (hG : treeDep G D = true)
    (hE : edgesOk G CS n X E J 0 Es = true) (hlen : Es.length = 2 ^ (D + 4))
    (h0 : formEq (iter v 0 A s) (lab G 0) = true)
    (h1 : formEq (iter v 0 (9 * A - 1) (9 * s)) (lab G i1) = true)
    (hH : ∀ k, k < n → ∀ R, Fit A S e R (X k + 2 ^ E k * 3 ^ J k * R)) :
    LabelsSoundFit A S e i1 G := by
  intro R P inv hF
  have hl : ∀ k, k < n → (P (X k + 2 ^ E k * 3 ^ J k * R) ↔ P (9 * (X k + 2 ^ E k * 3 ^ J k * R) - 1)) :=
    fun k hk => hF _ (hH k hk R)
  have hall : ∀ i, i < 2 ^ (D + 4) → ∃ r, edgeOk G CS n X E J i r = true := fun i hi =>
    edgesOk_cover Es 0 hE i (Nat.zero_le _) (by rw [hlen]; omega)
  have heq := edges_equiv inv hl hall
  have hpos : 0 < 2 ^ (D + 4) := pow_pos (by norm_num) _
  refine ⟨fun i j hij => ?_, ?_, ?_⟩
  · rw [lab_mod hG i, lab_mod hG j] at hij ⊢
    have hi := heq (i % 2 ^ (D + 4)) (Nat.mod_lt _ hpos)
    have hj := heq (j % 2 ^ (D + 4)) (Nat.mod_lt _ hpos)
    have hh : hd G CS (i % 2 ^ (D + 4)) = hd G CS (j % 2 ^ (D + 4)) := by unfold hd; rw [hij]
    rw [hh] at hi
    exact hi.trans hj.symm
  · rw [form_P inv h0, hS]
  · rw [form_P inv h1, hS]
    have : 9 * A - 1 + 2 ^ v * (9 * s) * R = 9 * (A + 2 ^ v * s * R) - 1 := by
      have : 2 ^ v * (9 * s) * R = 9 * (2 ^ v * s * R) := by ring
      rw [this]
      generalize 2 ^ v * s * R = z
      omega
    rw [this]

/-- **Factory soundness from an edge table**: price premise, `Fit` for the listed helpers, the edge table, the
anchors, the root tiling and one accepted shard per root give whole-family support. -/
theorem supports_of_edges {A S s v e i1 D n : ℕ} (G CS : Tr) {X E J : ℕ → ℕ} {Es : List ℕ}
    (roots : List (ℕ × ℕ)) (hp : BuyerPrice A S e)
    (hS : S = 2 ^ v * s) (hA : 0 < A) (hG : treeDep G D = true)
    (hE : edgesOk G CS n X E J 0 Es = true) (hlen : Es.length = 2 ^ (D + 4))
    (h0 : formEq (iter v 0 A s) (lab G 0) = true)
    (h1 : formEq (iter v 0 (9 * A - 1) (9 * s)) (lab G i1) = true)
    (hH : ∀ k, k < n → ∀ R, Fit A S e R (X k + 2 ^ E k * 3 ^ J k * R))
    (hc0 : labC (lab G 0) = 0) (hc1 : labC (lab G i1) = 1)
    (ht : tilesOk roots = true) (hD : ∀ p ∈ roots, ∃ D, ok G CS p.1 p.2 D = true) :
    ∀ R, Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old
      (A + S * R) (Row314PrepaidFrontier.old (A + S * R)) :=
  hcert_of_shards_fit G CS roots hp hc0 hc1
    (labelsSoundFit_of_edges hS hA hG hE hlen h0 h1 hH) ht hD


/-! ## Pointwise version: the buyer price at one `R` only (it holds where `Shield (A + S*R)`) -/

theorem old_priced_at {A S e R c : ℕ}
    (hp : Row314PrepaidFrontier.old (A+S*R) = Row314CostedPointed.K*(2^e*(A+S*R))) (fit : Fit A S e R c) :
    0<c ∧ c%9=1 ∧ Row314PrepaidFrontier.old c<Row314PrepaidFrontier.old (A+S*R) := by
  have hp' : BuyerPrice (A+S*R) 0 e := fun t => by simpa using hp
  obtain ⟨a, b, c', d⟩ := fit
  have h := old_priced hp' (t := 0) (c := c) ⟨a, b, c', by simpa using d⟩
  simpa using h

/-- **Support at one point** from the price at that point, `LabelsSoundFit`, anchors, tiling and shards. -/
theorem supports_at {A S e i1 : ℕ} (G CS : Tr) (roots : List (ℕ × ℕ)) (R : ℕ)
    (hp : Row314PrepaidFrontier.old (A+S*R) = Row314CostedPointed.K*(2^e*(A+S*R)))
    (h0 : labC (lab G 0) = 0) (h1 : labC (lab G i1) = 1) (hLS : LabelsSoundFit A S e i1 G)
    (ht : tilesOk roots = true) (hD : ∀ p ∈ roots, ∃ D, ok G CS p.1 p.2 D = true) :
    Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old (A + S * R)
      (Row314PrepaidFrontier.old (A + S * R)) := by
  intro P inv below
  obtain ⟨hC, hB0, hBi1⟩ := hLS R P inv fun y fit => by
    obtain ⟨pos, nine, lt⟩ := old_priced_at hp fit
    exact below y pos nine lt
  unfold tilesOk at ht
  split at ht
  · rename_i h
    obtain ⟨p, hp', hpR⟩ :=
      (Ray40Witness.tiles_sound 48 0 0 roots [] h).2 R (by rw [Nat.pow_zero, Nat.mod_one])
    obtain ⟨D, hok⟩ := hD p hp'
    unfold ok at hok
    split at hok
    · rename_i h2
      obtain ⟨d, r, x, hl, hr⟩ := cover_sound G CS 48 p.1 p.2 D [] h2 R hpR
      unfold leaf at hl
      obtain ⟨i, hi, hpi⟩ := chain_sound G CS inv hr hC _ _ _ _ hl ⟨i1, h1, hBi1⟩
      exact hB0.symm.trans ((hC 0 i (by rw [h0, hi])).trans hpi)
    · simp at hok
  · simp at ht

end CollatzConjecture.WideWitness
