import Mathlib.Tactic

/-! Generic merge-aware prefix-trie certificate for Row314BelowCapFive (part lean-cd3fdfa8f432). -/

namespace CollatzConjecture.Row314BelowCapFive

/-- Certified pairs of distinct primitive occurrences whose terminal sets agree below
every common target: `(node, constant, slope, node', constant', slope')`. -/
def mergeKeys : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (21, 747154, 884736, 42, 157330, 9437184),
  (22, 157330, 884736, 42, 157330, 9437184),
  (23, 452242, 884736, 42, 157330, 9437184),
  (27, 1042066, 1990656, 102, 378514, 1327104),
  (33, 1115794, 5308416, 3414, 1115794, 2654208),
  (45, 286354, 3981312, 2011, 286354, 1327104),
  (60, 2737810, 3981312, 100, 83602, 1327104),
  (64, 4654738, 5308416, 2121, 2000530, 2654208),
  (71, 83602, 3981312, 100, 83602, 1327104),
  (75, 6283666, 56623104, 1957, 6283666, 18874368),
  (79, 44032402, 56623104, 1957, 6283666, 18874368),
  (79, 44032402, 56623104, 2124, 15720850, 28311552),
  (83, 11647378, 37748736, 1995, 11647378, 37748736),
  (107, 1263250, 1327104, 130, 1263250, 1990656),
  (107, 1263250, 1327104, 134, 1926802, 1990656),
  (147, 968338, 2654208, 2077, 2295442, 3981312),
  (151, 20412946, 37748736, 3207, 20797714, 136048896),
  (177, 1641460114, 2415919104, 2059, 1641460114, 2415919104),
  (218, 53764498, 452984832, 1954, 53764498, 150994944),
  (234, 9232786, 11943936, 4687, 15333675922, 22039921152),
  (257, 849879442, 1811939328, 4335, 849879442, 1207959552),
  (262, 53469586, 84934656, 1957, 6283666, 18874368),
  (798, 91808146, 107495424, 1789, 20144530, 35831808),
  (1955, 470674, 884736, 1960, 470674, 1327104),
  (1957, 6283666, 18874368, 2124, 15720850, 28311552),
  (1959, 249490, 1327104, 1987, 28306, 221184),
  (1960, 2118034, 5971968, 1987, 127378, 995328),
  (3384, 11149714, 11943936, 3408, 2191762, 4478976),
  (3492, 571445650, 2415919104, 3844, 2987364754, 4831838208)]

structure Item where
  idx : ℕ
  color : ℕ
  node : ℕ
  constant : ℕ
  slope : ℕ

def merged (x y : Item) : Bool :=
  mergeKeys.contains (x.node, x.constant, x.slope, y.node, y.constant, y.slope) ||
  mergeKeys.contains (y.node, y.constant, y.slope, x.node, x.constant, x.slope)

def sepB (x y : Item) : Bool :=
  x.constant % Nat.gcd x.slope y.slope != y.constant % Nat.gcd x.slope y.slope

/-- Same position, different colors, disjoint progressions, or a certified merge. -/
def okPair (x y : Item) : Bool :=
  x.idx == y.idx || x.color != y.color || sepB x y || merged x y

def naive (L : List Item) : Bool :=
  L.all fun x => L.all fun y => okPair x y

def stops (p : ℕ) (L : List Item) : List Item := L.filter fun x => x.slope % (2*p) != 0

def zeros (p : ℕ) (L : List Item) : List Item :=
  L.filter fun x => x.slope % (2*p) == 0 && x.constant / p % 2 == 0

def ones (p : ℕ) (L : List Item) : List Item :=
  L.filter fun x => x.slope % (2*p) == 0 && x.constant / p % 2 != 0

def trie : ℕ → ℕ → List Item → Bool
  | _, _, [] => true
  | _, _, [_] => true
  | 0, _, L => naive L
  | f+1, p, L =>
    ((stops p L).all fun x => L.all fun y => okPair x y) &&
    trie f (2*p) (zeros p L) && trie f (2*p) (ones p L)

theorem merged_symm (x y : Item) : merged x y = merged y x := by
  unfold merged; exact Bool.or_comm _ _

theorem okPair_symm (x y : Item) : okPair x y = okPair y x := by
  unfold okPair
  rw [merged_symm x y]
  unfold sepB
  rw [Nat.gcd_comm y.slope x.slope]
  generalize Nat.gcd x.slope y.slope = g
  have e1 : (x.idx == y.idx) = (y.idx == x.idx) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact eq_comm
  have e2 (a b : ℕ) : (a != b) = (b != a) := by
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; exact not_congr eq_comm
  rw [e1, e2 x.color, e2 (x.constant % g)]

private theorem mod_split (a p : ℕ) : a % (2*p) = a % p + p * (a / p % 2) := by
  rw [Nat.mul_comm 2 p]; exact Nat.mod_mul

private theorem digit_cases (a p : ℕ) : a / p % 2 = 0 ∨ a / p % 2 = 1 := by omega

def Inv (p : ℕ) (L : List Item) : Prop :=
  0 < p ∧ (∀ x ∈ L, p ∣ x.slope) ∧ ∀ x ∈ L, ∀ y ∈ L, x.constant % p = y.constant % p

private theorem inv_child {p : ℕ} {L L' : List Item} (inv : Inv p L) (q : ℕ)
    (sub : ∀ x ∈ L', x ∈ L ∧ x.slope % (2*p) = 0 ∧ x.constant / p % 2 = q) : Inv (2*p) L' := by
  obtain ⟨hp, hd, ha⟩ := inv
  refine ⟨by omega, fun x hx => Nat.dvd_of_mod_eq_zero (sub x hx).2.1, ?_⟩
  intro x hx y hy
  obtain ⟨xL, _, xq⟩ := sub x hx
  obtain ⟨yL, _, yq⟩ := sub y hy
  rw [mod_split, mod_split y.constant p, ha x xL y yL, xq, yq]

private theorem sep_of_digit {x y : Item} {p : ℕ} (hp : 0 < p)
    (hx : 2*p ∣ x.slope) (hy : 2*p ∣ y.slope) (agree : x.constant % p = y.constant % p)
    (digit : x.constant / p % 2 ≠ y.constant / p % 2) : sepB x y = true := by
  unfold sepB
  rw [bne_iff_ne]
  intro h
  have dvd : 2*p ∣ Nat.gcd x.slope y.slope := Nat.dvd_gcd hx hy
  have h2 : x.constant % (2*p) = y.constant % (2*p) := by
    rw [← Nat.mod_mod_of_dvd x.constant dvd, ← Nat.mod_mod_of_dvd y.constant dvd, h]
  rw [mod_split, mod_split y.constant p, agree] at h2
  apply digit
  rcases digit_cases x.constant p with h0 | h0 <;> rcases digit_cases y.constant p with h1 | h1 <;>
    rw [h0, h1] at h2 ⊢ <;> omega

private theorem step_sound {f p : ℕ} {L : List Item}
    (ih : ∀ p L, trie f p L = true → Inv p L → ∀ x ∈ L, ∀ y ∈ L, okPair x y = true)
    (stop : ∀ x ∈ stops p L, ∀ y ∈ L, okPair x y = true)
    (left : trie f (2*p) (zeros p L) = true) (right : trie f (2*p) (ones p L) = true)
    (inv : Inv p L) : ∀ x ∈ L, ∀ y ∈ L, okPair x y = true := by
  intro x hx y hy
  by_cases sx : x.slope % (2*p) = 0
  · by_cases sy : y.slope % (2*p) = 0
    · have L0 : Inv (2*p) (zeros p L) := inv_child inv 0 (by
        intro w hw
        simp only [zeros, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hw
        exact ⟨hw.1, hw.2.1, hw.2.2⟩)
      have L1 : Inv (2*p) (ones p L) := inv_child inv 1 (by
        intro w hw
        simp only [ones, List.mem_filter, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hw
        exact ⟨hw.1, hw.2.1, by omega⟩)
      rcases digit_cases x.constant p with dx | dx <;> rcases digit_cases y.constant p with dy | dy
      · apply ih _ _ left L0
        · simp only [zeros, List.mem_filter, Bool.and_eq_true, beq_iff_eq]; exact ⟨hx, sx, dx⟩
        · simp only [zeros, List.mem_filter, Bool.and_eq_true, beq_iff_eq]; exact ⟨hy, sy, dy⟩
      · unfold okPair
        rw [sep_of_digit inv.1 (Nat.dvd_of_mod_eq_zero sx) (Nat.dvd_of_mod_eq_zero sy)
          (inv.2.2 x hx y hy) (by omega)]
        simp
      · unfold okPair
        rw [sep_of_digit inv.1 (Nat.dvd_of_mod_eq_zero sx) (Nat.dvd_of_mod_eq_zero sy)
          (inv.2.2 x hx y hy) (by omega)]
        simp
      · apply ih _ _ right L1
        · simp only [ones, List.mem_filter, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
          exact ⟨hx, sx, by omega⟩
        · simp only [ones, List.mem_filter, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
          exact ⟨hy, sy, by omega⟩
    · rw [okPair_symm]
      exact stop y (by simp only [stops, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨hy, sy⟩) x hx
  · exact stop x (by simp only [stops, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨hx, sx⟩) y hy

theorem trie_sound : ∀ (f p : ℕ) (L : List Item), trie f p L = true → Inv p L →
    ∀ x ∈ L, ∀ y ∈ L, okPair x y = true := by
  intro f
  induction f with
  | zero =>
    intro p L h _ x hx y hy
    match L, h, hx, hy with
    | [z], _, hx, hy =>
      simp only [List.mem_singleton] at hx hy
      subst hx hy; simp [okPair]
    | a :: b :: rest, h, hx, hy =>
      simp only [trie, naive, List.all_eq_true] at h
      exact h x hx y hy
  | succ f ih =>
    intro p L h inv x hx y hy
    match L, h, hx, hy, inv with
    | [z], _, hx, hy, _ =>
      simp only [List.mem_singleton] at hx hy
      subst hx hy; simp [okPair]
    | a :: b :: rest, h, hx, hy, inv =>
      simp only [trie, Bool.and_eq_true, List.all_eq_true] at h
      exact step_sound ih h.1.1 h.1.2 h.2 inv x hx y hy

#print axioms trie_sound

end CollatzConjecture.Row314BelowCapFive
