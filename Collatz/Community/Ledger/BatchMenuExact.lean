import Collatz.Community.Ledger.BatchSparseMenu
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Fin

/-! # The Batch sparse-menu helper bound is exact

`BatchSparseMenu.count` bounds the number of distinct cheap helpers `c = 1 + 9 i` at a caller
`b` by `B(N) = small N K + (countShield N - countShield ((N-1)/K + 1))`, `N = W b`, whenever
every cheap helper lies in the menu `A ∪ D` with
`A = {c : K c < N}` and `D = {c : c ≡ 82 (mod 576), c ≢ 65170 (mod 147456), c < N}`.

* `card_exact`: if the cheap helpers are exactly the menu, the bound is an equality,
  `Fintype.card (Idx W b) = B(N) = |A ∪ D|`.
* `wStar`, `wStar_floor`, `wStar_split`, `wStar_exact`: for every `N` and `K > 0`, an explicit price
  satisfies the floor `c ≤ W c` and the cheap split used by `BatchDistinctPrice.cheap_split` and
  attains `B(N)`. So `B(N)` cannot be improved from those two facts alone; a sharper bound must
  use more information about the actual `Discounted` set or fees.

Part lean-36e4f4cd34f3 (from n-205a2417a1).
-/

namespace CollatzConjecture.BatchMenuExact
open BatchDistinctHelpers BatchHelperCounts BatchSparseMenu

def Menu (N K c : ℕ) : Prop := (c%576=82 ∧ c%147456≠65170 ∧ c<N) ∨ K*c<N

/-- Indices `j` in `[s, f)` avoiding the excluded residue `113 (mod 256)`. -/
theorem count_ico (s : ℕ) : ∀ f, s ≤ f →
    ((Finset.Ico s f).filter (fun j => j%256≠113)).card = compress f - compress s := by
  intro f
  induction f with
  | zero =>
    intro h
    have : s = 0 := by omega
    subst this
    simp
  | succ f ih =>
    intro h
    rcases Nat.eq_or_lt_of_le h with e | lt
    · subst e
      simp
    have le : s ≤ f := by omega
    have m := mono le
    rw [Nat.Ico_succ_right_eq_insert_Ico le, Finset.filter_insert]
    have nm : f ∉ (Finset.Ico s f).filter (fun j => j%256≠113) := by simp
    by_cases r : f%256≠113
    · rw [if_pos r, Finset.card_insert_of_notMem nm, ih le]
      have : compress (f+1) = compress f + 1 := by unfold compress; omega
      omega
    · rw [if_neg r, ih le]
      have : compress (f+1) = compress f := by unfold compress; omega
      omega

/-- The excluded-residue indices of `D`, written as helper indices `i = 9 + 64 j`. -/
theorem mem_D (st fi i : ℕ) :
    i ∈ ((Finset.Ico st fi).filter (fun j => j%256≠113)).image (fun j => 9+64*j) ↔
      i%64=9 ∧ st ≤ i/64 ∧ i/64 < fi ∧ (i/64)%256≠113 := by
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨j, ⟨⟨a, b⟩, c⟩, rfl⟩
    omega
  · rintro ⟨a, b, c, d⟩
    exact ⟨i/64, ⟨⟨b, c⟩, d⟩, by omega⟩

theorem card_D (st fi : ℕ) (h : st ≤ fi) :
    (((Finset.Ico st fi).filter (fun j => j%256≠113)).image (fun j => 9+64*j)).card =
      compress fi - compress st := by
  rw [Finset.card_image_of_injective _ (fun a b e => by omega), count_ico st fi h]

theorem card_exact {W : ℕ → ℕ} {K b N : ℕ} (kp : 0<K) (hN' : W b = N)
    (menu : ∀ c, c%9=1 → (W c<N ↔ Menu N K c)) :
    Fintype.card (Idx W b) = small N K + (countShield N - countShield ((N-1)/K+1)) := by
  classical
  obtain ⟨q, hq⟩ : ∃ q, q = (N-1)/K := ⟨_, rfl⟩
  have qle : q ≤ N-1 := hq ▸ Nat.div_le_self _ _
  have hq0 : N = 0 → q = 0 := by intro h; rw [hq, h]; simp
  have hA : ∀ c, 0<c → (K*c<N ↔ c ≤ q) := by
    intro c cp
    have kc := Nat.mul_pos kp cp
    rw [hq, Nat.le_div_iff_mul_le kp, Nat.mul_comm c K]
    constructor <;> intro h <;> omega
  have stfi : shield (q+1) ≤ shield N := by
    show (q+1+493)/576 ≤ (N+493)/576
    by_cases z : N = 0
    · have := hq0 z; subst z; omega
    · omega
  have hlo : small N K = (q+8)/9 := by rw [hq]; rfl
  have hlim : limit W b = (N+7)/9 := by unfold limit; rw [hN']
  let D := ((Finset.Ico (shield (q+1)) (shield N)).filter (fun j => j%256≠113)).image
    (fun j => 9+64*j)
  have hcard : Fintype.card (Idx W b) =
      ((Finset.Iio (limit W b)).filter (fun i => W (1+9*i)<W b)).card := by
    rw [Fintype.card_subtype, ← Fin.map_valEmbedding_univ, Finset.filter_map, Finset.card_map]
    rfl
  have hset : (Finset.Iio (limit W b)).filter (fun i => W (1+9*i)<W b) =
      Finset.range (small N K) ∪ D := by
    ext i
    rw [Finset.mem_union, mem_D, Finset.mem_range, Finset.mem_filter, Finset.mem_Iio, hlim, hlo,
      hN', menu (1+9*i) (by omega)]
    unfold Menu
    rw [hA (1+9*i) (by omega)]
    show _ ↔ _ ∨ (_ ∧ (q+1+493)/576 ≤ i/64 ∧ i/64 < (N+493)/576 ∧ _)
    constructor <;> intro h <;> omega
  have disj : Disjoint (Finset.range (small N K)) D := by
    rw [Finset.disjoint_left]
    intro i hi hd
    rw [Finset.mem_range, hlo] at hi
    have hd' := (mem_D _ _ i).mp hd
    have : (q+1+493)/576 ≤ i/64 := hd'.2.1
    omega
  rw [hcard, hset, Finset.card_union_of_disjoint disj, Finset.card_range, card_D _ _ stfi, ← hq]
  rfl

/-- An explicit price meeting the floor and the cheap split, with exactly the menu cheap. -/
def wStar (N K c : ℕ) : ℕ :=
  if c = 0 then N else if (c%576=82 ∧ c%147456≠65170 ∧ c<N) ∨ K*c<N then c else N+c

theorem wStar_zero (N K : ℕ) : wStar N K 0 = N := by simp [wStar]

theorem wStar_floor (N K c : ℕ) : c ≤ wStar N K c := by
  unfold wStar; split_ifs <;> omega

theorem wStar_cheap {N K c : ℕ} (kp : 0<K) (cp : 0<c) :
    wStar N K c < N ↔ Menu N K c := by
  have kc : c ≤ K*c := Nat.le_mul_of_pos_left c kp
  unfold wStar Menu
  rw [if_neg (by omega)]
  split_ifs with h
  · constructor
    · intro _; exact h
    · rintro (⟨_, _, l⟩ | l) <;> omega
  · constructor
    · intro l; omega
    · intro m; exact absurd m h

theorem wStar_split {N K : ℕ} (kp : 0<K) (c : ℕ) (lt : wStar N K c < wStar N K 0) :
    (c%576=82 ∧ c%147456≠65170 ∧ c<wStar N K 0) ∨ K*c<wStar N K 0 := by
  rw [wStar_zero] at lt ⊢
  by_cases cp : 0<c
  · exact (wStar_cheap kp cp).mp lt
  · have : c = 0 := by omega
    subst this
    rw [wStar_zero] at lt
    omega

/-- The menu bound is attained for every `N` and `K > 0`. -/
theorem wStar_exact (N K : ℕ) (kp : 0<K) :
    Fintype.card (Idx (wStar N K) 0) = small N K + (countShield N - countShield ((N-1)/K+1)) := by
  exact card_exact (W := wStar N K) (b := 0) kp (wStar_zero N K) (fun c cu =>
    wStar_cheap kp (by omega))

#print axioms count_ico
#print axioms card_exact
#print axioms wStar_split
#print axioms wStar_exact
end CollatzConjecture.BatchMenuExact
