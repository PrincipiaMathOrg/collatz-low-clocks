import Mathlib

/-! A ternary sub-bank with h=23 and a=1. The seven offsets separate
already at relative depth 35 in the common transformed coordinate. -/
namespace CollatzConjecture.BankTernarySeparation
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

def q : Fin 7 → ℕ := ![0,1,2,2,3,4,5]
def odds : Fin 7 → ℕ := ![15,15,15,14,14,14,14]
def scale (i : Fin 7) := 3^(q i)*2^(5-q i)
def M : ℕ := 3^35
def base (i : Fin 7) := scale i * (8*2^23+3^(odds i)*936511649)
def key (i : Fin 7) (a : ℕ) := (base i + scale i * 8 * a) % M
def lo (i : Fin 7) := base i % M
def hi (i : Fin 7) := lo i + scale i * 8 * 4000000000

theorem boxes :
    (∀ i, 0 < scale i ∧ hi i < M ∧ 35 ≤ q i + odds i + 20) ∧
    (∀ i j, i ≠ j → hi i < lo j ∨ hi j < lo i) := by
  decide +kernel

theorem inside (i : Fin 7) (a : ℕ) (ha : a ≤ 4000000000) :
    key i a = lo i + scale i * 8 * a ∧ lo i ≤ key i a ∧ key i a ≤ hi i := by
  have top : lo i + scale i * 8 * a ≤ hi i :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ ha) _
  have small := top.trans_lt (boxes.1 i).2.1
  have eq : key i a = lo i + scale i * 8 * a := by
    unfold key lo
    unfold lo at small
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt small]
  exact ⟨eq,by rw [eq]; omega,eq.le.trans top⟩

theorem separate (i j : Fin 7) (a b : ℕ)
    (ha : a ≤ 4000000000) (hb : b ≤ 4000000000)
    (e : key i a = key j b) : i = j ∧ a = b := by
  obtain ⟨ea,la,ua⟩ := inside i a ha
  obtain ⟨eb,lb,ub⟩ := inside j b hb
  have h : i = j := by
    by_contra ne
    rcases boxes.2 i j ne with h|h <;> omega
  subst j
  rw [ea,eb] at e
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (boxes.1 i).1 (by decide)) (Nat.add_left_cancel e)⟩

structure Wallet where
  clocks : ℕ
  trits : ℕ
  initial : ℕ
  gap : ℕ
  start : ℕ
  floor : ℕ

def wallets : List Wallet := [
  ⟨42,19,30,3,69,2749000⟩, ⟨46,20,34,3,71,305400⟩, ⟨51,24,32,2,72,171000⟩,
  ⟨49,21,36,3,73,33930⟩, ⟨50,23,33,2,70,1539000⟩]

def trie (f : Wallet) : ℚ :=
  (1473 + 3977 / (3:ℚ)^(f.gap-1)) * (1+1/3+1/9) / 3^f.start

def check (f : Wallet) : Bool :=
  (List.range 3).all (fun t =>
    let k := f.initial + t
    let l := f.initial + f.gap + t
    decide (2^(f.clocks+k+37) ≤ 3^(f.trits+k+20) ∧
      2^(f.clocks+l+37) ≤ 3^(f.trits+l+19))) &&
    decide ((f.floor:ℚ)/10^36 ≤ trie f ∧ trie f < 4/10^30 ∧
      1-4/10^30 < 1-trie f)

theorem tables : wallets.all check = true ∧ 3*(1473+3977) = 16350 ∧
    1930+3^5*7892904754 = 2048*936511649 := by
  decide +kernel
#print axioms separate
#print axioms tables
end CollatzConjecture.BankTernarySeparation
