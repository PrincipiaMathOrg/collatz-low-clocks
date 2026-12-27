import Collatz.Community.Ledger.OneFamilyChainEndToEnd
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.OneFamilyFixedBuyerBoundary

open TriplingOneFamilySparseRequests (Q)
open OneFamilyChainEndToEnd (V)
open Row314AffineWordReplay (run sound)

def source (t : ℕ) := 12799 + 6912*t
def buyer (u : ℕ) := 154 + 144*u
def face (k n : ℕ) := (210250 - 144*k) + 73728*n
def Rooted (P : ℕ → Prop) (m : ℕ) := ∀ y, 0 < y → y < m → (P y ↔ P 1)

def knownOffsets : List ℕ := [60,106,124,132,140,156,188,252,316,318,380,388,444,508]

private theorem iterate_label {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    ∀ i x : ℕ, P x ↔ P (shortcutStep^[i] x)
  | 0, _ => Iff.rfl
  | i+1, x => (inv x).trans (iterate_label inv i (shortcutStep x))

private theorem arm {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (n a s y d j z e : ℕ) (rooted : Rooted P (19711+6912*n))
    (leftWord : run 13 a s = some (z,e)) (rightWord : run j y d = some (z,e))
    (start : 0 < y ∧ y < 19711) (slope : d ≤ 6912) : P (a+s*n) ↔ P 1 := by
  have h := iterate_label inv 13 (a+s*n)
  have g := iterate_label inv j (y+d*n)
  rw [sound 13 _ _ _ _ leftWord n] at h
  rw [sound j _ _ _ _ rightWord n] at g
  have dn := Nat.mul_le_mul_right n slope
  exact (h.trans g.symm).trans (rooted _ (by omega) (by omega))

private theorem pair {P : ℕ → Prop} {k n : ℕ} (hk : k < 512)
    (lower : P ((210250-144*k) + 73728*n) ↔ P 1)
    (upper : P ((9*(210250-144*k)-1) + 663552*n) ↔ P 1) : Q P (face k n) := by
  have same : 9*(face k n)-1 = (9*(210250-144*k)-1) + 663552*n := by
    unfold face
    omega
  change P (face k n) ↔ P (9*(face k n)-1)
  rw [same]
  exact lower.trans upper.symm

/-- Both physical arms meet positive representatives strictly below the first
source on this face. The same comparisons work at every natural lift. -/
theorem fourteen {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {k n : ℕ} (hk : k ∈ knownOffsets) (rooted : Rooted P (19711+6912*n)) :
    Q P (face k n) := by
  simp only [knownOffsets, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply pair (by decide)
    · exact arm inv n 201610 73728 295 108 2 665 243 rooted
        (by decide) (by decide) (by decide) (by decide)
    · exact arm inv n 1814489 663552 14175 5184 6 53824 19683 rooted
        (by decide) (by decide) (by decide) (by decide)
  · apply pair (by decide)
    · exact arm inv n 194986 73728 507 192 6 643 243 rooted
        (by decide) (by decide) (by decide) (by decide)
    · exact arm inv n 1754873 663552 15423 5832 3 52055 19683 rooted
        (by decide) (by decide) (by decide) (by decide)
  · apply pair (by decide)
    · exact arm inv n 192394 73728 667 256 8 1903 729 rooted
        (by decide) (by decide) (by decide) (by decide)
    · exact arm inv n 1731545 663552 2671 1024 10 5707 2187 rooted
        (by decide) (by decide) (by decide) (by decide)
  · apply pair (by decide)
    · exact arm inv n 191242 73728 13447 5184 6 17020 6561 rooted
        (by decide) (by decide) (by decide) (by decide)
    · exact arm inv n 1721177 663552 15127 5832 3 51056 19683 rooted
        (by decide) (by decide) (by decide) (by decide)
  · apply pair (by decide)
    · exact arm inv n 190090 73728 4455 1728 6 16919 6561 rooted
        (by decide) (by decide) (by decide) (by decide)
    · exact arm inv n 1710809 663552 11277 4374 1 16916 6561 rooted
        (by decide) (by decide) (by decide) (by decide)
  · apply pair (by decide)
    · exact arm inv n 187786 73728 619 243 0 619 243 rooted
        (by decide) (by decide) (by decide) (by decide)
    · exact arm inv n 1690073 663552 16711 6561 0 16711 6561 rooted
        (by decide) (by decide) (by decide) (by decide)
  · apply pair (by decide)
    · exact arm inv n 183178 73728 604 243 0 604 243 rooted
        (by decide) (by decide) (by decide) (by decide)
    · exact arm inv n 1648601 663552 2543 1024 10 16301 6561 rooted
        (by decide) (by decide) (by decide) (by decide)
  · apply pair (by decide)
    · exact arm inv n 173962 73728 603 256 8 1721 729 rooted
        (by decide) (by decide) (by decide) (by decide)
    · exact arm inv n 1565657 663552 12231 5184 6 15481 6561 rooted
        (by decide) (by decide) (by decide) (by decide)
  · apply pair (by decide)
    · exact arm inv n 164746 73728 181 81 0 181 81 rooted
        (by decide) (by decide) (by decide) (by decide)
    · exact arm inv n 1482713 663552 11583 5184 6 131948 59049 rooted
        (by decide) (by decide) (by decide) (by decide)
  · apply pair (by decide)
    · exact arm inv n 164458 73728 1927 864 5 4880 2187 rooted
        (by decide) (by decide) (by decide) (by decide)
    · exact arm inv n 1480121 663552 14635 6561 0 14635 6561 rooted
        (by decide) (by decide) (by decide) (by decide)
  · apply pair (by decide)
    · exact arm inv n 155530 73728 539 256 8 4616 2187 rooted
        (by decide) (by decide) (by decide) (by decide)
    · exact arm inv n 1399769 663552 2159 1024 10 13841 6561 rooted
        (by decide) (by decide) (by decide) (by decide)
  · apply pair (by decide)
    · exact arm inv n 154378 73728 10855 5184 6 41219 19683 rooted
        (by decide) (by decide) (by decide) (by decide)
    · exact arm inv n 1389401 663552 12211 5832 3 13738 6561 rooted
        (by decide) (by decide) (by decide) (by decide)
  · apply pair (by decide)
    · exact arm inv n 146314 73728 507 256 8 1448 729 rooted
        (by decide) (by decide) (by decide) (by decide)
    · exact arm inv n 1316825 663552 10287 5184 6 39062 19683 rooted
        (by decide) (by decide) (by decide) (by decide)
  · apply pair (by decide)
    · exact arm inv n 137098 73728 267 144 4 452 243 rooted
        (by decide) (by decide) (by decide) (by decide)
    · exact arm inv n 1233881 663552 9639 5184 6 36602 19683 rooted
        (by decide) (by decide) (by decide) (by decide)

private def withinBase (x : ℕ) := decide (0 < x ∧ x < 12799)
private def tick (x : ℕ) := if x%2=0 then x/2 else (3*x+1)/2
private def baseReach : ℕ → ℕ → Bool
  | 0, x => withinBase x
  | h+1, x => withinBase x || baseReach h (tick x)

private theorem base_sound {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (rooted : Rooted P 12799) : ∀ h x, baseReach h x = true → (P x ↔ P 1) := by
  intro h
  induction h with
  | zero =>
    intro x hx
    have bounds : 0 < x ∧ x < 12799 := of_decide_eq_true hx
    exact rooted x bounds.1 bounds.2
  | succ h ih =>
    intro x hx
    rcases Bool.or_eq_true_iff.mp hx with small|later
    · have bounds : 0 < x ∧ x < 12799 := of_decide_eq_true small
      exact rooted x bounds.1 bounds.2
    · have step_eq : shortcutStep x = tick x := by simp only [shortcutStep, tick, Nat.even_iff]
      rw [← step_eq] at later
      exact (inv x).trans (ih _ later)

private def baseTest (v : ℕ) : Bool :=
  let b := buyer (22+v)
  baseReach 243 b && baseReach 243 (9*b-1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem base_table : (List.range 926).all baseTest = true := by decide

/-- The finite base at w=0 uses ordinary paths into its rooted interval. -/
theorem initial {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (rooted : Rooted P 12799) {u : ℕ} (lo : 22 ≤ u) (hi : u ≤ 947) :
    Q P (buyer u) := by
  have checked := List.all_eq_true.mp base_table (u-22) (List.mem_range.mpr (by omega))
  have index_eq : 22+(u-22) = u := by omega
  simp only [baseTest, index_eq, Bool.and_eq_true] at checked
  exact (base_sound inv rooted _ _ checked.1).trans (base_sound inv rooted _ _ checked.2).symm

/-- For a price above the finite base, move to its least eligible source index
w=n+1. The physical price itself stays fixed. -/
theorem boundary {t u : ℕ} (lo : 22+12*t ≤ u) (hi : u ≤ 947+512*t)
    (large : 947 < u) :
    ∃ n k, n+1 ≤ t ∧ k < 512 ∧ u+k=947+512*(n+1) ∧
      22+12*(n+1) ≤ u ∧ buyer u = face k n := by
  let n := (u-948)/512
  let k := 947+512*(n+1)-u
  unfold buyer face
  refine ⟨n,k,?_,?_,?_,?_,?_⟩ <;> dsimp [n,k] <;> omega

/-- A sufficient original-price section. Only offsets outside knownOffsets
remain. Each appeal uses the caller's Below at exactly the same buyer. -/
theorem coverage {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (pending : ∀ k n, k < 512 → k ∉ knownOffsets → Rooted P (19711+6912*n) →
      TriplingAgreementBelowWith V P (face k n) → Q P (face k n))
    {t u : ℕ} (lo : 22+12*t ≤ u) (hi : u ≤ 947+512*t)
    (rooted : Rooted P (source t)) (below : TriplingAgreementBelowWith V P (buyer u)) :
    Q P (buyer u) := by
  by_cases small : u ≤ 947
  · apply initial inv _ (by omega) small
    intro y py hy
    apply rooted y py
    unfold source
    omega
  · obtain ⟨n,k,nt,hk,_,_,same⟩ := boundary lo hi (by omega)
    have atRoot : Rooted P (19711+6912*n) := by
      intro y py hy
      apply rooted y py
      unfold source
      omega
    rw [same] at below ⊢
    by_cases done : k ∈ knownOffsets
    · exact fourteen inv done atRoot
    · exact pending k n hk done atRoot below

#print axioms fourteen
#print axioms initial
#print axioms boundary
#print axioms coverage

end CollatzConjecture.OneFamilyFixedBuyerBoundary
