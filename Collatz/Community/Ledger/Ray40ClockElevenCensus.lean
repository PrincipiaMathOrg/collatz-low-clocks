import Collatz.Community.Ledger.Ray40IntervalGeometry

namespace CollatzConjecture.Ray40ClockElevenCensus
open Function

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

def book : List (ℕ × ℕ) :=
  [(7,49),(8,145),(9,65),(9,209),(9,293),(10,157),(10,193),(10,421),
   (10,473),(10,587),(10,593),(11,315),(11,769),(11,843),(11,849),(11,961),
   (11,997),(11,1189),(11,1301),(11,1753),(11,1949)]

def covered (q : ℕ) : Bool := book.any (fun e => decide (q%2^e.1=e.2))

private def leftBase (j r : ℕ) : ℕ := shortcutStep^[j] (1+r)
private def rightBase (j r : ℕ) : ℕ := shortcutStep^[j] (2+3*r)
private def leftSlope (j r : ℕ) : ℕ := shortcutSlope j (1+r)*2^(11-j)
private def rightSlope (j r : ℕ) : ℕ := shortcutSlope j (2+3*r)*(3*2^(11-j))

private def same (j r : ℕ) : Bool :=
  decide (leftBase j r=rightBase j r ∧ leftSlope j r=rightSlope j r)

private def safe (j r : ℕ) : Bool :=
  decide (leftSlope j r=rightSlope j r ∨
    (leftSlope j r<rightSlope j r ∧ leftBase j r+leftSlope j r<rightBase j r+rightSlope j r) ∨
    (rightSlope j r<leftSlope j r ∧ rightBase j r+rightSlope j r<leftBase j r+leftSlope j r))

private theorem finite_data (r : Fin 1024) :
    (List.range 12).all (fun j => safe j (1+2*r.val))=true ∧
    (List.range 12).any (fun j => same j (1+2*r.val))=covered (1+2*r.val) := by
  revert r
  decide +kernel

private theorem strict_linear {a b p q u : ℕ} (up : 1≤u) (sl : p≤q) (start : a+p<b+q) :
    a+p*u<b+q*u := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, u=1+n := ⟨u-1,by omega⟩
  rw [hn]
  simp only [Nat.mul_add,Nat.mul_one]
  calc
    _ = (a+p)+p*n := by ring
    _ < (b+q)+q*n := Nat.add_lt_add_of_lt_of_le start (Nat.mul_le_mul_right _ sl)
    _ = _ := by ring

private theorem affine_pair {j r : ℕ} (hj : j≤11) (u : ℕ) :
    shortcutStep^[j] (1+(r+2048*u))=leftBase j r+leftSlope j r*u ∧
    shortcutStep^[j] (2+3*(r+2048*u))=rightBase j r+rightSlope j r*u := by
  have power : (2048:ℕ)=2^j*2^(11-j) := by rw [←pow_add,Nat.add_sub_of_le hj]; rfl
  constructor
  · rw [show 1+(r+2048*u)=(1+r)+2^j*(2^(11-j)*u) by rw [power]; ring,
      shortcutIterate_add_pow]
    simp only [leftBase,leftSlope,Nat.mul_assoc]
  · rw [show 2+3*(r+2048*u)=(2+3*r)+2^j*((3*2^(11-j))*u) by rw [power]; ring,
      shortcutIterate_add_pow]
    simp only [rightBase,rightSlope,Nat.mul_assoc]

private theorem equal_iff {j r u : ℕ} (hj : j≤11) (up : 1≤u) (data : safe j r=true) :
    shortcutStep^[j] (1+(r+2048*u))=shortcutStep^[j] (2+3*(r+2048*u)) ↔ same j r=true := by
  obtain ⟨lo,hi⟩ := affine_pair (r:=r) hj u
  rw [lo,hi]
  simp only [same,decide_eq_true_eq]
  rcases of_decide_eq_true data with equal | (⟨s,h⟩ | ⟨s,h⟩)
  · rw [equal]
    omega
  · exact ⟨fun e => (strict_linear up s.le h).ne.elim e, fun e => by omega⟩
  · exact ⟨fun e => (strict_linear up s.le h).ne.elim e.symm, fun e => by omega⟩

private theorem covered_mod (q : ℕ) : covered (q%2048)=covered q := by
  have sameMod (e : ℕ×ℕ) (he : e∈book) : q%2048%2^e.1=q%2^e.1 := by
    have small : e.1≤11 := by
      simp [book] at he
      rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
    have div : 2^e.1∣(2048:ℕ) := Nat.pow_dvd_pow 2 small
    exact Nat.mod_mod_of_dvd _ div
  apply Bool.eq_iff_iff.mpr
  simp only [covered,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨e,he,h⟩
    exact ⟨e,he,(sameMod e he).symm.trans h⟩
  · rintro ⟨e,he,h⟩
    exact ⟨e,he,(sameMod e he).trans h⟩

/-- On the physical-sized odd chart, the finite book is exhaustive for synchronized clocks through eleven. -/
theorem equal_clock_iff {q : ℕ} (big : 2048≤q) (odd : q%2=1) :
    (∃ j≤11, shortcutStep^[j] (1+q)=shortcutStep^[j] (2+3*q)) ↔ covered q=true := by
  let r := q%2048
  let u := q/2048
  have qeq : q=r+2048*u := (Nat.mod_add_div q 2048).symm
  have evenDiv : 2∣(2048:ℕ) := by decide
  have rOdd : r%2=1 := by
    dsimp only [r]
    rwa [Nat.mod_mod_of_dvd q evenDiv]
  have rsmall : r<2048 := Nat.mod_lt _ (by decide)
  have up : 1≤u := Nat.le_div_iff_mul_le (by decide : 0<(2048:ℕ)) |>.2 (by simpa using big)
  let row : Fin 1024 := ⟨r/2,by omega⟩
  have row_eq : 1+2*row.val=r := by dsimp only [row]; omega
  obtain ⟨valid,book_eq⟩ := finite_data row
  rw [row_eq] at valid book_eq
  have swap {j : ℕ} (hj : j≤11) :
      shortcutStep^[j] (1+q)=shortcutStep^[j] (2+3*q) ↔ same j r=true := by
    have mem : j∈List.range 12 := List.mem_range.mpr (by omega)
    have safe_row := List.all_eq_true.mp valid j mem
    rw [qeq]
    exact equal_iff hj up safe_row
  rw [←covered_mod q]
  change _ ↔ covered r=true
  rw [←book_eq,List.any_eq_true]
  constructor
  · rintro ⟨j,hj,h⟩
    exact ⟨j,List.mem_range.mpr (by omega),(swap hj).mp h⟩
  · rintro ⟨j,mem,h⟩
    have hj : j≤11 := by have lt := List.mem_range.mp mem; omega
    exact ⟨j,hj,(swap hj).mpr h⟩

theorem counts : book.length=21 ∧ ((List.range 1024).filter (fun i => covered (1+2*i))).length=58 := by
  decide +kernel

theorem excluded_on_first_gate {q j : ℕ} (gate : q%2048=1) (clock : j≤11) :
    shortcutStep^[j] (1+q)≠shortcutStep^[j] (2+3*q) := by
  intro hit
  by_cases big : 2048≤q
  · have odd : q%2=1 := by omega
    have bookHit := (equal_clock_iff big odd).mp ⟨j,clock,hit⟩
    rw [←covered_mod q,gate] at bookHit
    exact (by decide +kernel : covered 1≠true) bookHit
  · have eq : q=1 := by omega
    subst q
    have check : ∀ n : Fin 12, shortcutStep^[n.val] 2≠shortcutStep^[n.val] 5 := by decide +kernel
    exact check ⟨j,by omega⟩ hit

#print axioms equal_clock_iff
#print axioms counts
#print axioms excluded_on_first_gate
end CollatzConjecture.Ray40ClockElevenCensus
