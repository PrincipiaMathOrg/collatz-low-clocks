import Collatz.Community.Ledger.BankRayIntervals
import Collatz.Community.Ledger.BankCRTUnion

namespace CollatzConjecture.BankShellScan
open BankRayIntervals BankExitWords
set_option maxHeartbeats 32000000
set_option maxRecDepth 80000

def valuation : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => if x%3=0 then valuation k (x/3)+1 else 0
def j (n a : ℕ) := valuation 13 (S n a)
def unitPart (n a : ℕ) := S n a / 3^j n a
def e (n a : ℕ) := n+20-j n a
def code (n a : ℕ) := 2^(j n a+1)*unitPart n a
def weight (n a : ℕ) := 3^(35-e n a)
def good (n a : ℕ) := decide (S n a=3^j n a*unitPart n a ∧
  ¬ 3 ∣ unitPart n a ∧ j n a+(15-n)*3 ≤ 13 ∧ 0 < e n a ∧ e n a ≤ 35)

theorem cert15 : words15.all (good 15) = true := by decide +kernel
theorem cert14 : words14.all (good 14) = true := by decide +kernel

theorem cert {n a} (h : Accepted n a) : S n a=3^j n a*unitPart n a ∧
    ¬ 3 ∣ unitPart n a ∧ j n a+(15-n)*3 ≤ 13 ∧ 0 < e n a ∧ e n a ≤ 35 := by
  have E : good n a = true := by
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact List.all_eq_true.mp cert15 _ h
    · exact List.all_eq_true.mp cert14 _ h
  exact of_decide_eq_true E

def mass (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::xs => weight n a + mass n xs

theorem mass15 : mass 15 words15 = 5519355 := by decide +kernel
theorem mass14 : mass 14 words14 = 6594375 := by decide +kernel

private theorem clean {d l : ℕ} {xs : List ℕ} (h : scan d l xs = true) :
    xs.Nodup ∧ ∀ a ∈ xs, l ≤ a := by
  induction xs generalizing l with
  | nil => simp
  | cons b xs ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨nd,ge⟩ := ih h.2
    have le := h.1.1.1
    constructor
    · exact List.nodup_cons.mpr ⟨fun mem => (Nat.lt_irrefl b) (ge b mem),nd⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | m
    · exact le
    · exact le.trans (Nat.le_succ b |>.trans (ge a m))

private theorem sum_mass {xs : List ℕ} (nd : xs.Nodup) (n : ℕ) :
    ∑ a ∈ xs.toFinset, weight n a = mass n xs := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using ha),ih hx,mass]

theorem total : (∑ a ∈ words15.toFinset, weight 15 a) +
    (∑ a ∈ words14.toFinset, weight 14 a) = 12113730 := by
  rw [sum_mass (clean checked15.2).1,sum_mass (clean checked14.2).1,mass15,mass14]

#print axioms cert
#print axioms total
end CollatzConjecture.BankShellScan
