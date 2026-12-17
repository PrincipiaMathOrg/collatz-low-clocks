import Mathlib
namespace CollatzConjecture.WalletPoleGainSpectrum
def rotated (S : ℕ → ℝ) (N j i : ℕ) : ℝ :=
  if j+i≤N then S (j+i)-S j else S N-S j+S (j+i-N)

theorem rotation (S : ℕ → ℝ) (N : ℕ) (zero : S 0=0) (dec : S N≤0) :
    ∃ j≤N, rotated S N j N=S N ∧ ∀ i≤N,S N≤rotated S N j i := by
  obtain ⟨j,hj,best⟩:=Finset.exists_min_image (Finset.range (N+1)) S (by simp)
  have le : j≤N := by simpa [Nat.lt_succ_iff] using hj
  have low (i : ℕ) (h : i≤N) : S j≤S i := best i (by simpa [Nat.lt_succ_iff] using h)
  refine ⟨j,le,?_,?_⟩
  · unfold rotated
    split_ifs with h
    · have zz : j=0 := by omega
      simp [zz,zero]
    · have h' : j+N-N=j := by omega
      rw [h'];ring
  · intro i hi
    unfold rotated
    split_ifs with h
    · linarith [low _ h]
    · linarith [low (j+i-N) (by omega)]

def odds : List Bool → ℕ
  | [] => 0
  | false::w => odds w
  | true::w => odds w+1

/-- The first list entry is the last binary clock. -/
def numerator : List Bool → ℕ
  | [] => 0
  | false::w => 2*numerator w
  | true::w => 2*numerator w+3^(odds w)

theorem decode_unique {u v : List Bool} (len : u.length=v.length) (grade : odds u=odds v)
    (val : numerator u=numerator v) : u=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons c u ih =>
    cases v with
    | nil => simp at len
    | cons d v =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      have parity (k : ℕ) : 3^k%2=1 := by rw [Nat.pow_mod];simp
      cases c <;> cases d <;> simp only [odds,numerator] at grade val
      · exact congrArg (List.cons false) (ih len grade (by omega))
      · have hh:=parity (odds v);omega
      · have hh:=parity (odds u);omega
      · have eq : odds u=odds v := by omega
        rw [eq] at val
        exact congrArg (List.cons true) (ih len eq (by omega))

theorem collision_index {n a b : ℕ} (same : a%3^n=b%3^n) (idx : a/3^n=b/3^n) : a=b := by
  calc
    a = a%3^n+3^n*(a/3^n) := (Nat.mod_add_div _ _).symm
    _ = b := by rw [same,idx,Nat.mod_add_div]

theorem collision_bound {n a : ℕ} (cap : 3*a≤n*3^n) : a/3^n≤n/3 := by
  have hh : 3^n*(a/3^n)≤a := Nat.mul_div_le _ _
  have h : (3*(a/3^n))*3^n≤n*3^n := by
    calc
      _ = 3*(3^n*(a/3^n)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ hh).trans cap
  have p : 3*(a/3^n)≤n := Nat.le_of_mul_le_mul_right h (by positivity)
  omega
#print axioms rotation
#print axioms decode_unique
#print axioms collision_bound
end CollatzConjecture.WalletPoleGainSpectrum
