import Collatz.Community.Ledger.SignedOrbitRatio
namespace CollatzConjecture.SignedResidueRectangle
open Function SignedOrbitRatio
open private step from Collatz.Community.Ledger.SignedOrbitRatio

def numerator (s n : ℕ) := if Even s then n else 3*n+1
def move (m u : ℕ) (p : ℕ×ℕ) := (neg p.1,u*numerator p.1 p.2%m)
def closed (m u : ℕ) (book : List (ℕ×ℕ)) := book.all fun p=>book.contains (move m u p)

private theorem next {m u n s : ℕ} (inv : 2*u ≡ 1 [MOD m]) (dv : 2 ∣ n+s) :
    move m u (s,n%m)=(neg s,shortcutStep n%m) := by
  have par : Even n ↔ Even s := by rcases dv with ⟨w,e⟩;rw [Nat.even_iff,Nat.even_iff];omega
  have eq : 2*shortcutStep n=numerator s n := by
    by_cases h : Even n
    · rw [shortcutStep,ite_eq_left h,numerator,ite_eq_left (par.mp h)]
      rw [Nat.even_iff] at h;omega
    rw [shortcutStep,ite_eq_right h,numerator,ite_eq_right (fun p=>h (par.mpr p))]
    rw [Nat.even_iff] at h;omega
  have red : numerator s (n%m) ≡ numerator s n [MOD m] := by
    unfold numerator;split
    · exact Nat.mod_modEq .. 
    exact ((Nat.mod_modEq n m).mul_left 3).add_right 1
  have cong : u*numerator s (n%m) ≡ shortcutStep n [MOD m] := calc
    u*numerator s (n%m) ≡ u*numerator s n [MOD m] := red.mul_left u
    _ = (2*u)*shortcutStep n := by rw [←eq];ring
    _ ≡ 1*shortcutStep n [MOD m] := inv.mul_right _
    _ = shortcutStep n := one_mul _
  exact Prod.ext rfl cong

theorem reach {m u : ℕ} {book : List (ℕ×ℕ)} (inv : 2*u ≡ 1 [MOD m])
    (ok : closed m u book=true) {n s j : ℕ} (sp : 0<s) (dv : 2^j ∣ n+s)
    (hit : (s,n%m)∈book) : (neg^[j] s,shortcutStep^[j] n%m)∈book := by
  induction j generalizing s n with
  | zero => exact hit
  | succ j ih =>
    obtain ⟨hp,hd,_⟩:=step sp dv
    have inside : move m u (s,n%m)∈book := by simpa using (List.all_eq_true.mp ok _ hit)
    have even : 2 ∣ n+s := (pow_dvd_pow 2 (show 1≤j+1 by omega)).trans dv
    rw [next inv even] at inside
    rw [iterate_succ_apply,iterate_succ_apply];exact ih hp hd inside

def disjoint (A B : List (ℕ×ℕ)) := A.all fun p=>B.all fun q=>decide (p.2≠q.2)

theorem rectangle {m u j k n v s z : ℕ} {A B : List (ℕ×ℕ)} (inv : 2*u ≡ 1 [MOD m])
    (la : closed m u A=true) (hb : closed m u B=true) (sep : disjoint A B=true)
    (sp : 0<s) (zp : 0<z) (dv : 2^j ∣ n+s) (dh : 2^k ∣ v+z)
    (lo : (s,n%m)∈A) (hi : (z,v%m)∈B) : shortcutStep^[j] n≠shortcutStep^[k] v := by
  have a:=reach inv la sp dv lo
  have b:=reach inv hb zp dh hi
  have ne:=of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp sep _ a) _ b)
  exact fun e=>ne (congrArg (fun x=>x%m) e)

#print axioms reach
#print axioms rectangle
end CollatzConjecture.SignedResidueRectangle
