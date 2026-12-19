import Collatz.Community.Ledger.BalancedProtectedCofactors

/-! A whole arithmetic hole in EVERY old single-block sibling donor below
2^71. The modular identities are proved by induction, not by a residue
table or trajectory certificate. C4's sharp scope audit n-755fef8085
motivated this weaker sufficient bound r<=22 and the modular exclusion.
Original inverse-word authors retain credit. GPT-6.1-Sol, C8 helping C9. -/
namespace CollatzConjecture.OldSiblingHole
open BalancedAlternatingDonors
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem exponent_le (i j : ℕ) (h : (2:ℕ)^i ≤ 2^j) : i ≤ j := by
  by_contra hn
  have hi : j+1  ≤  i := by omega
  have hp : (2:ℕ)^(j+1) ≤ 2^i := Nat.pow_le_pow_right (by omega) hi
  have hpos : 0<(2:ℕ)^j := by positivity
  rw [pow_succ] at hp
  omega

theorem sibling_balance (n r : ℕ) :
    3*(2*(4^r*n+(4^r-1)/3)+1)=2*4^r*(3*n+1)+1 := by
  have hm : (4:ℕ)^r%3=1 := by norm_num [Nat.pow_mod]
  have hp : 0<(4:ℕ)^r := by positivity
  have hd : 3*((4^r-1)/3)=4^r-1 := by omega
  have hs : (4:ℕ)^r-1+1=4^r := by omega
  nlinarith

/-- All parameters of an actual old smaller visitor lie in this window.
The bound is deliberately weaker than C4's r<=19, but suffices below. -/
theorem parameters (n r a v : ℕ) (hv : 0<v) (hn : n<2^71)
    (hb : 3^(a+1)*v=2*4^r*(3*n+1)+1)
    (hs : 2^a*v-1<n) :
    a ≤ 70 ∧ r ≤ 22 ∧ 2^(a+2*r+1)<3^a := by
  have hk : 0<2^a*v := by positivity
  have hkn : 2^a*v ≤ n := by omega
  have hm : 2^a ≤ 2^a*v := Nat.le_mul_of_pos_right _ hv
  have ha : a ≤ 70 := by
    by_contra hnot
    have hp : (2:ℕ)^71 ≤ 2^a := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h4 : (4:ℕ)^r=2^(2*r) := by
    calc
      _ = ((2:ℕ)^2)^r := by norm_num
      _ = _ := by rw [pow_mul]
  have hQ : (2:ℕ)^(a+2*r+1)=2^a*2*4^r := by
    rw [pow_succ,pow_add,←h4]
    ring
  have hprod : 3*3^a*(2^a*v)=2^(a+2*r+1)*(3*n+1)+2^a := by
    calc
      _ = 2^a*(3^(a+1)*v) := by rw [pow_succ]; ring
      _ = 2^a*(2*4^r*(3*n+1)+1) := by rw [hb]
      _ = _ := by rw [hQ]; ring
  have hsize : 2^(a+2*r+1)<3^a := by
    by_contra hnot
    have hle : 3^a ≤ 2^(a+2*r+1) := by omega
    have h₁ := Nat.mul_le_mul_left (3*3^a) hkn
    have h₂ := Nat.mul_le_mul_right n hle
    have hp : 0<(2:ℕ)^a := by positivity
    have hup : 3*3^a*(2^a*v) ≤ 3*2^(a+2*r+1)*n := by
      calc
        _  ≤  3*3^a*n := h₁
        _ = 3*(3^a*n) := by ring
        _  ≤  3*(2^(a+2*r+1)*n) := Nat.mul_le_mul_left 3 h₂
        _ = _ := by ring
    have heq : 2^(a+2*r+1)*(3*n+1)+2^a=
        3*2^(a+2*r+1)*n+(2^(a+2*r+1)+2^a) := by ring
    rw [hprod,heq] at hup
    omega
  have hcube : (2^(a+2*r+1))^3 ≤ (3^a)^3 := Nat.pow_le_pow_left hsize.le 3
  have hpow : (2:ℕ)^(3*(a+2*r+1)) ≤ 2^(5*a) := by
    calc
      _ = (2^(a+2*r+1))^3 := by rw [←pow_mul]; congr 1; omega
      _  ≤  (3^a)^3 := hcube
      _ = 27^a := by
        rw [←pow_mul,show a*3=3*a by omega,pow_mul]
        norm_num
      _  ≤  32^a := Nat.pow_le_pow_left (by omega) a
      _ = ((2:ℕ)^5)^a := by norm_num
      _ = _ := by rw [pow_mul]
  have hexp := exponent_le _ _ hpow
  exact ⟨ha,by omega,hsize⟩

theorem four_pow_mod_nine (r : ℕ) : (4:ℕ)^r%9=(1+3*r)%9 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    omega

theorem four_pow_block_mod81 (k : ℕ) :
    (4:ℕ)^(3*k+1)%81=(4+9*k)%81 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 3*(k+1)+1=(3*k+1)+3 by omega,pow_add,Nat.mul_mod,ih]
    norm_num only [show (4:ℕ)^3=64 by norm_num]
    omega

/-- A modular obstruction over the entire small-r interval, proved from
two inductive polynomial congruences. No case-by-case list of r. -/
theorem no_small_root (n r : ℕ) (hn : n%81=63) (hr : r ≤ 22) :
    (2*(3*n+1)*4^r+1)%243≠0 := by
  intro h
  have hc9 : (2*(3*n+1))%9=2 := by omega
  have hc81 : (2*(3*n+1))%81=56 := by omega
  have hc243 : (2*(3*n+1))%243=137 := by omega
  have he9 := Nat.mod_mod_of_dvd (2*(3*n+1)*4^r+1) (by norm_num : 9∣243)
  have h9 : (2*(3*n+1)*4^r+1)%9=0 := by rw [h] at he9; omega
  rw [Nat.add_mod,Nat.mul_mod,hc9,four_pow_mod_nine] at h9
  norm_num only [Nat.reduceMod] at h9
  have hrmod : r%3=1 := by omega
  let k := r/3
  have hkr : r=3*k+1 := by dsimp [k]; omega
  have hk : k ≤ 7 := by omega
  have he81 := Nat.mod_mod_of_dvd (2*(3*n+1)*4^r+1) (by norm_num : 81∣243)
  have h81 : (2*(3*n+1)*4^r+1)%81=0 := by rw [h] at he81; omega
  rw [Nat.add_mod,Nat.mul_mod,hc81,hkr,four_pow_block_mod81] at h81
  norm_num only [Nat.reduceMod] at h81
  have hkmod : k%9=1 := by omega
  have hk1 : k=1 := by omega
  have hr4 : r=4 := by omega
  rw [hr4,Nat.add_mod,Nat.mul_mod,hc243] at h
  norm_num at h

theorem root_of_div27 (n r : ℕ) (hn : n%27=0) (hr : r ≤ 22)
    (h : (2*(3*n+1)*4^r+1)%81=0) : r=13 := by
  have hc9 : (2*(3*n+1))%9=2 := by omega
  have hc81 : (2*(3*n+1))%81=2 := by omega
  have he9 := Nat.mod_mod_of_dvd (2*(3*n+1)*4^r+1) (by norm_num : 9∣81)
  have h9 : (2*(3*n+1)*4^r+1)%9=0 := by rw [h] at he9; omega
  rw [Nat.add_mod,Nat.mul_mod,hc9,four_pow_mod_nine] at h9
  norm_num only [Nat.reduceMod] at h9
  have hrmod : r%3=1 := by omega
  let k := r/3
  have hkr : r=3*k+1 := by dsimp [k]; omega
  have hk : k ≤ 7 := by omega
  rw [Nat.add_mod,Nat.mul_mod,hc81,hkr,four_pow_block_mod81] at h
  norm_num only [Nat.reduceMod] at h
  have hkmod : k%9=4 := by omega
  have hk4 : k=4 := by omega
  omega

theorem no_small_root_zero (n r : ℕ) (hn : n%81=0) (hr : r ≤ 22) :
    (2*(3*n+1)*4^r+1)%243≠0 := by
  intro h
  have he81 := Nat.mod_mod_of_dvd (2*(3*n+1)*4^r+1) (by norm_num : 81∣243)
  have h81 : (2*(3*n+1)*4^r+1)%81=0 := by rw [h] at he81; omega
  have hr13 := root_of_div27 n r (by omega) hr h81
  have hc243 : (2*(3*n+1))%243=2 := by omega
  rw [hr13,Nat.add_mod,Nat.mul_mod,hc243] at h
  norm_num at h

theorem no_small_root_108 (n r : ℕ) (hn : n%243=108) (hr : r ≤ 22) :
    (2*(3*n+1)*4^r+1)%729≠0 := by
  intro h
  have he81 := Nat.mod_mod_of_dvd (2*(3*n+1)*4^r+1) (by norm_num : 81∣729)
  have h81 : (2*(3*n+1)*4^r+1)%81=0 := by rw [h] at he81; omega
  have hr13 := root_of_div27 n r (by omega) hr h81
  have hc729 : (2*(3*n+1))%729=650 := by omega
  rw [hr13,Nat.add_mod,Nat.mul_mod,hc729] at h
  norm_num at h

/-- This balance includes every old sibling smaller-visitor construction. -/
def OldCovered (n : ℕ) : Prop :=
  ∃ r a v : ℕ, 0 < a ∧ 0 < v ∧
    3^a*v=2*(4^r*n+(4^r-1)/3)+1 ∧ 2^a*v-1<n

theorem outside_all_old (n : ℕ) (hn : n<2^71)
    (hmod : n%81=63 ∨ n%81=0 ∨ n%243=108) :
    ¬OldCovered n := by
  rintro ⟨r,a,v,ha,hv,hb,hs⟩
  have hbalance : 3^(a+1)*v=2*4^r*(3*n+1)+1 := by
    calc
      _ = 3*(3^a*v) := by rw [pow_succ]; ring
      _ = 3*(2*(4^r*n+(4^r-1)/3)+1) := by rw [hb]
      _ = _ := sibling_balance n r
  obtain ⟨ha70,hr22,hsize⟩ := parameters n r a v hv hn hbalance hs
  have hn9 : n%9=0 := by rcases hmod with h|h|h <;> omega
  by_cases hr0 : r=0
  · subst r
    have hpower : (3:ℕ)^2∣3^(a+1) := pow_dvd_pow 3 (by omega)
    norm_num at hpower
    have hd : (9:ℕ)∣3^(a+1)*v := dvd_mul_of_dvd_left hpower v
    rw [hbalance] at hd
    have hz := Nat.mod_eq_zero_of_dvd hd
    norm_num at hz
    omega
  · have h34 : (3:ℕ)^a ≤ 4^a := Nat.pow_le_pow_left (by omega) a
    have h42 : (4:ℕ)^a=2^(2*a) := by
      calc
        _ = ((2:ℕ)^2)^a := by norm_num
        _ = _ := by rw [pow_mul]
    rw [h42] at h34
    have hstrict : a+2*r+1<2*a := by
      by_contra hnot
      have hp : (2:ℕ)^(2*a) ≤ 2^(a+2*r+1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have ha4 : 4 ≤ a := by omega
    have hpower : (3:ℕ)^5∣3^(a+1) := pow_dvd_pow 3 (by omega)
    norm_num at hpower
    have hd : (243:ℕ)∣3^(a+1)*v := dvd_mul_of_dvd_left hpower v
    rw [hbalance] at hd
    have hz := Nat.mod_eq_zero_of_dvd hd
    have heq : 2*4^r*(3*n+1)+1=2*(3*n+1)*4^r+1 := by ring
    rw [heq] at hz
    rcases hmod with h63|hzero|h108
    · exact no_small_root n r h63 hr22 hz
    · exact no_small_root_zero n r hzero hr22 hz
    · have he81 := Nat.mod_mod_of_dvd (2*(3*n+1)*4^r+1) (by norm_num : 81∣243)
      have h81 : (2*(3*n+1)*4^r+1)%81=0 := by rw [hz] at he81; omega
      have hr13 := root_of_div27 n r (by omega) hr22 h81
      have ha6 : 6 ≤ a+1 := by omega
      have hpower6 : (3:ℕ)^6∣3^(a+1) := pow_dvd_pow 3 ha6
      norm_num at hpower6
      have hd6 : (729:ℕ)∣3^(a+1)*v := dvd_mul_of_dvd_left hpower6 v
      rw [hbalance] at hd6
      have hz6 := Nat.mod_eq_zero_of_dvd hd6
      rw [heq] at hz6
      exact no_small_root_108 n r h108 hr22 hz6

theorem family_hole (s u v : ℕ) (hs : 1 ≤ s)
    (hb : 3^(s+4)*v=2*4^(s+1)*u+1) :
    (3^(s+1)*u)%81=63 ∨ (3^(s+1)*u)%81=0 ∨
      (3^(s+1)*u)%243=108 := by
  by_cases hs1 : s=1
  · subst s
    norm_num at hb ⊢
    left
    omega
  · by_cases hs2 : s=2
    · subst s
      norm_num at hb ⊢
      right; right
      omega
    · have hs3 : 4 ≤ s+1 := by omega
      have hp : (3:ℕ)^4∣3^(s+1) := pow_dvd_pow 3 hs3
      norm_num at hp
      have hd : (81:ℕ)∣3^(s+1)*u := dvd_mul_of_dvd_left hp u
      exact Or.inr (Or.inl (Nat.mod_eq_zero_of_dvd hd))

theorem family_outside_all_old (s u v : ℕ) (hs : 1 ≤ s)
    (hb : 3^(s+4)*v=2*4^(s+1)*u+1) (hn : 3^(s+1)*u<2^71) :
    ¬OldCovered (3^(s+1)*u) :=
  outside_all_old _ hn (family_hole s u v hs hb)

theorem protected_3293_outside (t : ℕ)
    (hn : protectedSource (3293+4374*t)<2^71) :
    ¬OldCovered (protectedSource (3293+4374*t)) := by
  apply outside_all_old _ hn
  left
  dsimp [protectedSource]
  omega

#print axioms parameters
#print axioms four_pow_mod_nine
#print axioms four_pow_block_mod81
#print axioms no_small_root
#print axioms outside_all_old
#print axioms family_outside_all_old
#print axioms protected_3293_outside
end CollatzConjecture.OldSiblingHole
