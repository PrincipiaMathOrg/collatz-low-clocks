import Collatz.Ledger.PowerHalfIndex

/-!
# Simultaneous binary lifting for the two signed phases

After 66 additional binary letters, the phases return and the
multipliers gain 44 and 42 powers of three. An extra bit on one
line can be chosen while retaining every already required bit on
the other. The lemma works at arbitrary precision.
-/
namespace CollatzConjecture.PowerTwinLift
set_option maxRecDepth 50000
set_option maxHeartbeats 9500000

def Exact (a r : ℕ) := ∃ u : ℕ, a=1+2^r*(2*u+1)

variable {a r t m j k x w : ℕ}

theorem square (e : Exact a r) (h : 2 ≤ r) : Exact (a^2) (r+1) := by
  obtain ⟨u,rfl⟩:=e
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le h
  refine ⟨u+2^i*(2*u+1)^2,?_⟩
  simp only [pow_add]
  ring

theorem lifted (e : Exact a r) (h : 2 ≤ r) (t : ℕ) :
    Exact (a^(2^t)) (r+t) := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [pow_succ,pow_mul,←Nat.add_assoc]
    exact square ih (by omega)

theorem weak (e : Exact a r) (h : j ≤ r) : a ≡ 1 [MOD 2^j] := by
  obtain ⟨u,rfl⟩:=e
  have t : 1+2^r*(2*u+1) ≡ 1 [MOD 2^r] := Nat.add_mul_mod_self_left _ _ _
  exact t.of_dvd (pow_dvd_pow _ h)

theorem change (e : Exact a r) : a ≡ 2^r+1 [MOD 2*2^r] := by
  obtain ⟨u,rfl⟩:=e
  rw [show 1+2^r*(2*u+1) = 2^r+1+(2*2^r)*u by ring]
  exact Nat.add_mul_mod_self_left _ _ _

theorem choose (e : Exact a r) (lo : 2 ≤ r) (o : x%2=1)
    (b : r ≤ m) (v : w ≡ x [MOD 2^m]) (j : ℕ) :
    ∃ n, a^(2^(m-r)*n)*w ≡ x [MOD 2^j] := by
  induction j with
  | zero => exact ⟨0,by simpa using v.of_dvd (pow_dvd_pow 2 (Nat.zero_le m))⟩
  | succ j ih =>
    by_cases l : j < m
    · exact ⟨0,by simpa using v.of_dvd (pow_dvd_pow 2 (show j+1 ≤ m by omega))⟩
    obtain ⟨n,g⟩:=ih
    rw [pow_succ']
    have u:=lifted e lo (j-r)
    rw [show r+(j-r)=j by omega] at u
    have d : 2 ∣ 2^j := dvd_pow_self _ (by omega)
    rcases PowerRayLift.bit (by positivity) d o _ g with yes|yes
    · exact ⟨n,yes⟩
    refine ⟨2^(j-m)+n,?_⟩
    rw [Nat.mul_add,←pow_add,show (m-r)+(j-m)=j-r by omega,pow_add,Nat.mul_assoc]
    exact ((change u).mul_right _).trans yes

theorem spare (e : Exact a r) (lo : 2 ≤ r) (b : k ≤ r+t) (n : ℕ) :
    a^(2^t*n) ≡ 1 [MOD 2^k] := by
  rw [pow_mul]
  simpa using (weak (lifted e lo t) b).pow n

theorem b44 : Exact (3^44) 4 := ⟨30774090693237851027,by decide⟩
theorem c42 : Exact (3^42) 3 := ⟨6838686820719522450,by decide⟩

theorem pair (o : x%2=1) (p : 4 ≤ m) (v : w ≡ x [MOD 2^m])
    (width : (j ≤ m ∧ j ≤ k) ∨ (k+1 ≤ m ∧ k < j)) :
    ∃ n, (3^44)^n*w ≡ x [MOD 2^j] ∧ (3^42)^n*w ≡ x [MOD 2^k] := by
  rcases width with ⟨h,_⟩|⟨h,_⟩
  · obtain ⟨n,g⟩:=choose c42 (by decide) o (by omega) v k
    refine ⟨2^(m-3)*n,?_,g⟩
    have a:=spare (t:=m-3) b44 (by decide) (show j ≤ 4+(m-3) by omega) n
    simpa using a.mul (v.of_dvd (pow_dvd_pow 2 h))
  obtain ⟨n,g⟩:=choose b44 (by decide) o p v j
  refine ⟨2^(m-4)*n,g,?_⟩
  have a:=spare (t:=m-4) c42 (by decide) (show k ≤ 3+(m-4) by omega) n
  simpa using a.mul (v.of_dvd (pow_dvd_pow 2 (show k ≤ m by omega)))

theorem periodic (e : Exact a r) (b : 3 ≤ r) (l : j ≤ 13)
    {q d : ℕ} (eq : q ≡ d [MOD 1024]) : a^q ≡ a^d [MOD 2^j] := by
  have part (v : ℕ) : a^v ≡ a^(v%1024) [MOD 2^j] := by
    have base : a^(1024*(v/1024)) ≡ 1 [MOD 2^j] :=
      spare (t:=10) e (by omega) (by omega) _
    calc
      _ = a^(v%1024)*a^(1024*(v/1024)) := by rw [←pow_add,Nat.mod_add_div]
      _ ≡ _ [MOD 2^j] := by simpa using base.mul_left (a^(v%1024))
  exact (part q).trans (by rw [show q%1024=d%1024 from eq];exact (part d).symm)

theorem window (i d H : ℕ) (b : i < 66) :
    ∃ q, q ≡ d [MOD 1024] ∧ H ≤ i+66*q ∧ i+66*q < H+67584 := by
  let t:=H/67584
  let q:=d%1024+1024*t
  have l : q ≡ d [MOD 1024] := by unfold q Nat.ModEq;rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
  by_cases a : H ≤ i+66*q
  · exact ⟨q,l,a,by unfold q t;omega⟩
  refine ⟨q+1024,?_,?_,by omega⟩
  · unfold Nat.ModEq
    rw [Nat.add_mod_right]
    exact l
  unfold q t
  omega

#print axioms lifted
#print axioms choose
#print axioms pair
#print axioms periodic
#print axioms window
end CollatzConjecture.PowerTwinLift
