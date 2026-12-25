import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.OneFamilyCommonForwardDrops
open Function

private theorem stride_factor (d : ℕ) (hd : 0 < d) :
    ∃ h w : ℕ, d = 2^h*w ∧ Odd w := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases he : d%2=0
    · obtain ⟨h,w,eq,hw⟩ := ih (d/2) (by omega) (by omega)
      refine ⟨h+1,w,?_,hw⟩
      calc
        d = 2*(d/2) := by omega
        _ = 2^(h+1)*w := by rw [eq,pow_succ]; ring
    · exact ⟨0,d,by simp,Nat.odd_iff.mpr (by omega)⟩

private theorem slope_odd (h a : ℕ) : Odd (shortcutSlope h a) := by
  induction h generalizing a with
  | zero => exact ⟨0,rfl⟩
  | succ h ih =>
    rw [shortcutSlope]
    split
    · simpa using ih (shortcutStep a)
    · exact (by decide : Odd (3:ℕ)).mul (ih (shortcutStep a))

private theorem normalize (h a w : ℕ) (hw : Odd w) :
    ∃ A v : ℕ, Odd v ∧ ∀ t : ℕ, shortcutStep^[h] (a+2^h*w*t)=A+v*t := by
  refine ⟨shortcutStep^[h] a, shortcutSlope h a*w, (slope_odd h a).mul hw, ?_⟩
  intro t
  rw [show a+2^h*w*t=a+2^h*(w*t) by ring, shortcutIterate_add_pow]
  ring

private theorem even_step (a x : ℕ) (he : Even a) :
    shortcutStep (a+2*x) = shortcutStep a+x := by
  simpa [shortcutSlope,he] using shortcutIterate_add_pow 1 a x

private theorem even_suffix (L A v : ℕ) (hv : Odd v) :
    ∃ r u : ℕ, ∀ t : ℕ, shortcutStep^[L] (A+v*(r+2^L*t))=u+v*t := by
  induction L generalizing A with
  | zero => exact ⟨0,A,by simp⟩
  | succ L ih =>
    let e := A%2
    let first := A+v*e
    have even_first : Even first := by
      rw [Nat.even_iff]
      have vv := Nat.odd_iff.mp hv
      change (A+v*(A%2))%2=0
      rw [Nat.add_mod,Nat.mul_mod,vv]
      omega
    obtain ⟨s,u,fix⟩ := ih (shortcutStep first)
    refine ⟨e+2*s,u,?_⟩
    intro t
    rw [iterate_succ_apply,
        show A+v*(e+2*s+2^(L+1)*t)=first+2*(v*(s+2^L*t)) by
          dsimp [first]; rw [pow_succ]; ring,
        even_step _ _ even_first,fix]

theorem single (a d : ℕ) (hd : 0 < d) :
    ∃ r H i : ℕ, ∀ n : ℕ, i ≤ (a+d*(r+2^H*n)).size ∧
      0 < shortcutStep^[i] (a+d*(r+2^H*n)) ∧
      shortcutStep^[i] (a+d*(r+2^H*n)) < a+d*(r+2^H*n) := by
  obtain ⟨h,w,hdw,hw⟩ := stride_factor d hd
  obtain ⟨A,v,hv,fix⟩ := normalize h a w hw
  have initial (t : ℕ) : shortcutStep^[h] (a+d*t)=A+v*t := by simpa [hdw] using fix t
  obtain ⟨r,u,suffix⟩ := even_suffix v A v hv
  let i := v+h
  let N := u+2^i+1
  let step := d*2^v
  let base := a+d*r
  have dh : 2^v ≤ step := by
    dsimp [step]; simpa using Nat.mul_le_mul_right (2^v) (show 1 ≤ d from hd)
  have grow : v+1 ≤ step := (Nat.lt_two_pow_self (n:=v)).trans_le dh
  refine ⟨r+2^v*N,v,i,?_⟩
  intro n
  let z := a+d*((r+2^v*N)+2^v*n)
  have expression : z=base+step*(N+n) := by dsimp [z,base,step]; ring
  have output : shortcutStep^[i] z=u+v*(N+n) := by
    dsimp only [i,z]
    rw [show r+2^v*N+2^v*n=r+2^v*(N+n) by ring,iterate_add_apply,initial,suffix]
  change i ≤ z.size ∧ 0 < shortcutStep^[i] z ∧ shortcutStep^[i] z < z
  have hN : u < N+n := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right u (2^i))) (Nat.le_add_right N n)
  have hP : 2^i ≤ N+n := (Nat.le_add_left (2^i) u).trans ((Nat.le_succ _).trans (Nat.le_add_right N n))
  have one : 1 ≤ step := (Nat.succ_le_succ (Nat.zero_le v)).trans grow
  have ge : N+n ≤ z := by
    rw [expression]
    have h1 := Nat.mul_le_mul_right (N+n) one
    simpa only [one_mul] using h1.trans (Nat.le_add_left _ _)
  have bits : i ≤ z.size := by
    by_contra bad
    have up : z < 2^i := Nat.size_le.mp (Nat.le_of_lt (lt_of_not_ge bad))
    exact (Nat.not_lt_of_ge (hP.trans ge)) up
  have lower : (v+1)*(N+n) ≤ step*(N+n) := Nat.mul_le_mul_right (N+n) grow
  rw [Nat.add_mul,one_mul] at lower
  have vp : 0 < v := by obtain ⟨k,hk⟩ := hv; rw [hk]; exact Nat.zero_lt_succ _
  have positive : 0 < v*(N+n) := Nat.mul_pos vp ((Nat.zero_le u).trans_lt hN)
  rw [output]
  refine ⟨bits, Nat.lt_of_lt_of_le positive (Nat.le_add_left _ _), ?_⟩
  calc
    u + v*(N+n) < (N+n) + v*(N+n) := Nat.add_lt_add_right hN _
    _ = v*(N+n) + (N+n) := Nat.add_comm _ _
    _ ≤ step*(N+n) := lower
    _ ≤ z := by rw [expression]; exact Nat.le_add_left _ _

theorem common (L : List (ℕ × ℕ)) (hL : ∀ p ∈ L, 0 < p.2) :
    ∃ r H : ℕ, ∀ p ∈ L, ∃ i : ℕ, ∀ n : ℕ, i ≤ (p.1+p.2*(r+2^H*n)).size ∧
      0 < shortcutStep^[i] (p.1+p.2*(r+2^H*n)) ∧
      shortcutStep^[i] (p.1+p.2*(r+2^H*n)) < p.1+p.2*(r+2^H*n) := by
  induction L with
  | nil => exact ⟨0,0,by simp⟩
  | cons a L ih =>
    obtain ⟨r,H,tail⟩ := ih (fun p hp => hL p (List.mem_cons_of_mem _ hp))
    have pos : 0 < a.2 := hL a (by simp)
    obtain ⟨s,K,i,head⟩ := single (a.1+a.2*r) (a.2*2^H) (by positivity)
    refine ⟨r+2^H*s,H+K,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with eq | mem
    · subst p
      refine ⟨i,?_⟩
      intro n
      rw [show a.1+a.2*(r+2^H*s+2^(H+K)*n)=(a.1+a.2*r)+(a.2*2^H)*(s+2^K*n) by
        rw [pow_add]; ring]
      exact head n
    · obtain ⟨j,hj⟩ := tail p mem
      refine ⟨j,?_⟩
      intro n
      rw [show r+2^H*s+2^(H+K)*n=r+2^H*(s+2^K*n) by rw [pow_add]; ring]
      exact hj (s+2^K*n)

#print axioms single
#print axioms common
end CollatzConjecture.OneFamilyCommonForwardDrops
